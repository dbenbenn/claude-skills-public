"""p2mlib.verifierlimits: carver limits learned from verifier outcomes, and the probes that move them."""
import json
import time

from p2mlib import verifierlimits as VL
from test_splitrun import FakeApi, run, split  # noqa: F401  (split: the fixture)

NOW = 1_800_000_000.0
DAY = 86400.0


def rows(metric, kind, spec, at=NOW, carve='c'):
    """Outcome rows: spec is [(value, outcome, count)]; each try a distinct item unless the outcome ends in '*'."""
    out, k = [], 0
    for v, o, n in spec:
        for _ in range(n):
            k += 1
            item = '%s:%s' % (kind, 'same' if o.endswith('*') else 'i%d' % k)
            out.append({'at': at, 'carve': carve, 'item': item, 'outcome': o.rstrip('*'), 'm': {metric: v}})
    return out


def test_outcomes_say_only_what_concerns_size():
    assert VL.outcome_of('ACCEPTED', None, 'piece') == 'ok'
    assert VL.outcome_of('PUBLISHED', None, 'bundle') == 'ok'
    assert VL.outcome_of('ERROR', 'Internal error while publishing: Module compilation timed out after 300s.',
                         'bundle') == 'cold'
    assert VL.outcome_of('ERROR', 'DB error looking up import: ConnectionTerminated', 'bundle') is None
    assert VL.outcome_of('FAILED', 'Compilation timed out after 300s', 'bundle') == 'own_timeout'
    assert VL.outcome_of('FAILED', 'Failed to compile modules A B: Lean exited with code 137', 'piece') == 'dep_oom'
    hidden = 'Failed to compile solution module: Failed to compile module j1: warning: declaration uses `sorry`'
    assert VL.outcome_of('ERROR', hidden, 'piece') == 'memory'
    assert VL.outcome_of('ERROR', hidden, 'bundle') is None
    assert VL.outcome_of('WA', 'wrong', 'piece') is None


def test_no_data_keeps_the_default():
    L = VL.learned('closure_secs', 1000, rows=[], now=NOW)
    assert L.value == 1000 and 'no band' in L.why


def test_passes_above_the_default_raise_the_limit():
    # GRHLean 2026-11-28: closures to ~9,400 s published, ~10% cold retries everywhere
    r = rows('closure_secs', 'bundle', [(v, 'ok', 18) for v in (1200, 3000, 9000)] +
             [(v, 'cold', 2) for v in (1200, 3000, 9000)])
    L = VL.learned('closure_secs', 1000, rows=r, now=NOW)
    assert 9000 < L.value <= 9000 * 1.25 and L.why.startswith('raised')


def test_a_bad_band_below_the_default_lowers_it_and_caps_good_bands_above():
    r = rows('rss_mib', 'piece', [(6950, 'memory', 5), (6950, 'ok', 5), (7600, 'ok', 20)])
    L = VL.learned('piece_rss', 7150, rows=r, now=NOW)
    assert L.value == 6900 and L.why.startswith('lowered')


def test_bad_bands_with_two_good_bands_above_every_one_are_outages_not_the_limit():
    # q897 (2026-12): 6/40 failed at 20-30 s and 3/40 at 40-50 s, none of 300+ at 50-140 s, and the limit fell to 20 s.
    # q895, q888: 16/40 cold at 71-88 MB capped 200 passes at 88-138 MB and closures of 337-659 MB
    r = rows('secs', 'piece', [(25, 'own_timeout', 6), (25, 'ok', 34), (45, 'own_timeout', 6), (45, 'ok', 34)] +
             [(v, 'ok', 30) for v in (55, 75, 95, 135)])
    L = VL.learned('piece_secs', 50, rows=r, now=NOW)
    assert L.value == 140 and L.why.startswith('raised') and 'overruled' in L.why
    r = rows('closure_bytes', 'bundle', [(80e6, 'cold', 16), (80e6, 'ok', 24), (100e6, 'ok', 40), (130e6, 'ok', 40),
                                         (400e6, 'ok', 20), (600e6, 'ok', 20)])
    assert VL.learned('closure_bytes', 300e6, rows=r, now=NOW).value > 600e6
    # one good band above is not enough (the test above), nor good bands above only the lower of two bad ones
    r = rows('secs', 'piece', [(25, 'own_timeout', 6), (25, 'ok', 34), (55, 'ok', 30), (75, 'ok', 30),
                               (95, 'own_timeout', 10), (95, 'ok', 20), (105, 'ok', 30)])
    L = VL.learned('piece_secs', 50, rows=r, now=NOW)
    assert L.value == 20 and L.why.startswith('lowered')


def test_bands_under_min_tries_say_nothing():
    r = rows('rss_mib', 'piece', [(8000, 'ok', VL.MIN_TRIES - 1)])
    assert VL.learned('piece_rss', 7150, rows=r, now=NOW).value == 7150


def test_old_failures_are_outweighed_by_new_passes():
    # q250 2026-11-11 against GRHLean 2026-11-28 in the same band
    old = rows('closure_secs', 'bundle', [(1800, 'cold', 12)], at=NOW - 17 * DAY, carve='q250')
    new = rows('closure_secs', 'bundle', [(1800, 'ok', 28), (5000, 'ok', 20)], carve='grh')
    assert VL.learned('closure_secs', 1000, rows=old + new, now=NOW).value > 5000
    # the same failures today keep the band bad
    today = rows('closure_secs', 'bundle', [(1800, 'cold', 12)], carve='q250')
    assert VL.learned('closure_secs', 1000, rows=today + new, now=NOW).value < 1800


def test_one_stuck_item_counts_at_most_per_item_tries():
    stuck = rows('closure_secs', 'bundle', [(1800, 'cold*', 30)])
    good = rows('closure_secs', 'bundle', [(1800, 'ok', 12)])
    L = VL.learned('closure_secs', 1000, rows=stuck + good, now=NOW)
    band = [b for b in L.bands if b[0] <= 1800 < b[1]][0]
    assert band[2] == 12 + VL.PER_ITEM and L.value > 1800


def test_the_window_drops_old_outcomes():
    r = rows('rss_mib', 'piece', [(8000, 'ok', 20)], at=NOW - (VL.WINDOW_DAYS + 1) * DAY)
    assert VL.learned('piece_rss', 7150, rows=r, now=NOW).value == 7150


def test_timeouts_say_nothing_of_memory_and_memory_kills_nothing_of_time():
    r = rows('rss_mib', 'piece', [(7600, 'ok', 10), (7600, 'own_timeout', 10)])
    assert VL.learned('piece_rss', 7150, rows=r, now=NOW).value == 7700
    t = [dict(x, m={'secs': 120}) for x in rows('rss_mib', 'piece', [(1, 'ok', 10), (1, 'memory', 10)])]
    assert VL.learned('piece_secs', 100, rows=t, now=NOW).value == 130


def test_record_and_value_use_the_shared_log_and_a_person_wins(tmp_path):
    for i in range(10):
        VL.record('c', 'piece:p%d' % i, 'ok', {'rss_mib': 7650, 'secs': 3})
    VL.record('c', 'piece:x', 'nonsense', {'rss_mib': 1})
    assert len(VL.load()) == 10
    assert VL.value('piece_rss', 7150) == 7700
    assert VL.value('piece_rss', 7150, override=8600) == 8600


def test_probes_take_the_lightest_within_reach_and_keep_to_the_hourly_quota(monkeypatch):
    monkeypatch.setenv('P2M_PROBES_PER_HOUR', '2')
    cands = [('a', 7300), ('b', 7160), ('c', 7900), ('d', 7250)]
    assert VL.probe_pick('piece_rss', 7150, cands, 'c1', now=NOW) == ['b', 'd']     # c is past the reach (7,400)
    assert VL.probe_pick('piece_rss', 7150, cands, 'c2', now=NOW + 60) == []       # quota spent, across carves
    assert VL.probe_pick('piece_rss', 7150, cands, 'c1', already=('b', 'd'), now=NOW + 3700) == ['a']


def _carve(tmp_path, log):
    d = tmp_path / 'carve'
    (d / 'publish').mkdir(parents=True)
    (d / 'work').mkdir()
    plan = {'bundles': [{'name': 'T0', 'imports': [], 'cost': 1}, {'name': 'T1', 'imports': ['T0'], 'cost': 1}],
            'stubs': {'A.s': {'bundles': ['T1']}}, 'pieces': {'A.s': {'bundles': ['T1'], 'imports': [], 'cost': 1}}}
    (d / 'publish' / 'plan.json').write_text(json.dumps(plan))
    (d / 'config.json').write_text(json.dumps({'work': str(d / 'work')}))
    times = {'bundle:T0': {'secs': 100, 'ok': True}, 'bundle:T1': {'secs': 50, 'ok': True, 'closure_bytes': 9e8},
             'statement:A.s': {'secs': 5, 'ok': True}, 'piece:A.s': {'secs': 20, 'ok': True, 'rss_mib': 7000}}
    (d / 'work' / 'times.json').write_text(json.dumps(times))
    (d / 'publish' / 'PROGRESS.log').write_text(log)
    return d


def test_backfill_reads_a_finished_carve_once(tmp_path):
    d = _carve(tmp_path, '\n'.join([
        '2026-11-28 19:00  -  reconcile  looking up 3 items',
        '2026-11-28 19:01  T0  submit-definition  job j1',
        '2026-11-28 19:05  T0  publish  PUBLISHED id0',
        '2026-11-28 19:10  T1  publish  ERROR Internal error while publishing: Module compilation timed out after '
        '300s. Try breaking   -> retry',
        '2026-11-28 19:20  T1  publish  PUBLISHED id1',
        '2026-11-28 19:30  A.s  publish  PUBLISHED id2',
        '2026-11-28 19:40  A.s  verdict  ACCEPTED id3', '']))
    got = VL.backfill(str(d))
    assert [(r['item'], r['outcome']) for r in got] == [
        ('bundle:T0', 'ok'), ('bundle:T1', 'cold'), ('bundle:T1', 'ok'), ('statement:A.s', 'ok'), ('piece:A.s', 'ok')]
    t1 = got[1]['m']
    assert t1['closure_secs'] == 150 and t1['closure_bytes'] == 9e8 and got[1]['carve'] == 'carve'
    assert got[4]['m']['rss_mib'] == 7000
    assert VL.backfill(str(d)) == [] and len(VL.load()) == 5


def test_the_publisher_logs_its_results(split):
    d, cfg = split
    (d / 'times.json').write_text(json.dumps({'bundle:XB001': {'secs': 10, 'ok': True, 'closure_bytes': 5e8},
                                              'piece:A.low': {'secs': 3, 'ok': True, 'rss_mib': 6000}}))
    cfg = dict(cfg, times=str(d / 'times.json'), carve='fake')
    cold = ('ERROR', 'Internal error while publishing: Module compilation timed out after 300s.')
    run(cfg, FakeApi(script={'XB001': [cold]}))
    got = [(r['item'], r['outcome']) for r in VL.load()]
    assert got.count(('bundle:XB001', 'cold')) == 1 and got.count(('bundle:XB001', 'ok')) == 1
    assert ('piece:A.low', 'ok') in got
    rec = [r for r in VL.load() if r['item'] == 'bundle:XB001'][0]
    assert rec['carve'] == 'fake' and rec['m']['closure_bytes'] == 5e8
    assert [r for r in VL.load() if r['item'] == 'piece:A.low'][0]['m']['rss_mib'] == 6000

