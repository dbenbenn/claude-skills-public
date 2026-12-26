"""p2mlib.splitrun: publishing a carved split in waves, against a fake platform (no live writes)."""
import json
import os

import pytest

from p2mlib import splitrun as R
from p2mlib import verdicts as V

# a two-bundle chain, two statements, two pieces; `top` is external (someone else's statement)
PLAN = {
    'bundles': [{'name': 'XB000', 'imports': [], 'nodes': ['A.d']},
                {'name': 'XB001', 'imports': ['XB000'], 'nodes': ['A.e']}],
    'stubs': {'A.low': {'bundles': ['XB000']}, 'A.mid': {'bundles': ['XB001']}},
    'pieces': {'A.low': {'bundles': ['XB000'], 'imports': []},
               'A.mid': {'bundles': ['XB001'], 'imports': ['A.low']},
               'A.top': {'bundles': ['XB001'], 'imports': ['A.mid']}},
    'external': ['A.top'], 'statement_suffix': '_s2',
}
EXPL = ('The statement is\n\n$$x = x$$\n\nand it holds by reflexivity of equality, which is all the '
        'proof uses; the carved file states it, imports the bundle that defines the objects, and '
        'closes the goal with `rfl` after unfolding the definitions involved in the claim.\n')


@pytest.fixture
def split(tmp_path):
    d = tmp_path
    (d / 'out' / 'lib').mkdir(parents=True)
    (d / 'out' / 'solutions').mkdir()
    (d / 'prose').mkdir()
    (d / 'explanations').mkdir()
    for b in ('XB000', 'XB001'):
        (d / 'out' / 'lib' / ('Def_%s.lean' % b)).write_text('import Mathlib\n\ndef %s.k : Nat := 1\n' % b)
        (d / 'prose' / ('%s.md' % b)).write_text('---\ntitle: Bundle %s\n---\n\nDefinitions.\n' % b)
    for n in ('A_low_s2', 'A_mid_s2'):
        (d / 'out' / 'lib' / ('Thm_%s.lean' % n)).write_text(
            'import Mathlib\nimport Definitions.Def_XB000\n\ntheorem %s : True := by\n  sorry\n' % n)
        (d / 'prose' / ('%s.md' % n)).write_text('---\ntitle: Lemma %s\n---\n\nIt holds.\n' % n)
    for n in ('A_low_s2', 'A_mid_s2', 'A_top'):
        (d / 'out' / 'solutions' / ('Sol_%s.lean' % n)).write_text('import Mathlib\n\ntheorem solution : True := trivial\n')
        (d / 'explanations' / ('%s.md' % n)).write_text(EXPL)
    (d / 'plan.json').write_text(json.dumps(PLAN))
    cfg = {'plan': str(d / 'plan.json'), 'out': str(d / 'out'), 'prose': str(d / 'prose'),
           'explanations': str(d / 'explanations'), 'state': str(d / 'run_state.json'),
           'log': str(d / 'PROGRESS.log'), 'source': 'OpenAI, openai/math family 159', 'tags': ['t'],
           'jobs': 8}
    return d, cfg


class FakeApi:
    """The platform: publish jobs finish on the next poll, verdicts on the next poll. `script` maps
    an item name to the (status, error) results it gets, in order, then success."""

    def __init__(self, script=None, published=None):
        self.script = {k: list(v) for k, v in (script or {}).items()}
        self.published = dict(published or {'A.top': 'TOP'})    # name -> id
        self.posted, self.jobs, self.subs, self.n = [], {}, {}, 0
        self.proved = set()
        self.foreign, self.texts, self.proofs, self.also = {}, {}, {}, {}

    def live_proofs(self, name):
        """The live proofs of the theorem `name`: [{id, author, status, content}]."""
        return [dict(x) for x in self.proofs.get(name, [])]

    def _next(self, name, ok):
        s = self.script.get(name)
        return s.pop(0) if s else ok

    def theorem_id(self, name):
        return self.published.get(name)

    def theorem_status(self, tid):
        name = next((n for n, i in self.published.items() if i == tid), None)
        return 'Proved' if name and name.replace('.', '_') in self.proved else 'Open'

    def existing(self, kind, name):
        """The live record under `name` (kind 'statement' or 'bundle'), or None. An item published
        by name without recorded text (`published`) reads as exactly ours; `foreign` holds someone
        else's records."""
        if name in self.foreign:
            return dict(self.foreign[name])
        if name not in self.published:
            return None
        return dict(self.texts.get(name, {'same': True}), id=self.published[name], author='dbenbenn')

    def submit_definition(self, body):
        assert body['definition'].startswith('import') and body['definition_title']
        # prove.md: a definition may import a platform theorem only once it is Proved
        for imp in body['definition'].split('\n'):
            if imp.startswith('import Theorems.Thm_'):
                assert imp[len('import Theorems.Thm_'):] in self.proved, \
                    'Imported platform theorems must be Proved at submission time'
        self.posted.append(('def', body['definition_name']))
        self.n += 1
        self.jobs['j%d' % self.n] = ('def', body['definition_name'])
        return 'j%d' % self.n

    def submit_problems(self, problems):
        out = []
        for p in problems:
            assert p['formal_statement'].lstrip().startswith('theorem') and p['preamble'].startswith('import')
            for imp in p['preamble'].split('\n'):
                if imp.startswith('import Definitions.Def_'):
                    assert imp[len('import Definitions.Def_'):] in self.published, 'statement before its bundle'
            self.posted.append(('thm', p['theorem_name']))
            self.n += 1
            self.jobs['j%d' % self.n] = ('thm', p['theorem_name'])
            out.append('j%d' % self.n)
        return out

    def job(self, jid):
        kind, name = self.jobs[jid]
        st, err = self._next(name, ('PUBLISHED', None))
        if st == 'PUBLISHED':
            self.published[name] = 'id-' + name
            return {'status': st, 'theorem_id': 'id-' + name}
        return {'status': st, 'error_message': err}

    def verify(self, tid, path, explanation, also=None):
        assert tid in self.published.values(), 'piece before its statement'
        assert len(explanation) >= 200
        name = next(n for n, i in self.published.items() if i == tid)
        if self.proofs.get(name) and not also:      # submit_verify.guard
            raise RuntimeError('theorem %s already has %d live proof(s)' % (tid, len(self.proofs[name])))
        self.also[name] = also
        self.posted.append(('verify', name))
        self.n += 1
        self.subs['s%d' % self.n] = name
        return 's%d' % self.n

    def verdict(self, sid):
        st, err = self._next('verify:' + self.subs[sid], ('ACCEPTED', None))
        if st == 'ACCEPTED':
            self.proved.add(self.subs[sid].replace('.', '_'))
        return {'status': st, 'error_message': err}


def run(cfg, api):
    r = R.Runner(cfg, api, sleep=lambda s: None)
    return r, r.run()


def test_publishes_in_dependency_order_and_records_ids(split):
    d, cfg = split
    api = FakeApi()
    r, summary = run(cfg, api)
    order = [x for x in api.posted]
    assert order.index(('def', 'XB000')) < order.index(('def', 'XB001'))
    assert order.index(('def', 'XB000')) < order.index(('thm', 'A.low_s2'))
    assert order.index(('thm', 'A.low_s2')) < order.index(('verify', 'A.low_s2'))
    assert ('thm', 'A.top') not in order                      # external: not ours to publish
    assert ('verify', 'A.top') in order                       # but its proof is
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'live' and st['bundle:XB001']['id'] == 'id-XB001'
    assert st['piece:A.top']['state'] == 'live'
    assert summary['live'] == 7 and not summary['stopped']
    log = (d / 'PROGRESS.log').read_text()
    assert '  XB000  publish  PUBLISHED id-XB000' in log


def test_a_rerun_posts_nothing(split):
    d, cfg = split
    run(cfg, FakeApi())
    api = FakeApi()
    run(cfg, api)
    assert api.posted == []


def test_already_published_items_are_adopted_not_reposted(split):
    d, cfg = split
    api = FakeApi(published={'A.top': 'TOP', 'XB000': 'old0'})
    run(cfg, api)
    assert ('def', 'XB000') not in api.posted
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB000']['id'] == 'old0'


def test_transient_failures_retry_unchanged(split):
    d, cfg = split
    cold = ('ERROR', 'Internal error while publishing: Module compilation timed out after 300s.')
    api = FakeApi(script={'XB001': [cold, cold]})
    r, summary = run(cfg, api)
    assert api.posted.count(('def', 'XB001')) == 3
    assert summary['live'] == 7


def test_own_timeouts_end_in_split_and_block_dependents(split):
    d, cfg = split
    own = ('FAILED', 'Compilation timed out after 300s')
    api = FakeApi(script={'XB001': [own, own, own]})
    r, summary = run(cfg, api)
    assert api.posted.count(('def', 'XB001')) == 3            # two retries, then the verdict
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'split'
    assert ('thm', 'A.mid_s2') not in api.posted
    assert st['piece:A.low']['state'] == 'live'                # independent work went ahead
    assert 'bundle:XB001' in summary['stopped']
    assert 'NEEDS A PERSON: own compile timeout' in (d / 'PROGRESS.log').read_text()


def test_a_wrong_answer_stops_for_a_person(split):
    d, cfg = split
    api = FakeApi(script={'verify:A.low_s2': [('WA', 'solution does not match')]})
    r, summary = run(cfg, api)
    assert api.posted.count(('verify', 'A.low_s2')) == 1
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'stop'
    assert summary['stopped'] == ['piece:A.low']


def test_missing_or_bad_prose_blocks_the_item_before_any_post(split):
    d, cfg = split
    os.remove(d / 'prose' / 'A_mid_s2.md')
    (d / 'explanations' / 'A_low_s2.md').write_text('Too short.\n')
    api = FakeApi()
    r, summary = run(cfg, api)
    assert ('thm', 'A.mid_s2') not in api.posted
    assert ('verify', 'A.low_s2') not in api.posted
    assert set(summary['blocked']) == {'statement:A.mid', 'piece:A.low'}
    assert ('def', 'XB001') in api.posted


def test_dry_run_reads_nothing_writes_nothing(split):
    d, cfg = split

    class NoApi:
        def __getattr__(self, k):
            raise AssertionError('API used in a dry run: ' + k)
    plan = R.Runner(cfg, NoApi(), sleep=lambda s: None).dry_run(read=False)
    assert plan['ready'] == ['bundle:XB000']
    assert plan['blocked'] == {}
    assert not (d / 'run_state.json').exists()


def test_in_flight_items_are_polled_after_a_restart_not_resubmitted(split):
    d, cfg = split
    api = FakeApi()
    r = R.Runner(cfg, api, sleep=lambda s: None)
    r.step()                                                  # submits XB000, does not poll yet
    assert api.posted == [('def', 'XB000')]
    r2 = R.Runner(cfg, api, sleep=lambda s: None)             # a new process, same state file
    r2.run()
    assert api.posted.count(('def', 'XB000')) == 1


def test_a_refused_post_stops_that_item_only(split):
    d, cfg = split

    class Refusing(FakeApi):
        def submit_definition(self, body):
            if body['definition_name'] == 'XB001':
                raise RuntimeError('submit-definition: {"__error": "422 comments in a frozen field"}')
            return FakeApi.submit_definition(self, body)
    api = Refusing()
    r, summary = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'stop' and '422' in st['bundle:XB001']['last']
    assert st['piece:A.low']['state'] == 'live'
    assert summary['stopped'] == ['bundle:XB001']


def test_a_post_the_platform_fails_with_a_server_error_is_retried(split):
    # q151 (2026-11-02): nine pieces stopped "for a person" on `verify: {"__error": "500 {\"error\":
    # \"Verification service error: could not store the proof file: Gateway Timeout\"}"}`, the platform's
    # outage, not the item
    d, cfg = split
    fails = {'n': 0}

    class Flaky(FakeApi):
        def verify(self, tid, path, explanation, also=None):
            name = next(n for n, i in self.published.items() if i == tid)
            if name == 'A.low_s2' and fails['n'] < 2:
                fails['n'] += 1
                raise RuntimeError('verify: {"__error": "500 {\\"error\\":\\"Verification service error: '
                                   'could not store the proof file: Gateway Timeout\\"}"}')
            return FakeApi.verify(self, tid, path, explanation, also)
    api = Flaky()
    r, summary = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert fails['n'] == 2
    assert st['piece:A.low']['state'] == 'live', st['piece:A.low']
    assert summary['stopped'] == []


def test_a_statement_renamed_since_it_went_live_is_published_under_its_new_name(split):
    # q151 (2026-11-02): config `statement_suffixes` renamed 15 live statements `<name>_m`; the run state,
    # keyed by node, still read them live (the old statements' ids), so the copies were never posted and
    # the pieces importing them failed "unknown import"
    d, cfg = split
    api = FakeApi()
    run(cfg, api)                                    # everything live under the old names
    plan = dict(PLAN, statement_suffixes={'A.low': '_m'})
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'lib' / 'Thm_A_low_m_s2.lean').write_text(
        'import Mathlib\nimport Definitions.Def_XB000\n\ntheorem low_m_s2 : True := by\n  sorry\n')
    (d / 'prose' / 'A_low_m_s2.md').write_text('---\ntitle: Lemma low\n---\n\nIt holds.\n')
    (d / 'out' / 'solutions' / 'Sol_A_low_m_s2.lean').write_text('import Mathlib\n\ntheorem solution : True := trivial\n')
    (d / 'explanations' / 'A_low_m_s2.md').write_text(EXPL)
    api.posted.clear()
    r, summary = run(cfg, api)
    assert ('thm', 'A.low_m_s2') in api.posted
    assert ('verify', 'A.low_m_s2') in api.posted
    st = json.loads((d / 'run_state.json').read_text())
    assert st['statement:A.low']['name'] == 'A.low_m_s2' and st['statement:A.low']['state'] == 'live'
    assert ('thm', 'A.mid_s2') not in api.posted         # unchanged names stay as they are


def test_command_line_is_a_dry_run_without_go(split, capsys):
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
    import split_run
    d, cfg = split
    (d / 'run.json').write_text(json.dumps(cfg))
    split_run.main([str(d / 'run.json'), '--offline'])
    out = capsys.readouterr().out
    assert 'DRY RUN' in out and 'bundle:XB000' in out
    assert not (d / 'run_state.json').exists()


def test_kinds_and_max_items_limit_a_run(split):
    d, cfg = split
    api = FakeApi()
    r, summary = run(dict(cfg, kinds=['bundle'], max_items=1), api)
    assert api.posted == [('def', 'XB000')]                   # one bundle, then stop sending
    api2 = FakeApi(published=dict(api.published))
    run(dict(cfg, kinds=['bundle']), api2)
    assert [p for p in api2.posted if p[0] != 'def'] == []    # only bundles
    assert ('def', 'XB001') in api2.posted


def test_bundles_go_before_statements_and_pieces(split):
    # the bundle chain is the critical path: a ready bundle never waits behind statements or pieces
    d, cfg = split
    api = FakeApi()
    r = R.Runner(dict(cfg, jobs=1), api, sleep=lambda s: None)
    r.step()                                                  # XB000
    r.step()                                                  # XB000 live; XB001 and A.low_s2 ready
    assert api.posted[-1] == ('def', 'XB001')


def test_one_slot_stays_for_statements_while_bundles_retry(split):
    # q172: four bundles cycling through cold-worker retries held all four slots and 827 ready statements
    # went unsent for 5 hours; with a statement ready, bundles hold at most jobs - 1 slots
    d, cfg = split
    api = FakeApi(published={'A.top': 'TOP', 'XB000': 'id-XB000'})
    r = R.Runner(dict(cfg, jobs=3), api, sleep=lambda s: None)
    r.state['bundle:ZZ1'] = r.state['bundle:ZZ2'] = {'state': 'inflight', 'history': {}}
    assert r.submit(['bundle:XB001', 'statement:A.low']) == 1
    assert api.posted == [('thm', 'A.low_s2')]
    # with no statement or piece ready, a bundle takes the last slot
    r.state['statement:A.low']['state'] = 'live'
    assert r.submit(['bundle:XB001']) == 1 and api.posted[-1] == ('def', 'XB001')
    # one job only: nothing is reserved
    r1 = R.Runner(dict(cfg, jobs=1, state=str(d / 'rs1.json')), FakeApi(published=api.published), sleep=lambda s: None)
    assert r1.submit(['bundle:XB001', 'statement:A.low']) == 1
    assert r1.api.posted == [('def', 'XB001')]


def test_a_bundle_importing_a_statement_waits_for_its_accepted_proof(split):
    # carve's bundles_import_statements: XB001 imports the statement A.low, which the platform
    # allows only once A.low is Proved (2026-10-18). publish_order makes the bundle wait for the
    # piece, and the runner follows it.
    d, cfg = split
    plan = json.loads(json.dumps(PLAN))
    plan['bundles'][1]['statements'] = ['A.low']
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'lib' / 'Def_XB001.lean').write_text(
        'import Mathlib\nimport Definitions.Def_XB000\nimport Theorems.Thm_A_low_s2\n\ndef XB001.k : Nat := 1\n')
    api = FakeApi()
    r, s = run(cfg, api)
    assert s['live'] == len(r.items)
    assert api.posted.index(('verify', 'A.low_s2')) < api.posted.index(('def', 'XB001'))


def test_proofs_have_their_own_slots(split):
    # dbenbenn 2026-11-06: q153 sent 4 proofs at a time (one `jobs` pool for everything) with ~700 waiting
    d, cfg = split
    api = FakeApi(published={'A.top': 'TOP', 'XB000': 'id-XB000', 'XB001': 'id-XB001',
                             'A.low_s2': 'id-A.low_s2', 'A.mid_s2': 'id-A.mid_s2'})
    r = R.Runner(dict(cfg, jobs=1, piece_jobs=2), api, sleep=lambda s: None)
    for n in ('A.low', 'A.mid'):
        r.state['statement:' + n] = {'state': 'live', 'id': 'id-%s_s2' % n, 'history': {}}
    r.state['bundle:ZZ'] = {'state': 'inflight', 'history': {}}      # the bundles' one slot is busy
    r.submit(['piece:A.low', 'piece:A.mid', 'piece:A.top'])
    assert [p for p in api.posted if p[0] == 'verify'] == [('verify', 'A.low_s2'), ('verify', 'A.mid_s2')]
    assert R.PIECE_JOBS >= 16


def test_a_bundle_waits_for_the_statement_proved_not_for_our_proof(split):
    # q153 (2026-11-06): dphz had proved four statements that bundles import; our pieces stopped (settled, or
    # refused by the live-proof guard) and the bundles waited on them until set live by hand
    d, cfg = split
    plan = json.loads(json.dumps(PLAN))
    plan['bundles'][1]['statements'] = ['A.low']
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'lib' / 'Def_XB001.lean').write_text(
        'import Mathlib\nimport Definitions.Def_XB000\nimport Theorems.Thm_A_low_s2\n\ndef XB001.k : Nat := 1\n')
    api = FakeApi()
    api.proofs['A.low_s2'] = [{'id': 'theirs', 'author': 'dphz', 'status': 'PENDING', 'content': 'x'}]
    r, s = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'stop' and st.get('bundle:XB001', {}).get('state', 'todo') == 'todo'   # still Open
    api.proved.add('A_low_s2')                                       # their proof was accepted
    r, s = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'live' and st['piece:A.low']['state'] == 'stop'


def test_a_settled_piece_whose_theorem_is_proved_is_done(split):
    d, cfg = split
    (d / 'comparisons').mkdir()
    (d / 'comparisons' / 'A_low_s2.md').write_text('Same as theirs: the same Mathlib argument.\n')
    api = FakeApi()
    api.proofs['A.low_s2'] = [{'id': 'theirs', 'author': 'dphz', 'status': 'ACCEPTED', 'content': 'x'}]
    api.proved.add('A_low_s2')
    r, s = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'live' and st['piece:A.low']['last'].startswith('settled: Same as')
    assert ('verify', 'A.low_s2') not in api.posted and not s['stopped']


def test_a_statement_name_taken_by_a_different_statement_is_a_hard_stop(split):
    # KervaireMixing 2026-10-18: `phase_upper_of_fixed` was Shuze Chen's, with their own bundles;
    # split_run adopted it by name and our pieces imported it, colliding with our bundle. A live
    # name with other text now stops the whole run before anything is posted (Boone-Higman
    # 2026-10-24: a regenerated frozen bundle that differs from its published text is the same case)
    d, cfg = split
    api = FakeApi()
    api.foreign['A.low_s2'] = {'id': 'theirs', 'author': 'Shuze Chen',
                               'preamble': 'import Mathlib\nimport Definitions.Def_Theirs',
                               'formal_statement': 'theorem A_low_s2 : True := by\n  sorry\n'}
    with pytest.raises(R.LiveMismatch) as e:
        run(cfg, api)
    msg = str(e.value)
    assert 'statement A.low_s2' in msg and 'Shuze Chen' in msg and 'theirs' in msg
    assert 'statement_suffix' in msg and 'carve.py gen' in msg
    assert api.posted == []
    assert 'LIVE TEXT DIFFERS' in (d / 'PROGRESS.log').read_text()


def test_an_exact_match_is_adopted_whitespace_aside(split):
    d, cfg = split
    api = FakeApi()
    api.foreign['A.low_s2'] = {'id': 'ours-before', 'author': 'dbenbenn',
                               'preamble': 'import Definitions.Def_XB000\nimport Mathlib\n',
                               'formal_statement': 'theorem A_low_s2 :   True := by\n    sorry'}
    run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['statement:A.low']['state'] == 'live' and st['statement:A.low']['id'] == 'ours-before'


def test_a_bundle_name_taken_by_a_different_definition_is_a_hard_stop(split):
    d, cfg = split
    api = FakeApi()
    api.foreign['XB001'] = {'id': 'd1', 'author': 'Someone', 'definition': 'import Mathlib\n\ndef other : Nat := 2\n'}
    with pytest.raises(R.LiveMismatch) as e:
        run(cfg, api)
    assert 'definitions bundle XB001' in str(e.value) and 'd1' in str(e.value)
    assert api.posted == []                                   # not even the independent XB000
    api2 = FakeApi()
    api2.foreign['XB000'] = {'id': 'd0', 'author': 'dbenbenn', 'definition': 'import Mathlib\n\ndef  XB000.k : Nat := 1'}
    run(cfg, api2)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB000']['state'] == 'live' and st['bundle:XB000']['id'] == 'd0'


def test_live_items_of_an_extended_carve_are_adopted_without_their_prose(split):
    # Extending a published carve (Boone-Higman option (c), 2026-10-24): the new carve's fresh run
    # state would have re-posted the five live bundles; the agent seeded the state by hand. Every
    # bundle and statement already live under its name with our text is adopted before anything
    # is posted, and needs no prose (that belongs to the run that published it).
    d, cfg = split
    for n in ('XB000', 'XB001', 'A_low_s2'):
        os.remove(d / 'prose' / ('%s.md' % n))
    api = FakeApi(published={'A.top': 'TOP', 'XB000': 'b0', 'XB001': 'b1', 'A.low_s2': 's0'})
    api.texts['XB001'] = {'definition': (d / 'out' / 'lib' / 'Def_XB001.lean').read_text()}
    r, summary = run(cfg, api)
    assert [p for p in api.posted if p[0] != 'verify'] == [('thm', 'A.mid_s2')]
    st = json.loads((d / 'run_state.json').read_text())
    assert [st[x]['id'] for x in ('bundle:XB000', 'bundle:XB001', 'statement:A.low')] == ['b0', 'b1', 's0']
    assert summary['live'] == 7 and not summary['blocked']
    assert '  XB001  adopt  b1' in (d / 'PROGRESS.log').read_text()


def test_dry_run_reads_the_platform_and_reports_adoptions_without_writing(split):
    d, cfg = split

    class ReadOnly(FakeApi):
        def submit_definition(self, body):
            raise AssertionError('dry run posted')
        submit_problems = verify = submit_definition
    api = ReadOnly(published={'A.top': 'TOP', 'XB000': 'b0'})
    plan = R.Runner(cfg, api, sleep=lambda s: None).dry_run()
    assert plan['adopt'] == {'bundle:XB000': 'b0'} and plan['mismatch'] == []
    assert plan['ready'] == ['bundle:XB001', 'statement:A.low']
    assert not (d / 'run_state.json').exists() and not (d / 'PROGRESS.log').exists()
    api.foreign['XB001'] = {'id': 'd1', 'author': 'Someone', 'definition': 'def other : Nat := 2\n'}
    plan = R.Runner(cfg, api, sleep=lambda s: None).dry_run()
    assert [m['name'] for m in plan['mismatch']] == ['XB001']


def test_a_piece_whose_proof_is_live_with_our_text_is_adopted(split):
    # Boone-Higman option (c): the first carve's pieces were accepted; a fresh run state would
    # have sent them again (post_verify then refuses, as a stop). Our exact source live: adopted.
    d, cfg = split
    sol = (d / 'out' / 'solutions' / 'Sol_A_low_s2.lean').read_text()
    api = FakeApi(published={'A.top': 'TOP', 'XB000': 'b0', 'A.low_s2': 's0'})
    api.proofs['A.low_s2'] = [{'id': 'sub0', 'author': 'dbenbenn', 'status': 'ACCEPTED', 'content': sol + '\n'}]
    api.proofs['A.top'] = [{'id': 'other', 'author': 'wurtle', 'status': 'SKETCH_ACCEPTED',
                            'content': 'theorem solution : True := by\n  exact trivial\n'}]
    plan = R.Runner(cfg, api, sleep=lambda s: None).dry_run()
    assert plan['adopt']['piece:A.low'] == 'sub0'
    assert plan['proved_elsewhere'] == {'piece:A.top': ['other (SKETCH_ACCEPTED, wurtle)']}
    r, summary = run(cfg, api)
    assert ('verify', 'A.low_s2') not in api.posted
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low'] == {'state': 'live', 'id': 'sub0', 'history': {}, 'name': 'A.low_s2'}


def test_command_line_dry_run_reads_but_never_writes(split, capsys, monkeypatch):
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
    import split_run
    d, cfg = split
    (d / 'run.json').write_text(json.dumps(cfg))
    fake = FakeApi(published={'A.top': 'TOP', 'XB000': 'b0'})
    monkeypatch.setattr(R, 'LiveApi', lambda: fake)
    split_run.main([str(d / 'run.json')])
    out = capsys.readouterr().out
    assert 'would adopt (1): bundle:XB000 b0' in out and 'would send now (2)' in out
    assert not (d / 'run_state.json').exists()
    # the read-only wrapper refuses every write, whatever the API object offers
    with pytest.raises(RuntimeError):
        R.ReadOnly(fake).submit_definition({})


def test_a_file_the_soundness_guard_refuses_blocks_the_item_before_any_post(split):
    # WLTime (2026-10-23): bundle OAIQWWLT000 kept OpenAI's `def prelude`, and the platform's
    # soundness guard refused the token `prelude` even as an identifier ("`prelude` — disables the
    # automatic Init prelude import"): compile_error after the post. Checked locally first now.
    d, cfg = split
    (d / 'out' / 'lib' / 'Def_XB001.lean').write_text(
        'import Mathlib\n\ndef prelude (n : Nat) : Nat := n\ndef XB001.k : Nat := prelude 1\n')
    api = FakeApi()
    r, summary = run(cfg, api)
    assert ('def', 'XB001') not in api.posted
    assert 'bundle:XB001' in summary['blocked'] and 'prelude' in summary['blocked']['bundle:XB001']


def test_a_running_publisher_notices_the_new_text_of_a_stopped_item(split):
    # q895: the proof was repaired while the publisher ran, which looked for changed texts only when it started
    d, cfg = split
    own = ('FAILED', 'Compilation timed out after 300s')
    api = FakeApi(script={'XB001': [own, own, own]})
    r = R.Runner(cfg, api, sleep=lambda s: None)
    r.run()
    assert r.state['bundle:XB001']['state'] == 'split'
    f = r.info('bundle:XB001')['file']
    text = open(f).read()
    open(f, 'w').write(text + '\n')
    r.run()                                                   # the same process goes on
    assert r.state['bundle:XB001']['state'] == 'live'
    assert api.posted.count(('def', 'XB001')) == 4


def test_a_stopped_item_whose_text_changed_is_sent_again(split):
    # oaiq-065/071: after a re-split, the bundle/piece stayed in its terminal state (`split`) and was
    # never resubmitted; workers edited run_state.json by hand. The text sent is recorded, and a
    # terminal item whose file changed since starts over.
    d, cfg = split
    own = ('FAILED', 'Compilation timed out after 300s')
    first = FakeApi(script={'XB001': [own, own, own]})
    run(cfg, first)
    assert json.loads((d / 'run_state.json').read_text())['bundle:XB001']['state'] == 'split'
    api = FakeApi(published=dict(first.published))           # the platform remembers what went live
    run(cfg, api)
    assert ('def', 'XB001') not in api.posted                # unchanged: still waits for a person
    f = d / 'out' / 'lib' / 'Def_XB001.lean'
    f.write_text(f.read_text() + '\n-- re-split\n')
    api = FakeApi(published=dict(first.published))
    r, summary = run(cfg, api)
    assert ('def', 'XB001') in api.posted and not summary['stopped']
    assert 'changed since it stopped' in (d / 'PROGRESS.log').read_text()


def test_a_heartbeat_timeout_raises_the_limit_once_and_resends(split):
    # oaiq-055 (Lech): four bundles compiled in measure but the server answered "(deterministic)
    # timeout at whnf, maximum number of heartbeats (200000)"; each was parked for a person, whose fix
    # was always `set_option maxHeartbeats 1000000` after the imports and a resend
    d, cfg = split
    hb = ('FAILED', 'definition does not compile: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000)')
    api = FakeApi(script={'XB001': [hb]})
    r, summary = run(cfg, api)
    assert api.posted.count(('def', 'XB001')) == 2 and not summary['stopped']
    text = (d / 'out' / 'lib' / 'Def_XB001.lean').read_text()
    assert 'set_option maxHeartbeats 1000000' in text
    assert text.index('set_option maxHeartbeats') > text.rindex('import ')
    assert 'raised maxHeartbeats' in (d / 'PROGRESS.log').read_text()


def test_a_second_heartbeat_timeout_waits_for_a_person(split):
    d, cfg = split
    hb = ('FAILED', '(deterministic) timeout at `whnf`, maximum number of heartbeats (200000)')
    api = FakeApi(script={'XB001': [hb, hb]})
    r, summary = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'raise_heartbeats' and api.posted.count(('def', 'XB001')) == 2


def test_a_piece_held_by_the_live_proof_guard_goes_on_once_its_comparison_is_written(split):
    # oaiq-068: the goal had four SKETCH_ACCEPTED proofs by others; the guard refused ours and the
    # worker submitted it by hand. The comparison (submit_all.py's convention) is the person's answer.
    d, cfg = split
    api = FakeApi()
    api.proofs['A.top'] = [{'id': 'other', 'author': 'wurtle', 'status': 'SKETCH_ACCEPTED', 'content': 'x'}]
    run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.top']['state'] == 'stop' and 'live proof' in st['piece:A.top']['last']
    assert ('verify', 'A.top') not in api.posted
    (d / 'comparisons').mkdir()
    (d / 'comparisons' / 'A_top.md').write_text('Same as other: the same reflexivity.\n')
    run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.top']['state'] == 'stop' and st['piece:A.top']['last'].startswith('settled: Same as other')
    assert ('verify', 'A.top') not in api.posted
    note = 'Different from other: ours goes through `A.mid`, theirs reduces to an open leaf.\n'
    (d / 'comparisons' / 'A_top.md').write_text(note)
    run(cfg, api)
    assert ('verify', 'A.top') in api.posted and api.also['A.top'] == note.strip()
    assert json.loads((d / 'run_state.json').read_text())['piece:A.top']['state'] == 'live'



def test_a_live_piece_whose_text_changed_goes_again_once_a_comparison_answers_its_live_proof(split):
    # oaiq-124 (2026-10-30): `carve.py fold` merged a statement the verifier rejected into its two
    # importers' pieces, both already live (SKETCH_ACCEPTED, reducing to the folded statement). The
    # regenerated pieces were never resent: only a stopped item restarts when its text changes. A changed
    # live piece goes again when a comparisons note says why (the old sketch is live); without one it
    # stays live, so a cosmetic regeneration resubmits nothing.
    d, cfg = split
    api = FakeApi()
    run(cfg, api)
    assert api.posted.count(('verify', 'A.top')) == 1
    (d / 'out' / 'solutions' / 'Sol_A_top.lean').write_text(
        'import Mathlib\n\ntheorem folded : True := trivial\n\ntheorem solution : True := folded\n')
    run(cfg, api)
    assert api.posted.count(('verify', 'A.top')) == 1
    assert json.loads((d / 'run_state.json').read_text())['piece:A.top']['state'] == 'live'
    note = 'Different from old: ours inlines the folded lemma, so it has no open leaf.\n'
    (d / 'comparisons').mkdir()
    (d / 'comparisons' / 'A_top.md').write_text(note)
    run(cfg, api)
    assert api.posted.count(('verify', 'A.top')) == 2 and api.also['A.top'] == note.strip()
    assert json.loads((d / 'run_state.json').read_text())['piece:A.top']['state'] == 'live'
    run(cfg, api)                                     # and once only
    assert api.posted.count(('verify', 'A.top')) == 2

# ---- a missing prose file fails the dry run, not only the live run (oaiq-047) ----------------------------
# 12 forced statements had no prose/<slug>.md; check-text and the dry run were clean (the dry run checks
# only what it would send now, and these waited on bundles), and the live run blocked all 12.

def test_dry_run_names_every_item_that_could_not_be_sent_not_only_the_ready_ones(split):
    d, cfg = split
    os.remove(d / 'prose' / 'A_mid_s2.md')
    os.remove(d / 'explanations' / 'A_top.md')
    plan = R.Runner(cfg, None, sleep=lambda s: None).dry_run(read=False)
    assert plan['ready'] == ['bundle:XB000'] and plan['blocked'] == {}
    assert plan['unsendable'] == {'statement:A.mid': 'missing %s' % (d / 'prose' / 'A_mid_s2.md'),
                                  'piece:A.top': 'missing %s' % (d / 'explanations' / 'A_top.md')}


def test_dry_run_does_not_ask_prose_of_what_it_adopts(split):
    d, cfg = split
    os.remove(d / 'prose' / 'XB000.md')
    api = FakeApi(published={'A.top': 'TOP', 'XB000': 'b0'})
    plan = R.Runner(cfg, api, sleep=lambda s: None).dry_run()
    assert plan['adopt'] == {'bundle:XB000': 'b0'} and plan['unsendable'] == {}


def test_command_line_dry_run_fails_on_an_item_that_could_not_be_sent(split, capsys):
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
    import split_run
    d, cfg = split
    os.remove(d / 'prose' / 'A_mid_s2.md')
    (d / 'run.json').write_text(json.dumps(cfg))
    with pytest.raises(SystemExit) as e:
        split_run.main([str(d / 'run.json'), '--offline'])
    out = capsys.readouterr().out
    assert e.value.code == 1 and str(d / 'prose' / 'A_mid_s2.md') in out


# ---------------------------------------------------------------- the piece gate (overlapping carves)

def _release(d, pieces='all', plan_file='plan.json'):
    import hashlib
    sha = hashlib.sha1((d / plan_file).read_bytes()).hexdigest()
    (d / 'release.json').write_text(json.dumps({'plan_sha': sha, 'pieces': pieces}))


def test_gated_pieces_wait_for_the_release_and_the_run_ends_without_them(split):
    # carve_pipeline overlap mode: bundles and statements publish while the pieces are still being
    # measured; a piece goes only once the pipeline has released it (publish/release.json)
    d, cfg = split
    gated = dict(cfg, release=str(d / 'release.json'))
    api = FakeApi()
    r, summary = run(gated, api)
    assert not [p for p in api.posted if p[0] == 'verify']
    assert ('def', 'XB001') in api.posted and ('thm', 'A.mid_s2') in api.posted
    assert summary['held'] == 3 and summary['todo'] == 3 and not summary['blocked']
    # held pieces are neither blocked nor unsendable, even with an explanation missing
    (d / 'explanations' / 'A_top.md').unlink()
    dry = R.Runner(gated, None).dry_run(read=False)
    assert not dry['unsendable'] and not dry['blocked']
    (d / 'explanations' / 'A_top.md').write_text(EXPL)
    _release(d)
    api2 = FakeApi(published=dict(api.published))
    run(gated, api2)
    assert {p[1] for p in api2.posted if p[0] == 'verify'} == {'A.low_s2', 'A.mid_s2', 'A.top'}


def test_an_open_release_keeps_the_publisher_waiting_for_more_pieces(split):
    # carve_pipeline streams the pieces (dbenbenn 2026-11-06): each measured batch is added to an `open`
    # release, and the publisher waits for it instead of ending once the first batch is sent
    d, cfg = split
    gated = dict(cfg, release=str(d / 'release.json'))
    import hashlib
    sha = hashlib.sha1((d / 'plan.json').read_bytes()).hexdigest()
    (d / 'release.json').write_text(json.dumps({'plan_sha': sha, 'pieces': ['piece:A.low'], 'open': True}))
    naps = []

    def sleep(s):
        naps.append(s)
        if len(naps) == 3:          # the pipeline releases the rest, and closes the release
            (d / 'release.json').write_text(json.dumps({'plan_sha': sha, 'pieces': 'all', 'open': False}))
    api = FakeApi()
    summary = R.Runner(gated, api, sleep=sleep).run()
    assert {p[1] for p in api.posted if p[0] == 'verify'} == {'A.low_s2', 'A.mid_s2', 'A.top'}
    assert summary['held'] == 0 and len(naps) >= 3


def test_an_open_release_left_by_a_dead_driver_ends_the_publisher(split):
    d, cfg = split
    gated = dict(cfg, release=str(d / 'release.json'))
    import hashlib
    sha = hashlib.sha1((d / 'plan.json').read_bytes()).hexdigest()
    (d / 'release.json').write_text(json.dumps({'plan_sha': sha, 'pieces': ['piece:A.low'], 'open': True}))
    old = os.path.getmtime(d / 'release.json') - (R.RELEASE_OPEN_HOURS + 1) * 3600
    os.utime(d / 'release.json', (old, old))
    naps = []
    summary = R.Runner(gated, FakeApi(), sleep=naps.append).run()
    assert summary['held'] == 2 and len(naps) < 10


def test_a_release_for_another_plan_releases_nothing(split):
    # a remedy re-plan rewrites publish/plan.json; a publisher started on the old plan must not send
    # the new pieces (they may import statements it does not know)
    d, cfg = split
    gated = dict(cfg, release=str(d / 'release.json'))
    (d / 'old_plan.json').write_text(json.dumps(dict(PLAN, note='other')))
    _release(d, plan_file='old_plan.json')
    api = FakeApi()
    run(gated, api)
    assert not [p for p in api.posted if p[0] == 'verify']
    _release(d, pieces=['piece:A.low'])
    api2 = FakeApi(published=dict(api.published))
    run(gated, api2)
    assert [p for p in api2.posted if p[0] == 'verify'] == [('verify', 'A.low_s2')]


def test_gated_bundles_and_statements_wait_for_the_items_release(split):
    # carve_pipeline streams the bundles and statements as they are measured (dbenbenn 2026-11-07):
    # with `gate_items` (publish/run_stream.json) one goes only once release.json `items` lists it
    import hashlib
    d, cfg = split
    gated = dict(cfg, release=str(d / 'release.json'), gate_items=True)
    api = FakeApi()
    r, summary = run(gated, api)
    assert not api.posted and summary['held'] == 7               # no release: everything held
    sha = hashlib.sha1((d / 'plan.json').read_bytes()).hexdigest()
    (d / 'release.json').write_text(json.dumps({'plan_sha': sha, 'items': ['bundle:XB000', 'statement:A.low']}))
    api = FakeApi()
    run(gated, api)
    assert sorted(api.posted) == [('def', 'XB000'), ('thm', 'A.low_s2')]
    (d / 'release.json').write_text(json.dumps({'plan_sha': sha, 'items': 'all', 'pieces': ['piece:A.low']}))
    api2 = FakeApi(published=dict(api.published))
    r, summary = run(gated, api2)
    assert ('def', 'XB001') in api2.posted and ('thm', 'A.mid_s2') in api2.posted
    assert [p for p in api2.posted if p[0] == 'verify'] == [('verify', 'A.low_s2')] and summary['held'] == 2
    # without gate_items the same release gates the pieces only (run_early.json, as before)
    assert R.Runner(dict(cfg, release=str(d / 'release.json')), None).held('bundle:XB001') is False


def test_held_pieces_are_not_looked_up_at_reconcile(split):
    d, cfg = split

    class Counting(FakeApi):
        asked = []

        def live_proofs(self, name):
            self.asked.append(name)
            return []
    api = Counting()
    run(dict(cfg, release=str(d / 'release.json')), api)
    assert api.asked == []


def test_go_holds_the_publish_lock(split, monkeypatch, tmp_path):
    # two publishers on one run state would post items twice: the pipeline's background publisher
    # and a final (or hand-started) `--go` take the same lock, and the second exits 3
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
    import split_run
    from p2mlib import runlock
    d, cfg = split
    (d / 'run.json').write_text(json.dumps(cfg))
    monkeypatch.setenv('P2M_LOCK_DIR', str(tmp_path / 'locks'))
    monkeypatch.setattr(runlock, '_stop_tree_on_signals', lambda: None)
    monkeypatch.setattr(R, 'LiveApi', lambda: FakeApi())
    monkeypatch.setattr(R.Runner, 'run', lambda self, max_hours=None: self.summary())
    key = runlock.dir_key('publish', str(d / 'run.json'))
    try:
        split_run.main([str(d / 'run.json'), '--go'])
        assert key in runlock._held
        assert key == runlock.dir_key('publish', str(d / 'run_early.json'))
    finally:
        f = runlock._held.pop(key, None)
        if f:
            f.close()


def test_go_exits_nonzero_when_items_stopped_for_a_person(split, monkeypatch, tmp_path):
    # q128-finitistic-retry: a bundle stopped on a verifier-only heartbeat timeout ("NEEDS A PERSON"),
    # 18 items still to do, and the pipeline's publish step and driver reported "pipeline ok"
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
    import split_run
    from p2mlib import runlock
    d, cfg = split
    (d / 'run.json').write_text(json.dumps(cfg))
    monkeypatch.setenv('P2M_LOCK_DIR', str(tmp_path / 'locks'))
    monkeypatch.setattr(runlock, '_stop_tree_on_signals', lambda: None)
    monkeypatch.setattr(R, 'LiveApi', lambda: FakeApi())
    monkeypatch.setattr(R.Runner, 'run',
                        lambda self, max_hours=None: dict(self.summary(), stopped=['bundle:B0']))
    key = runlock.dir_key('publish', str(d / 'run.json'))
    try:
        with pytest.raises(SystemExit) as e:
            split_run.main([str(d / 'run.json'), '--go'])
        assert e.value.code not in (0, None)
    finally:
        f = runlock._held.pop(key, None)
        if f:
            f.close()


def test_a_piece_importing_someone_elses_disproved_statement_stops_unsent(split):
    # oaiq-109: a proof resting on a Disproved statement is SKETCH_ACCEPTED, but its target can never
    # become Proved and /open-leaves hides why. A piece may import someone else's statements
    # (external_theorems, in the plan's external_defs, and `external` nodes); those are checked
    # (p2mlib.importcheck, as submit_solution.py does), the run's own statements are not looked up.
    d, cfg = split
    plan = dict(PLAN, external_defs={'B.ext': 'Theorems.Thm_B_ext', 'B.d': 'Definitions.Def_B'})
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'solutions' / 'Sol_A_mid_s2.lean').write_text(
        'import Mathlib\nimport Theorems.Thm_B_ext\nimport Theorems.Thm_A_low_s2\n\ntheorem solution : True := trivial\n')
    asked = []

    class WithStatus(FakeApi):
        def disproved(self, names):
            asked.append(sorted(names))
            return [n for n in names if n == 'B.ext']
    api = WithStatus()
    r, summary = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.mid']['state'] == 'stop' and 'Disproved' in st['piece:A.mid']['last']
    assert 'B.ext' in st['piece:A.mid']['last']
    assert ('verify', 'A.mid_s2') not in api.posted and ('verify', 'A.low_s2') in api.posted
    assert asked == [['B.ext']]                     # only the piece that imports a foreign statement
    assert summary['stopped'] == ['piece:A.mid']


def test_the_live_api_reports_disproved_names(monkeypatch):
    api = R.LiveApi.__new__(R.LiveApi)

    def call(method, path, body=None):
        name = path.split('=', 1)[1].split('&')[0]
        return {'theorems': [{'theorem_name': name, 'status': 'Disproved' if name == 'B.x' else 'Open'}]}
    api._call = call
    assert api.disproved(['B.y', 'B.x']) == ['B.x']
    assert 'disproved' in R.ReadOnly.READS


def test_a_heartbeat_raise_also_updates_the_frozen_copy(split):
    # oaiq-122: the resend's heartbeat line went into publish/out/lib but not published/lib, which `gen` writes
    # frozen bundles from; after a re-plan the names step found ours ('section') differing from the live text
    d, cfg = split
    frozen = d / 'published' / 'lib'
    frozen.mkdir(parents=True)
    (frozen / 'Def_XB001.lean').write_text((d / 'out' / 'lib' / 'Def_XB001.lean').read_text())
    cfg = dict(cfg, frozen_lib=str(frozen))
    hb = ('FAILED', 'definition does not compile: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000)')
    run(cfg, FakeApi(script={'XB001': [hb]}))
    assert (frozen / 'Def_XB001.lean').read_text() == (d / 'out' / 'lib' / 'Def_XB001.lean').read_text()
    assert 'set_option maxHeartbeats 1000000' in (frozen / 'Def_XB001.lean').read_text()
    assert not (frozen / 'Def_XB000.lean').exists()


class Clock:
    """A fake clock that the run's sleep advances: each poll interval is half an hour."""

    def __init__(self):
        self.t = 1000000.0

    def __call__(self):
        return self.t

    def sleep(self, secs):
        self.t += 1800


class GuardedApi(FakeApi):
    """A sent proof is live (PENDING) at once, so the live-proof guard refuses a resend without `also`."""

    def verify(self, tid, path, explanation, also=None):
        sid = super().verify(tid, path, explanation, also=also)
        name = self.subs[sid]
        self.proofs.setdefault(name, []).append(
            {'id': sid, 'author': 'dbenbenn', 'status': 'PENDING', 'content': open(path).read()})
        return sid


def clocked_run(cfg, api, clock):
    r = R.Runner(cfg, api, sleep=clock.sleep, clock=clock)
    return r, r.run()


def test_a_submission_pending_past_the_limit_is_sent_again_naming_the_lost_one(split):
    # oaiq-050 (2026-11-02): one piece's submission stayed PENDING on the platform for 40 hours (its
    # neighbours had verdicts in 2 minutes); the run polled it forever and the goal waited on it
    d, cfg = split
    clock = Clock()
    api = GuardedApi(script={'verify:A.low_s2': [('PENDING', None)] * 8})
    r, summary = clocked_run(cfg, api, clock)
    sends = [x for x in api.posted if x == ('verify', 'A.low_s2')]
    assert len(sends) == 2
    first = next(s for s, n in api.subs.items() if n == 'A.low_s2')
    assert first in api.also['A.low_s2']                          # the reason names the lost submission
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'live' and st['piece:A.low']['lost'] == [first]
    assert summary['live'] == 7 and not summary['stopped']
    assert 'no verdict after 3.0 h' in (d / 'PROGRESS.log').read_text()


def test_a_slow_verdict_inside_the_limit_is_waited_for(split):
    d, cfg = split
    api = GuardedApi(script={'verify:A.low_s2': [('PENDING', None)] * 4})    # two hours
    r, summary = clocked_run(cfg, api, Clock())
    assert api.posted.count(('verify', 'A.low_s2')) == 1
    assert summary['live'] == 7


def test_the_limit_comes_from_the_config(split):
    d, cfg = split
    api = GuardedApi(script={'verify:A.low_s2': [('PENDING', None)] * 3})    # lost at 1 h, then 30 min
    r, summary = clocked_run(dict(cfg, stale_pending_hours=1), api, Clock())
    assert api.posted.count(('verify', 'A.low_s2')) == 2


def test_a_submission_lost_again_and_again_waits_for_a_person(split):
    d, cfg = split
    api = GuardedApi(script={'verify:A.low_s2': [('PENDING', None)] * 1000})
    r, summary = clocked_run(cfg, api, Clock())
    assert api.posted.count(('verify', 'A.low_s2')) == R.LOST_CAP + 1
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'give_up'
    assert 'piece:A.low' in summary['stopped']


def test_an_in_flight_submission_from_an_older_state_is_timed_from_when_this_run_first_saw_it(split):
    # states written before `sent` was recorded: the clock starts at the first poll, not at zero
    d, cfg = split
    clock = Clock()
    api = GuardedApi(script={'verify:A.low_s2': [('PENDING', None)] * 3})
    r = R.Runner(cfg, api, sleep=clock.sleep, clock=clock)
    while not any(n == 'A.low_s2' for n in api.subs.values()):
        r.step()
    st = json.loads((d / 'run_state.json').read_text())
    st['piece:A.low'].pop('sent')
    (d / 'run_state.json').write_text(json.dumps(st))
    clock.t += 100 * 3600
    r2, summary = clocked_run(cfg, api, clock)
    assert api.posted.count(('verify', 'A.low_s2')) == 1
    assert summary['live'] == 7


def test_a_publish_job_compiling_past_the_limit_is_sent_again(split):
    # q172 (2026-11-05): two definition jobs stayed COMPILING on the platform for 8 hours; the run polled
    # them forever, they held two of its four slots, and with something in flight the run never ended
    d, cfg = split
    api = FakeApi(script={'XB001': [('COMPILING', None)] * 8})
    r, summary = clocked_run(cfg, api, Clock())
    assert api.posted.count(('def', 'XB001')) == 2
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'live' and len(st['bundle:XB001']['lost']) == 1
    assert summary['live'] == 7 and not summary['stopped']
    assert 'no result after 3.0 h' in (d / 'PROGRESS.log').read_text()


def test_a_stale_publish_job_whose_item_went_live_meanwhile_is_adopted(split):
    # the stuck job may have published after all: a resend would only be refused as "name taken"
    d, cfg = split

    class LateApi(FakeApi):
        def job(self, jid):
            if self.jobs[jid] == ('def', 'XB001'):
                self.published['XB001'] = 'id-late'     # live on the platform, the job record never says so
                self.polls = getattr(self, 'polls', 0) + 1
                assert self.polls < 50, 'a stale job polled forever'
                return {'status': 'COMPILING'}
            return super().job(jid)

    api = LateApi()
    r, summary = clocked_run(cfg, api, Clock())
    assert api.posted.count(('def', 'XB001')) == 1
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'live' and st['bundle:XB001']['id'] == 'id-late'
    assert summary['live'] == 7


def test_a_publish_job_lost_again_and_again_waits_for_a_person(split):
    d, cfg = split
    api = FakeApi(script={'XB001': [('COMPILING', None)] * 1000})
    r, summary = clocked_run(cfg, api, Clock())
    assert api.posted.count(('def', 'XB001')) == R.LOST_CAP + 1
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'give_up'
    assert 'bundle:XB001' in summary['stopped']


def test_a_lost_pending_proof_is_not_adopted_at_a_restart(split):
    # reconcile adopts a live proof with our text, PENDING included; the lost one must not count
    d, cfg = split
    sol = (d / 'out' / 'solutions' / 'Sol_A_low_s2.lean').read_text()
    api = GuardedApi(published={'A.top': 'TOP', 'XB000': 'b0', 'XB001': 'b1', 'A.low_s2': 's0', 'A.mid_s2': 's1'})
    api.proofs['A.low_s2'] = [{'id': 'old', 'author': 'dbenbenn', 'status': 'PENDING', 'content': sol}]
    (d / 'run_state.json').write_text(json.dumps({'piece:A.low': {
        'state': 'todo', 'history': {'lost': 1}, 'lost': ['old'], 'last': 'no verdict after 3.0 h'}}))
    r, summary = clocked_run(cfg, api, Clock())
    assert api.posted.count(('verify', 'A.low_s2')) == 1
    assert 'old' in api.also['A.low_s2']
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'live' and st['piece:A.low']['id'] != 'old'


def test_reconcile_says_how_many_items_it_looks_up_before_sending(split):
    # q150 (2026-11-02): a restarted publisher spent 14 minutes in silent live-proof lookups (2-3 s an
    # item) before its first PROGRESS line, and looked hung
    d, cfg = split
    run(cfg, FakeApi())
    lines = (d / 'PROGRESS.log').read_text().splitlines()
    assert 'reconcile  looking up 7 items' in lines[0] and 'submit' in lines[1]
    run(cfg, FakeApi())                                           # everything live: nothing to look up, no line
    assert sum('reconcile' in l for l in (d / 'PROGRESS.log').read_text().splitlines()) == 1


def test_a_bundle_waits_while_our_sketch_accepted_proof_leaves_its_import_open(split):
    # q153 (2026-11-09): bundle OAIQ098G362 imports two statements whose pieces were SKETCH_ACCEPTED (live) while the
    # statements stayed Open (their proofs import Open statements); it was sent, refused "Imported platform theorems
    # must be Proved at submission time", and stopped for a person with nine bundles behind it
    d, cfg = split
    plan = json.loads(json.dumps(PLAN))
    plan['bundles'][1]['statements'] = ['A.low']
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'lib' / 'Def_XB001.lean').write_text(
        'import Mathlib\nimport Definitions.Def_XB000\nimport Theorems.Thm_A_low_s2\n\ndef XB001.k : Nat := 1\n')
    api = FakeApi(script={'verify:A.low_s2': [('SKETCH_ACCEPTED', None)] * 5})
    r, s = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.low']['state'] == 'live'                                 # our proof, a sketch
    assert st.get('bundle:XB001', {}).get('state', 'todo') == 'todo'            # waits, not sent, not stopped
    assert ('def', 'XB001') not in api.posted
    api.proved.add('A_low_s2')                                                  # the statement is Proved now
    r, s = run(cfg, api)
    assert json.loads((d / 'run_state.json').read_text())['bundle:XB001']['state'] == 'live'


def test_a_bundle_refused_for_an_unproved_import_waits_instead_of_stopping():
    m = 'Imported platform theorems must be Proved at submission time, but the following are not: X (status=Open).'
    assert V.classify('FAILED', m) == 'unproved_imports'
    assert V.decide('unproved_imports', {'unproved_imports': 3}, 'bundle') == 'retry'


def test_ready_sends_what_an_unpublished_bundle_needs_before_other_items_of_its_kind(split):
    # dbenbenn 2026-11-09: proofs blocking a bundle go first. XB001 imports A.mid (whose proof imports A.low);
    # A.aaa blocks nothing and would otherwise come first
    d, cfg = split
    plan = json.loads(json.dumps(PLAN))
    plan['bundles'][1]['statements'] = ['A.mid']
    plan['stubs'] = {'A.aaa': {'bundles': ['XB000']}, 'A.low': {'bundles': ['XB000']}, 'A.mid': {'bundles': ['XB000']}}
    plan['pieces']['A.mid']['bundles'] = ['XB000']
    plan['pieces']['A.aaa'] = {'bundles': ['XB000'], 'imports': []}
    (d / 'plan.json').write_text(json.dumps(plan))
    for n in ('A.aaa',):
        (d / 'out' / 'lib' / ('Thm_%s_s2.lean' % n.replace('.', '_'))).write_text(
            (d / 'out' / 'lib' / 'Thm_A_low_s2.lean').read_text().replace('A.low', n))
        (d / 'out' / 'solutions' / ('Sol_%s_s2.lean' % n.replace('.', '_'))).write_text(
            (d / 'out' / 'solutions' / 'Sol_A_low_s2.lean').read_text().replace('A.low', n))
        (d / 'explanations' / ('%s_s2.md' % n.replace('.', '_'))).write_text(EXPL)
        (d / 'prose' / ('%s_s2.md' % n.replace('.', '_'))).write_text('---\ntitle: Lemma A.aaa\n---\n\nIt holds.\n')
    r = R.Runner(cfg, FakeApi(), sleep=lambda s: None)
    for x in r.items:
        if x.startswith('statement:') or x == 'bundle:XB000':
            r.state[x] = {'state': 'live', 'id': 'id-' + x, 'history': {}}
    ready = [x for x in r.ready() if x.startswith('piece:')]
    assert set(ready[:2]) == {'piece:A.low', 'piece:A.mid'}, (ready, r.blocked)
    assert 'piece:A.aaa' in ready[2:], (ready, r.blocked)


# ---- stale sketches (q153, 2026-11-09; prove2me_feedback#21) ------------------------------------------------
# b9_5_contains was verified 0.28 s after its only import: it got SKETCH_ACCEPTED (the import was Open when it was
# checked) and never resolved to Proved once the import was, holding a bundle and ~1,200 items above it for a day.

def _clocked(cfg, api):
    t = [1_000_000.0]
    r = R.Runner(cfg, api, sleep=lambda s: t.__setitem__(0, t[0] + s), clock=lambda: t[0])
    return r, t


def test_a_sketch_accepted_with_its_import_at_the_same_moment_is_rechecked_and_resent(split):
    d, cfg = split
    api = FakeApi(script={'verify:A.mid_s2': [('SKETCH_ACCEPTED', None)]})
    r, t = _clocked(cfg, api)
    r.run()
    st = json.loads((d / 'run_state.json').read_text())
    assert st['piece:A.mid']['state'] == 'live' and 'A_mid_s2' in api.proved          # resent, now ACCEPTED
    assert [p for p in api.posted if p == ('verify', 'A.mid_s2')] == [('verify', 'A.mid_s2')] * 2
    assert 're-check' in api.also['A.mid_s2']
    assert 'recheck' in (d / 'PROGRESS.log').read_text()


def test_a_sketch_whose_import_is_really_open_is_not_resent(split):
    d, cfg = split
    api = FakeApi(script={'verify:A.mid_s2': [('SKETCH_ACCEPTED', None)], 'verify:A.low_s2': [('SKETCH_ACCEPTED', None)]})
    r, t = _clocked(cfg, api)
    r.run()
    assert [p for p in api.posted if p == ('verify', 'A.mid_s2')] == [('verify', 'A.mid_s2')]


def test_a_sketch_resting_on_someone_elses_open_statement_is_not_resent(split):
    # q806 (2026-12-13): a native carve's goal piece imported Open sibling milestones (Theorems.* of the plan's
    # external_defs); its own imports were Proved, so the stale recheck sent the same reduction again
    d, cfg = split
    plan = dict(PLAN, external_defs={'B.ext': 'Theorems.Thm_B_ext'})
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'solutions' / 'Sol_A_mid_s2.lean').write_text(
        'import Mathlib\nimport Theorems.Thm_B_ext\n\ntheorem solution : True := trivial\n')
    api = FakeApi(script={'verify:A.mid_s2': [('SKETCH_ACCEPTED', None)]},
                  published={'A.top': 'TOP', 'B.ext': 'id-B.ext'})
    r, t = _clocked(cfg, api)
    r.run()
    assert [p for p in api.posted if p == ('verify', 'A.mid_s2')] == [('verify', 'A.mid_s2')]
    assert 'recheck' not in (d / 'PROGRESS.log').read_text()


def test_a_sketch_resting_on_someone_elses_proved_statement_is_still_resent(split):
    d, cfg = split
    plan = dict(PLAN, external_defs={'B.ext': 'Theorems.Thm_B_ext'})
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'solutions' / 'Sol_A_mid_s2.lean').write_text(
        'import Mathlib\nimport Theorems.Thm_B_ext\n\ntheorem solution : True := trivial\n')
    api = FakeApi(script={'verify:A.mid_s2': [('SKETCH_ACCEPTED', None)]},
                  published={'A.top': 'TOP', 'B.ext': 'id-B.ext'})
    api.proved.add('B_ext')
    r, t = _clocked(cfg, api)
    r.run()
    assert [p for p in api.posted if p == ('verify', 'A.mid_s2')] == [('verify', 'A.mid_s2')] * 2


def test_a_bundle_waiting_long_for_proved_imports_finds_a_stale_sketch_below_it(split):
    d, cfg = split
    plan = json.loads(json.dumps(PLAN))
    plan['bundles'][1]['statements'] = ['A.mid']
    plan['stubs']['A.mid']['bundles'] = ['XB000']
    plan['pieces']['A.mid']['bundles'] = ['XB000']
    (d / 'plan.json').write_text(json.dumps(plan))
    (d / 'out' / 'lib' / 'Def_XB001.lean').write_text(
        'import Mathlib\nimport Definitions.Def_XB000\nimport Theorems.Thm_A_mid_s2\n\ndef XB001.k : Nat := 1\n')
    api = FakeApi()
    r, t = _clocked(cfg, api)
    for x in r.items:
        if x != 'bundle:XB001' and x != 'piece:A.top':
            r.state[x] = {'state': 'live', 'id': 'id-' + x.split(':', 1)[1].replace('A.', 'A.') + '_s2', 'history': {}}
    api.published.update({'A.low_s2': 'id-A.low_s2', 'A.mid_s2': 'id-A.mid_s2', 'XB000': 'id-XB000'})
    r.state['statement:A.low']['id'], r.state['statement:A.mid']['id'] = 'id-A.low_s2', 'id-A.mid_s2'
    r.state['piece:A.mid'].update(sketch=True, verdict_at=t[0] - 86400)    # long ago: no race window
    api.proved.add('A_low_s2')                                             # its import is Proved, it is not
    r.step()
    assert r.state['bundle:XB001'].get('state', 'todo') == 'todo'
    t[0] += R.STALE_BUNDLE_WAIT + 1
    r.step()
    assert r.state['piece:A.mid']['state'] in ('todo', 'inflight') and r.state['piece:A.mid'].get('recheck')


def test_an_import_over_the_parser_cap_is_a_platform_block_not_a_compile_error(split):
    # q361: every item importing a 1,425,670-byte comparator bundle failed so; "NEEDS A PERSON: compile_error"
    # sent workers to fix files that had nothing wrong
    d, cfg = split
    big = ('FAILED', 'definition does not compile: Source too large for import parser: 1425670 bytes (max 1048576)')
    api = FakeApi(script={'XB001': [big]})
    r, summary = run(cfg, api)
    assert api.posted.count(('def', 'XB001')) == 1
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'stop' and st['bundle:XB001']['history'] == {'platform_block': 1}
    log = (d / 'PROGRESS.log').read_text()
    assert 'PLATFORM BLOCK' in log and 'compile_error' not in log and '1048576' in log


def test_a_refused_post_over_the_parser_cap_says_platform_block(split):
    d, cfg = split
    msg = 'definition does not compile: Source too large for import parser: 1425670 bytes (max 1048576)'

    class Refusing(FakeApi):
        def submit_definition(self, body):
            if body['definition_name'] == 'XB001':
                raise RuntimeError(msg)
            return FakeApi.submit_definition(self, body)
    r, summary = run(cfg, Refusing())
    st = json.loads((d / 'run_state.json').read_text())
    assert st['bundle:XB001']['state'] == 'stop'
    log = (d / 'PROGRESS.log').read_text()
    assert 'PLATFORM BLOCK' in log, log


def test_already_exists_with_our_text_is_adopted(split):
    """q483 (2026-11-29): a statement post failed 'A theorem with name ... already exists' because an
    earlier post of the same item had published it meanwhile; split_run stopped it for a person, and
    everything importing it waited until a --reset let reconcile adopt it. Adopt it at once."""
    d, cfg = split

    class Dup(FakeApi):
        def job(self, jid):
            kind, name = self.jobs[jid]
            if name == 'A.low_s2' and name not in self.published:
                self.published[name] = 'id-first-post'          # the first post went through
                return {'status': 'FAILED', 'error_message': 'A theorem with name "A.low_s2" already exists'}
            return FakeApi.job(self, jid)

    api = Dup()
    r, summary = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['statement:A.low']['state'] == 'live' and st['statement:A.low']['id'] == 'id-first-post'
    assert st['piece:A.low']['state'] == 'live'             # its importers went ahead
    assert not summary['stopped']
    assert 'A.low_s2  publish  adopt id-first-post' in (d / 'PROGRESS.log').read_text()


def test_already_exists_with_other_text_still_stops(split):
    d, cfg = split

    class Dup(FakeApi):
        def job(self, jid):
            kind, name = self.jobs[jid]
            if name == 'A.low_s2':
                self.foreign[name] = {'id': 'theirs', 'author': 'someone', 'preamble': 'import Mathlib',
                                      'formal_statement': 'theorem A.low_s2 : False := by sorry'}
                return {'status': 'FAILED', 'error_message': 'A theorem with name "A.low_s2" already exists'}
            return FakeApi.job(self, jid)

    api = Dup()
    r, summary = run(cfg, api)
    st = json.loads((d / 'run_state.json').read_text())
    assert st['statement:A.low']['state'] == 'stop'
    assert 'statement:A.low' in summary['stopped']


def test_writes_slot_report_each_pass(split):
    # the monitor's Publishing page charts slot use from <state>_slots.json (dbenbenn 2026-12-16)
    d, cfg = split
    r = R.Runner(dict(cfg, jobs=1), FakeApi(), sleep=lambda s: None)
    r.reconcile()
    r.step()
    rep = json.load(open(r.slots_path()))
    assert rep['jobs'] == 1 and rep['piece_jobs'] == R.PIECE_JOBS and rep['pid'] == os.getpid()
    assert set(rep['inflight']) == set(rep['waiting']) == {'bundle', 'statement', 'piece'}
    assert sum(rep['inflight'][k] for k in ('bundle', 'statement')) <= 1
    r.step()                                                  # XB000 live; XB001 and A.low_s2 want the one slot
    rep = json.load(open(r.slots_path()))
    assert sum(rep['inflight'][k] for k in ('bundle', 'statement')) == 1 and sum(rep['waiting'].values()) >= 1
    r.run()
    rep = json.load(open(r.slots_path()))
    assert sum(rep['inflight'].values()) == 0 and sum(rep['waiting'].values()) == 0


def test_a_line_over_the_scanner_limit_is_not_sent(split):
    # q841: a 538k-character line timed out in prove2.me's token scanner on all 25 tries; such a file waits
    # for a person instead (blocked, listed by the dry run), unless RUN.json "allow_long_lines" names it
    from p2mlib.leantext import SCANNER_LINE_LIMIT
    d, cfg = split
    r = R.Runner(cfg, FakeApi(), sleep=lambda s: None)
    x = 'piece:A.low'
    f = r.info(x)['file']
    open(f, 'a').write('\n-- ' + 'x' * (SCANNER_LINE_LIMIT + 10) + '\n')
    why = r.check(x)
    assert why and 'token scanner' in why and 'wrap_carve_lines.py' in why
    assert x in r.unsendable()
    r2 = R.Runner(dict(cfg, allow_long_lines=[x]), FakeApi(), sleep=lambda s: None)
    assert r2.check(x) is None


def test_wrap_carve_lines_wraps_measures_and_restores_a_failure(split, tmp_path):
    # scripts/wrap_carve_lines.py (q841): wrap the long lines of items not yet live, in the publish copy and the
    # carve's own copy, check them with carve_measure, and put back the old files of any that fail
    import importlib.util
    spec = importlib.util.spec_from_file_location('wcl', os.path.join(os.path.dirname(__file__), '..', 'scripts',
                                                                      'wrap_carve_lines.py'))
    W = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(W)
    d, cfg = split
    carve = tmp_path / 'carve'
    (carve / 'publish').mkdir(parents=True)
    gen_out = carve / 'genout'
    (gen_out / 'solutions').mkdir(parents=True)
    (carve / 'work').mkdir()
    (carve / 'config.json').write_text(json.dumps({'out': str(gen_out), 'work': str(carve / 'work')}))
    run_json = carve / 'publish' / 'run.json'
    run_json.write_text(json.dumps(cfg))
    long_term = 'theorem solution : True := (id (' + ' '.join(['(id'] * 4000) + ' trivial' + ')' * 4000 + '))'
    for n in ('A_low_s2', 'A_mid_s2'):
        text = 'import Mathlib\n\n' + long_term + '\n'
        (d / 'out' / 'solutions' / ('Sol_%s.lean' % n)).write_text(text)
        (gen_out / 'solutions' / ('Sol_%s.lean' % n)).write_text(text)
    json.dump({'piece:A.low': {'state': 'give_up'}}, open(cfg['state'], 'w'))
    c = {x['item']: x for x in W.candidates(str(carve), str(run_json))}
    assert set(c) == {'piece:A.low', 'piece:A.mid'}
    assert c['piece:A.low']['longest'][1] > 20000 and c['piece:A.low']['after'] <= 20000
    assert len(c['piece:A.low']['files']) == 2                               # both copies

    def fake_measure(cmd, stdout=None, stderr=None):
        assert '--only' in cmd and '--force' in cmd
        json.dump({'piece:A.low': {'ok': True}, 'piece:A.mid': {'ok': False}}, open(carve / 'work' / 'times.json', 'w'))
    ok = W.go(str(carve), str(run_json), list(c.values()), run=fake_measure, log=lambda m: None)
    assert ok == {'piece:A.low': True, 'piece:A.mid': False}
    low = (d / 'out' / 'solutions' / 'Sol_A_low_s2.lean').read_text()
    assert max(map(len, low.split('\n'))) <= 20000 and (gen_out / 'solutions' / 'Sol_A_low_s2.lean').read_text() == low
    assert (d / 'out' / 'solutions' / 'Sol_A_mid_s2.lean').read_text() == 'import Mathlib\n\n' + long_term + '\n'


# ---------------------------------------------------------------- an extension of a carve that is still publishing
def _parent(d, cfg, state):
    """The split extends another carve (`parents`): XB000 and A.low's statement are that carve's."""
    import hashlib
    p = d / 'parent'
    p.mkdir(exist_ok=True)
    (p / 'plan.json').write_text(json.dumps({'bundles': [PLAN['bundles'][0], {'name': 'XB777', 'imports': [], 'nodes': []}],
                                             'stubs': {'A.low': {'bundles': ['XB000']}}, 'pieces': {}}))
    sha = lambda f: hashlib.sha1((d / 'out' / 'lib' / f).read_bytes()).hexdigest()
    rec = {'bundle:XB000': dict(id='P0', sha=sha('Def_XB000.lean')), 'statement:A.low': dict(id='P1', sha=sha('Thm_A_low_s2.lean'))}
    (p / 'run_state.json').write_text(json.dumps({x: dict(rec[x], state=s) for x, s in state.items()}))
    plan = json.loads(json.dumps(PLAN))
    del plan['pieces']['A.low']                                # a `stated` leaf: the parent proves it
    (d / 'plan.json').write_text(json.dumps(plan))
    return dict(cfg, parents=[{'plan': str(p / 'plan.json'), 'state': str(p / 'run_state.json')}])


def test_an_extension_never_sends_its_parents_items_and_waits_for_them(split):
    # q900 (EllipticRH extends q895's ShaAV, whose publisher is still at it): both plans hold the frozen bundles and
    # stated leaves, so two publishers would have posted the same names
    d, cfg = split
    cfg = _parent(d, cfg, {'bundle:XB000': 'inflight'})
    api = FakeApi()
    passes = []

    def sleep(s):                                              # the parent's publisher gets on while this one waits
        passes.append([x for x in api.posted])
        if len(passes) == 2:
            api.published['XB000'] = 'P0'
            _parent(d, cfg, {'bundle:XB000': 'live'})
        if len(passes) == 5:
            api.published['A.low_s2'] = 'P1'
            _parent(d, cfg, {'bundle:XB000': 'live', 'statement:A.low': 'live'})
        assert len(passes) < 60
    r = R.Runner(cfg, api, sleep=sleep)
    s = r.run()
    assert passes[1] == [] and ('def', 'XB001') in passes[4]
    assert ('def', 'XB000') not in api.posted and ('thm', 'A.low_s2') not in api.posted
    assert ('verify', 'A.mid_s2') in api.posted and ('verify', 'A.mid_s2') not in passes[4]    # it imports A.low
    st = json.loads((d / 'run_state.json').read_text())
    assert (st['bundle:XB000']['id'], st['bundle:XB000']['state']) == ('P0', 'live')
    assert s['live'] == s['total'] and not s['stopped']


def test_a_parents_live_item_with_another_text_is_not_adopted(split):
    d, cfg = split
    cfg = _parent(d, cfg, {'bundle:XB000': 'live', 'statement:A.low': 'live'})
    (d / 'out' / 'lib' / 'Def_XB000.lean').write_text('import Mathlib\n\ndef XB000.k : Nat := 2\n')
    r = R.Runner(cfg, FakeApi(), sleep=lambda s: None)
    with pytest.raises(R.LiveMismatch):
        r.run()
    assert r.api.posted == []


def test_the_run_ends_when_the_parents_publisher_has_been_silent_for_long(split):
    d, cfg = split
    cfg = _parent(d, cfg, {'bundle:XB000': 'inflight'})
    old = os.path.getmtime(cfg['parents'][0]['state']) - R.RELEASE_OPEN_HOURS * 3600 - 60
    os.utime(cfg['parents'][0]['state'], (old, old))
    r, s = run(cfg, FakeApi())
    assert s['live'] == 0 and r.api.posted == []
    assert 'parent' in s['blocked']['bundle:XB000']


def test_a_dry_run_asks_no_prose_for_a_parents_items(split):
    d, cfg = split
    cfg = _parent(d, cfg, {'bundle:XB000': 'inflight'})
    os.remove(d / 'prose' / 'XB000.md')
    out = R.Runner(cfg, FakeApi()).dry_run(read=False)
    assert out['unsendable'] == {} and out['ready'] == []
