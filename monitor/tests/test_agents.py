"""agents.py: safe file serving, summaries, phases, goals and the quota sampler."""
import json
import os

import pytest

import agents as A

NOW = 1793010000


def rl(five, seven, r5=1793012400, r7=1793289600):
    return json.dumps({'type': 'rate_limit_event', 'rate_limit_info': {'unifiedWindows': {
        'five_hour': {'utilization': five, 'resetsAt': r5}, 'seven_day': {'utilization': seven, 'resetsAt': r7}}}}) + '\n'


@pytest.fixture
def proc(tmp_path, monkeypatch):
    """A fake /proc: agents are alive only when a test gives them a process."""
    p = tmp_path / 'proc'
    p.mkdir()
    monkeypatch.setattr(A, 'PROC_DIR', str(p))
    return p


def fake_process(proc, *argv):
    d = proc / str(1000 + len(list(proc.iterdir())))
    d.mkdir()
    (d / 'cmdline').write_bytes(b'\0'.join(a.encode() for a in argv) + b'\0')


def make_agent(root, name, state='running', ended=None, cost=1.5, key='none', transcript='', proc=None):
    """An agent directory; with `proc`, a running agent also gets its launcher process (agent.py --dir)."""
    if proc is not None and state == 'running':
        fake_process(proc, 'python3', 'agent.py', '--dir', str(root / name), '--name', name)
    d = root / name
    d.mkdir()
    (d / 'meta.json').write_text(json.dumps({'name': name, 'model': 'claude-sonnet-5-5', 'mode': 'dry'}))
    st = {'name': name, 'state': state, 'started': '2026-10-26T11:13:23+0100', 'apiKeySource': key,
          'model': 'claude-sonnet-5-5'}
    if ended:
        st['ended'] = ended
    (d / 'state.json').write_text(json.dumps(st))
    (d / 'usage.json').write_text(json.dumps({'estimated_cost_usd': cost, 'cost_is_exact': False}))
    (d / 'last_text.txt').write_text('patching\nthree sites')
    (d / 'transcript.jsonl').write_text(transcript)
    (d / 'brief.md').write_text('# brief')
    return d


# ---- path safety ----

def test_safe_path_allows_only_listed_files_in_plain_names(tmp_path):
    make_agent(tmp_path, 'a1')
    ok = A.safe_path(str(tmp_path), 'a1', 'transcript.jsonl')
    assert ok == str(tmp_path / 'a1' / 'transcript.jsonl')
    for name, f in (('a1', 'last_text.txt'), ('a1', '../a1/state.json'), ('a1', '/etc/passwd'), ('..', 'state.json'),
                    ('a1/..', 'state.json'), ('', 'state.json'), ('.hidden', 'state.json'), ('a1', 'unit.log'),
                    ('missing', 'state.json'), ('a1\x00', 'state.json')):
        assert A.safe_path(str(tmp_path), name, f) is None


def test_safe_path_rejects_symlinks_that_leave_the_agent_dir(tmp_path):
    d = make_agent(tmp_path, 'a1')
    secret = tmp_path / 'secret.txt'
    secret.write_text('x')
    (d / 'brief.md').unlink()
    (d / 'brief.md').symlink_to(secret)
    assert A.safe_path(str(tmp_path), 'a1', 'brief.md') is None
    (tmp_path / 'evil').symlink_to(d)                 # an agent name that is itself a link elsewhere
    outside = tmp_path / 'outside'
    outside.mkdir()
    (outside / 'state.json').write_text('{}')
    (tmp_path / 'link').symlink_to(outside)
    assert A.safe_path(str(tmp_path), 'link', 'state.json') is None


# ---- byte ranges ----

def test_read_range_whole_lines_only(tmp_path):
    p = tmp_path / 't.jsonl'
    p.write_bytes(b'one\ntwo\nthree\nfour-partial')
    data, s, e, size = A.read_range(str(p), 0)
    assert data == b'one\ntwo\nthree\n' and (s, e, size) == (0, 14, 26)
    data, s, e, _ = A.read_range(str(p), 14)           # polling from `end`: the partial line waits
    assert data == b'' and e == 14
    p.write_bytes(b'one\ntwo\nthree\nfour\n')
    data, s, e, _ = A.read_range(str(p), 14)
    assert data == b'four\n' and e == 19
    data, s, e, _ = A.read_range(str(p), -9)           # from the tail, beginning mid-line: skip to the next
    assert data == b'four\n' and s == 14


def test_read_range_cap_and_overlong_lines(tmp_path):
    p = tmp_path / 't.jsonl'
    p.write_bytes(b'aa\n' * 10)
    data, s, e, size = A.read_range(str(p), 0, limit=10)
    assert data == b'aa\naa\naa\n' and e == 9 and size == 30
    p.write_bytes(b'x' * 100 + b'\nok\n')
    data, s, e, _ = A.read_range(str(p), 0, limit=20)  # one line longer than the cap is skipped
    assert data == b'' and e == 20
    data, s, e, _ = A.read_range(str(p), e, limit=200)
    assert data == b'ok\n'


# ---- the summary ----

def test_agents_json_shape_grouping_and_auth(tmp_path, proc):
    make_agent(tmp_path, 'run1', proc=proc)
    make_agent(tmp_path, 'run2', key='ANTHROPIC_API_KEY', proc=proc)
    make_agent(tmp_path, 'fin', state='done', ended='2026-10-26T11:20:00+0100')
    make_agent(tmp_path, 'old', state='done', ended='2026-10-20T11:20:00+0100')
    (tmp_path / 'queue').mkdir()                        # not an agent: no state.json
    now = A.parse_time('2026-10-26T12:00:00+0100')
    out = A.agents_json(str(tmp_path), now, jobs=str(tmp_path / 'nojobs'), ports=str(tmp_path / 'noports'))
    assert [r['name'] for r in out['running']] == ['run1', 'run2'] or [r['name'] for r in out['running']] == ['run2', 'run1']
    assert [r['name'] for r in out['recent']] == ['fin'] and out['hidden'] == 1
    r = {x['name']: x for x in out['running']}
    assert r['run1']['auth'] == 'subscription' and r['run2']['auth'] == 'key'
    one = r['run1']
    assert set(one) >= {'name', 'model', 'auth', 'state', 'started', 'ended', 'cost', 'cost_series', 'last_text',
                        'goals', 'phases'}
    assert one['last_text'] == 'patching three sites' and one['cost'] == 1.5 and one['phases'] is None
    json.dumps(out)


def test_goals_from_registry_by_batch_name():
    reg = {'batches': {'10': {'name': 'oaiq-010', 'modules': ['M.A']}, '11': {'name': 'oaiq-011', 'modules': ['M.B']}},
           'groups': {'M.A': {'goals': ['T.one', 'T.two'], 'ids': {'T.one': 'id-1'}}, 'M.B': {'goals': [], 'ids': {}}}}
    g = A.goals_for('oaiq-010', reg)
    assert g == [{'name': 'T.one', 'id': 'id-1', 'url': 'https://prove2.me/theorems/id-1'},
                 {'name': 'T.two', 'id': None, 'url': None}]
    assert A.goals_for('nobody', reg) == [] and A.goals_for('x', None) == []


def test_cost_history_records_changes_only(tmp_path):
    make_agent(tmp_path, 'a', cost=1.0)
    h = {'gone': [[1, 2]]}
    A.record_costs(h, str(tmp_path), NOW)
    A.record_costs(h, str(tmp_path), NOW + 30)
    (tmp_path / 'a' / 'usage.json').write_text(json.dumps({'estimated_cost_usd': 1.2}))
    A.record_costs(h, str(tmp_path), NOW + 60)
    assert h == {'a': [[NOW, 1.0], [NOW + 60, 1.2]]}
    A.record_costs(h, str(tmp_path), NOW + 3 * 86400)
    assert h['a'] == [[NOW + 3 * 86400, 1.2]] or h['a'][-1][1] == 1.2


# ---- phases ----

def test_pipeline_view_collapses_steps_into_stages():
    st = {'steps': {'fetch': {'status': 'done'}, 'filter_patches': {'status': 'skipped'}, 'port': {'status': 'done'},
                    'build': {'status': 'done'}, 'wsbuild': {'status': 'running'}}}
    v = A.pipeline_view(st)
    by = {s['name']: s['status'] for s in v['stages']}
    assert by['fetch'] == 'done' and by['port'] == 'done'
    assert by['build'] == 'running' and by['graph'] == 'pending' and v['current'] == 'build'
    assert [s['name'] for s in v['stages']][-1] == 'publish'
    st['steps']['wsbuild']['status'] = 'failed'
    assert A.pipeline_view(st)['current'] == 'build'
    assert A.pipeline_view({'steps': {'build': {'status': 'done'}}})['stages'][2]['status'] == 'partial'
    assert A.pipeline_view({})['current'] == 'fetch'


def test_phases_find_carve_dirs_and_count_live_items(tmp_path):
    jobs, ports = tmp_path / 'jobs', tmp_path / 'ports'
    t1 = jobs / 'ag' / 't1'
    (t1 / 'publish').mkdir(parents=True)
    (t1 / 'pipeline_state.json').write_text(json.dumps({'steps': {'fetch': {'status': 'done'}, 'publish': {'status': 'running'}}}))
    (t1 / 'publish' / 'run_state.json').write_text(json.dumps({
        'bundle:B': {'state': 'live'}, 'piece:P1': {'state': 'live'}, 'piece:P2': {'state': 'pending'},
        'statement:P1': {'state': 'live'}}))
    (ports / 'ag').mkdir(parents=True)
    (ports / 'ag' / 'pipeline_state.json').write_text(json.dumps({'steps': {'fetch': {'status': 'running'}}}))
    ph = A.phases_for('ag', str(jobs), str(ports))
    assert sorted(d['name'] for d in ph['dirs']) == ['ag', 't1']
    d = {x['name']: x for x in ph['dirs']}
    assert (d['t1']['live'], d['t1']['total']) == (2, 3) and d['t1']['current'] == 'publish'
    assert d['ag']['live'] is None
    assert A.phases_for('other', str(jobs), str(ports)) is None
    # the carve's own monitoring section (carvemonitor.section_id), whose phase history the card charts
    import hashlib
    assert d['t1']['section'] == 'carve-' + hashlib.sha1(os.path.realpath(str(t1)).encode()).hexdigest()[:10]



def test_a_retry_shows_the_carve_of_the_earlier_batch_it_resumes(tmp_path):
    # 2026-10-31: q141-boltzmann-retry resumed oaiq-080's carve in ports/oaiq-080/bz and showed
    # "pipeline: setting up" for hours, since only its own job and ports dirs were searched
    jobs, ports = tmp_path / 'jobs', tmp_path / 'ports'
    bz = ports / 'oaiq-080' / 'bz'
    bz.mkdir(parents=True)
    (bz / 'pipeline_state.json').write_text(json.dumps({'steps': {'publish': {'status': 'running'}}}))
    other = jobs / 'oaiq-079' / 'x'                     # another module's carve: not shown
    other.mkdir(parents=True)
    (other / 'pipeline_state.json').write_text('{}')
    reg = {'batches': {'79': {'name': 'oaiq-079', 'modules': ['M.Other'], 'launched': 5},
                       '80': {'name': 'oaiq-080', 'modules': ['M.Bz'], 'launched': 10},
                       '141': {'name': 'q141-bz-retry', 'modules': ['M.Bz'], 'launched': 20, 'retry': True}},
           'groups': {}}
    ph = A.phases_for('q141-bz-retry', str(jobs), str(ports), reg)
    assert [(d['name'], d['earlier']) for d in ph['dirs']] == [('oaiq-080/bz', 'oaiq-080')]
    assert ph['dirs'][0]['current'] == 'publish'
    own = jobs / 'q141-bz-retry' / 'bz2'                # a fresh carve of its own comes first
    own.mkdir(parents=True)
    (own / 'pipeline_state.json').write_text('{}')
    ph = A.phases_for('q141-bz-retry', str(jobs), str(ports), reg)
    assert [d['name'] for d in ph['dirs']] == ['bz2', 'oaiq-080/bz'] and ph['dirs'][0]['earlier'] is None
    # the earlier batch itself does not borrow its successor's dirs
    assert [d['name'] for d in A.phases_for('oaiq-080', str(jobs), str(ports), reg)['dirs']] == ['bz']


def test_agents_json_carries_the_queue_overview(tmp_path):
    ov = {'counts': {'waiting': 0, 'retry_waiting': 6}}
    out = A.agents_json(str(tmp_path), NOW, queue=ov)
    assert out['queue'] == ov and A.agents_json(str(tmp_path), NOW)['queue'] is None

# ---- quota ----

def test_quota_event_takes_last_and_survives_garbage():
    text = rl(0.1, 0.36) + 'not json rate_limit_event\n' + rl(0.11, 0.37)
    assert A.quota_event(text) == {'five_hour': (11.0, 1793012400), 'seven_day': (37.0, 1793289600)}
    assert A.quota_event('{"type":"assistant"}\n') is None
    assert A.quota_event('{"type":"rate_limit_event","rate_limit_info":{}}\n') is None


def test_update_quota_reads_only_new_bytes_and_prefers_newest_file(tmp_path):
    a = make_agent(tmp_path, 'a', transcript='{"type":"x"}\n' + rl(0.10, 0.30))
    b = make_agent(tmp_path, 'b', transcript=rl(0.50, 0.60))
    os.utime(a / 'transcript.jsonl', (NOW - 100, NOW - 100))
    os.utime(b / 'transcript.jsonl', (NOW - 200, NOW - 200))
    q = A.update_quota({}, str(tmp_path), NOW)
    assert q['series'] == [[NOW, 10.0, 1793012400, 30.0, 1793289600]]       # a was written later than b
    pos = dict(q['offsets'])
    A.update_quota(q, str(tmp_path), NOW + 30)
    assert q['offsets'] == pos and len(q['series']) == 1                     # nothing new: nothing read, no sample
    with open(a / 'transcript.jsonl', 'a') as f:
        f.write(rl(0.12, 0.31) + '{"type":"partial"')                        # an unfinished line is left unread
    A.update_quota(q, str(tmp_path), NOW + 60)
    assert q['series'][-1] == [NOW + 60, 12.0, 1793012400, 31.0, 1793289600]
    assert q['offsets'][str(a / 'transcript.jsonl')] < os.path.getsize(a / 'transcript.jsonl')
    A.update_quota(q, str(tmp_path), NOW + 8 * 86400)
    assert all(r[0] >= NOW + 86400 for r in q['series'])                     # 7 days kept
    (a / 'transcript.jsonl').unlink()
    A.update_quota(q, str(tmp_path), NOW + 8 * 86400 + 30)
    assert str(a / 'transcript.jsonl') not in q['offsets']


def rl7(seven, r7=1793289600):
    """A rate_limit_event as sent since 2026-10-31: only the seven-day window."""
    return json.dumps({'type': 'rate_limit_event', 'rate_limit_info': {'rateLimitType': 'seven_day', 'unifiedWindows': {
        'seven_day': {'utilization': seven, 'resetsAt': r7}}}}) + '\n'


def test_an_event_with_only_the_seven_day_window_still_counts(tmp_path):
    # since 2026-10-31 22:24 the records carry no five_hour window; requiring both froze the chart
    assert A.quota_event(rl7(0.54)) == {'seven_day': (54.0, 1793289600)}
    make_agent(tmp_path, 'a', transcript=rl(0.1, 0.3) + rl7(0.54))
    q = A.update_quota({}, str(tmp_path), NOW)
    assert q['series'] == [[NOW, None, None, 54.0, 1793289600]]


def test_update_quota_big_first_file_reads_only_the_tail(tmp_path):
    big = '{"type":"x","pad":"' + 'p' * 1000 + '"}\n'
    make_agent(tmp_path, 'a', transcript=rl(0.9, 0.9) + big * 600 + rl(0.2, 0.4))
    q = A.update_quota({}, str(tmp_path), NOW)
    assert q['series'][-1][1] == 20.0


def test_a_running_agent_whose_process_is_gone_shows_as_died(tmp_path, proc):
    # 2026-11-01: a full disk killed four agents before they could write their final state; the card
    # went on listing them as running next to the live ones (8 shown, 4 real)
    root = tmp_path / 'agents'
    root.mkdir()
    make_agent(root, 'live', proc=proc)
    make_agent(root, 'dead')
    make_agent(root, 'long-dead')
    now = A.parse_time('2026-10-26T12:00:00+0100')
    os.utime(root / 'dead' / 'transcript.jsonl', (now - 3600, now - 3600))
    os.utime(root / 'long-dead' / 'transcript.jsonl', (now - 3 * 86400, now - 3 * 86400))
    out = A.agents_json(str(root), now, jobs=str(tmp_path / 'nojobs'), ports=str(tmp_path / 'noports'))
    assert [r['name'] for r in out['running']] == ['live']
    assert [(r['name'], r['state']) for r in out['recent']] == [('dead', 'died')]
    assert 'no process' in out['recent'][0]['note'] and out['hidden'] == 1


def test_the_claude_process_alone_also_counts_as_alive(tmp_path, proc):
    root = tmp_path / 'agents'
    root.mkdir()
    make_agent(root, 'q1')
    fake_process(proc, 'claude', '-p', '--name', 'headless-q1')
    out = A.agents_json(str(root), NOW, jobs=str(tmp_path / 'nojobs'), ports=str(tmp_path / 'noports'))
    assert [r['name'] for r in out['running']] == ['q1']


def test_state_view_marks_a_dead_running_agent(tmp_path, proc):
    root = tmp_path / 'agents'
    root.mkdir()
    make_agent(root, 'live', proc=proc)
    make_agent(root, 'dead')
    make_agent(root, 'fin', state='done')
    view = lambda n: json.loads(A.state_view(str(root), n, (root / n / 'state.json').read_bytes()))
    assert view('live')['state'] == 'running' and view('fin')['state'] == 'done'
    assert view('dead')['state'] == 'died' and 'no process' in view('dead')['note']
    assert A.state_view(str(root), 'dead', b'not json') == b'not json'


def test_carve_goals(tmp_path):
    """A carve section links its targets: ids from the queue registry, else from the carve's run_state."""
    q = tmp_path / 'q'
    (q / 'publish').mkdir(parents=True)
    (q / 'pipeline.json').write_text(json.dumps({'targets': ['OAI.a', 'OAI.b', 'OAI.c']}))
    (q / 'publish' / 'run_state.json').write_text(json.dumps({'piece:OAI.b': {'id': 'bbb'}, 'bundle:X': {'id': 'x'}}))
    reg = {'groups': {'Mod.Main': {'ids': {'OAI.a': 'aaa'}}}}
    sec = {'id': 'carve-0123456789', 'title': 'q1-x carve %s: Mod.Main' % q}
    g = A.carve_goals(sec, reg)
    assert [(x['name'], x['id']) for x in g] == [('OAI.a', 'aaa'), ('OAI.b', 'bbb'), ('OAI.c', None)]
    assert g[0]['url'] == 'https://prove2.me/theorems/aaa' and g[2]['url'] is None
    assert A.carve_goals(dict(sec, title='Carve %s: Mod.Main' % q), None)[1]['id'] == 'bbb'
    assert A.carve_goals(dict(sec, id='other'), reg) == []
    assert A.carve_goals(dict(sec, title='q1-x carve %s/nope: M' % q), reg) == []


def test_parse_usage_percent_and_iso_reset():
    w = A.parse_usage({'five_hour': None, 'seven_day': {'utilization': 26.0, 'resets_at': '2026-12-03T15:59:59.507898+00:00'}})
    assert w == {'seven_day': (26.0, 1796313600)}
    assert A.parse_usage({'seven_day': {'utilization': 'x'}}) == {}
    assert A.parse_usage(None) == {}


def test_fetch_usage_refuses_expired_token(tmp_path):
    c = tmp_path / 'c.json'
    c.write_text(json.dumps({'claudeAiOauth': {'accessToken': 't', 'expiresAt': 1000}}))
    with pytest.raises(RuntimeError, match='expired'):
        A.fetch_usage(str(c), now=2000)


def test_update_quota_prefers_fresh_api_reading(tmp_path):
    d = tmp_path / 'a'; d.mkdir()
    (d / 'transcript.jsonl').write_text(json.dumps({'type': 'rate_limit_event', 'rate_limit_info': {'unifiedWindows': {
        'seven_day': {'utilization': 0.11, 'resetsAt': 1796313600}}}}) + '\n')
    api = {'t': NOW - 60, 'windows': {'seven_day': [26.0, 1796313600]}}
    q = A.update_quota({}, str(tmp_path), NOW, api=api)
    assert q['source'] == 'api' and q['series'][-1][3:] == [26.0, 1796313600]
    # a stale reading gives way to the transcripts
    (d / 'transcript.jsonl').open('a').write(json.dumps({'type': 'rate_limit_event', 'rate_limit_info': {'unifiedWindows': {
        'seven_day': {'utilization': 0.3, 'resetsAt': 1796313600}}}}) + '\n')
    q = A.update_quota(q, str(tmp_path), NOW + A.API_FRESH + 120, api=api)
    assert q['source'] == 'transcripts' and q['series'][-1][3] == 30.0


def test_a_retry_resumes_an_earlier_mission_carve(tmp_path):
    # 2026-12-02: carves under missions/<batch> broke the earlier-batch lookup (StopIteration, /agents.json 500)
    jobs, ports, missions = tmp_path / 'jobs', tmp_path / 'ports', tmp_path / 'missions'
    c = missions / 'q610' / 'carve128'
    c.mkdir(parents=True)
    (c / 'pipeline_state.json').write_text('{}')
    reg = {'batches': {'1': {'name': 'q610', 'modules': ['M'], 'launched': 1},
                       '2': {'name': 'q676-retry', 'modules': ['M'], 'launched': 2}}, 'groups': {}}
    ph = A.phases_for('q676-retry', str(jobs), str(ports), reg, str(missions))
    assert [(d['name'], d['earlier']) for d in ph['dirs']] == [('q610/carve128', 'q610')]


def test_a_carve_is_its_agents_by_goals_when_not_by_name(tmp_path):
    agents, ports = tmp_path / 'agents', tmp_path / 'ports'
    for n, a, b in (('q1', '2026-12-01T00:00:00+0100', '2026-12-02T00:00:00+0100'), ('q2', '2026-12-03T00:00:00+0100', None)):
        (agents / n).mkdir(parents=True)
        (agents / n / 'state.json').write_text(json.dumps({'state': 'running', 'started': a, 'ended': b}))
    d = ports / 'Thing'
    d.mkdir(parents=True)
    (d / 'pipeline.json').write_text('{"targets": ["G.a"]}')
    (d / 'pipeline_state.json').write_text('{"steps": {}}')
    reg = {'batches': {'1': {'name': 'q1', 'modules': ['m'], 'launched': 1}, '2': {'name': 'q2', 'modules': ['m'], 'launched': 2}},
           'groups': {'m': {'goals': ['G.a', 'G.b']}}}
    at = lambda s: os.utime(d / 'pipeline_state.json', (A.parse_time(s),) * 2)
    who = lambda: A.carve_agent(str(d), str(agents), [str(ports)], reg)
    mine = lambda: A.goal_carves('q2', reg, str(ports), str(tmp_path / 'm'), str(agents))
    at('2026-12-04T00:00:00+0100')
    assert who() == 'q2' and mine() == [str(d)]
    at('2026-12-01T12:00:00+0100')
    assert who() == 'q1' and mine() == []
    at('2026-12-02T12:00:00+0100')
    assert who() is None


def test_what_started_an_agent():
    reg = {'batches': {'1': {'name': 'q1'}}}
    k = lambda n, m={}: (A.started_by(n, m, reg) or {}).get('kind')
    assert k('q1') == 'queue' and k('w-x-2') == 'handoff' and k('m-gm-approved') == k('m-gm-submitted-2') == 'tracker'
    assert k('mine') is None and k('q1', {'by': {'kind': 'session', 'name': 'ab'}}) == 'session'
