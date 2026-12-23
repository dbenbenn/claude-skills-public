"""Job cards: launching, the recorded end, and the monitor's reading of systemd."""
import json
import os
import sys
import time

import pytest

import jobs as J
import monitor as M
import section as S

UP = {'LoadState': 'loaded', 'ActiveState': 'active', 'MainPID': '42', 'ControlGroup': '/x', 'CPUUsageNSec': '0'}
GONE = {'LoadState': 'not-found', 'ActiveState': 'inactive', 'MainPID': '0', 'ControlGroup': '', 'CPUUsageNSec': '[not set]'}
is_ = lambda d: lambda units: {u: dict(d, Id=u) for u in units}


class Run:
    def __init__(self, rc=0, err=''):
        self.args, self.returncode, self.stderr, self.stdout = None, rc, err, ''

    def __call__(self, args, **kw):
        self.args = args
        return self


def launch(tmp, sid='j', **kw):
    kw.setdefault('run', Run())
    return J.launch(sid, 'Job', ['python3', '-V'], cwd=str(tmp), home=str(tmp), ask=is_(GONE), **kw)


def read(tmp, sid='j'):
    return json.load(open(S.path_of(sid, str(tmp))))


def shown(tmp, mem, hist, ask, now=None):
    now = now or int(time.time())
    secs, problems = M.load_sections(str(tmp / 'sections'), now)
    assert problems == []
    J.refresh(secs, mem, hist, now, str(tmp), ask=ask)
    return secs[0]


def test_launch_starts_a_unit_of_its_own(tmp_path):
    r = Run()
    launch(tmp_path, run=r, env=['A=1'])
    assert r.args[0] == 'systemd-run' and '--unit=job-j.service' in r.args and 'A=1' in r.args
    assert any(a.startswith('ExecStopPost=') and '"job-ended" "j"' in a for a in r.args)
    cmd = r.args[r.args.index('--') + 1:]
    assert os.path.isabs(cmd[0]) and cmd[1:] == ['-V']
    assert read(tmp_path)['state'] == 'running'


def test_launch_refuses_a_running_id_a_missing_program_and_undoes_a_failed_start(tmp_path):
    with pytest.raises(ValueError, match='already running'):
        J.launch('j', 'Job', ['python3'], home=str(tmp_path), run=Run(), ask=is_(UP))
    with pytest.raises(ValueError, match='no such program'):
        J.launch('j', 'Job', ['./nope'], cwd=str(tmp_path), home=str(tmp_path), run=Run(), ask=is_(GONE))
    with pytest.raises(ValueError, match='boom'):
        launch(tmp_path, run=Run(1, 'boom'))
    assert not os.path.exists(S.path_of('j', str(tmp_path)))


@pytest.mark.parametrize('env,stopped,want', [
    (('success', 'exited', '0'), False, ('done', 'exited', 'exit code 0')),
    (('exit-code', 'exited', '3'), False, ('failed', 'exited', 'exit code 3')),
    (('signal', 'killed', 'KILL'), False, ('failed', 'killed', 'killed by SIGKILL')),
    (('oom-kill', 'killed', 'KILL'), False, ('failed', 'killed', 'killed: out of memory')),
    (('success', 'killed', 'TERM'), True, ('done', 'stopped', 'stopped on request')),
])
def test_outcome(env, stopped, want):
    assert J.outcome(dict(zip(('SERVICE_RESULT', 'EXIT_CODE', 'EXIT_STATUS'), env)), stopped) == want


def test_stopped_by_systemd_without_a_request_is_a_failure():
    assert J.outcome({'SERVICE_RESULT': 'success', 'EXIT_CODE': 'killed', 'EXIT_STATUS': 'TERM'})[0] == 'failed'


def test_ended_records_the_failure_with_an_alert(tmp_path):
    launch(tmp_path)
    J.ended('j', {'SERVICE_RESULT': 'signal', 'EXIT_CODE': 'killed', 'EXIT_STATUS': 'SEGV'}, str(tmp_path),
            ask=is_(dict(UP, CPUUsageNSec='7000000000')))
    s = read(tmp_path)
    assert s['state'] == 'failed' and 'SIGSEGV' in s['alerts'][0] and s['job']['cpu_secs'] == 7


def test_running_is_systemds_word_however_old_the_file(tmp_path):
    launch(tmp_path)
    mem, hist, now = {}, {}, int(time.time()) + 90000
    s = shown(tmp_path, mem, hist, is_(UP), now)
    assert s['state'] == 'running' and not s['stale'] and s['job']['now']['pid'] == 42
    s = shown(tmp_path, mem, hist, is_(dict(UP, CPUUsageNSec='60000000000')), now + 30)
    assert s['job']['now']['cores'] == 2.0
    s = shown(tmp_path, mem, hist, lambda u: None, now + 60)          # systemd can't be asked: not lost, not confirmed
    assert s['state'] == 'running' and s['job']['now'] == {'known': False}


def test_a_unit_gone_without_a_record_is_lost_but_not_right_after_the_launch(tmp_path):
    launch(tmp_path)
    now = int(time.time())
    assert shown(tmp_path, {}, {}, is_(GONE), now + 5)['state'] == 'running'
    s = shown(tmp_path, {}, {}, is_(GONE), now + 100)
    assert s['state'] == 'failed' and s['job']['result'] == 'lost' and read(tmp_path)['state'] == 'failed'


def test_an_end_recorded_between_the_two_reads_is_kept(tmp_path):
    launch(tmp_path)

    def ask(units):
        J.ended('j', {'SERVICE_RESULT': 'success', 'EXIT_CODE': 'exited', 'EXIT_STATUS': '0'}, str(tmp_path), ask=is_(UP))
        return is_(GONE)(units)
    s = shown(tmp_path, {}, {}, ask, int(time.time()) + 100)
    assert s['state'] == 'done' and s['job']['result'] == 'exited' and not s['alerts']


def test_counters_come_from_this_runs_log(tmp_path):
    log = tmp_path / 'l.log'
    log.write_text('lp 999\n')
    cs = J.counters_of([('LP', r'lp ([\d,]+)'), ('Nope', r'zz (\d+)')], [('LP', '~2000')])
    launch(tmp_path, log=str(log), counters=cs)
    mem, hist = {}, {}
    s = shown(tmp_path, mem, hist, is_(UP))
    assert s['phases'][0]['done'] == 0 and s['phases'][0]['note'] == 'not in the log yet'
    with open(log, 'a') as f:
        f.write('lp 10\rlp 20\nlp 1,300\n\x1b[31mred\x1b[0m\n')
    s = shown(tmp_path, mem, hist, is_(UP))
    assert s['phases'][0] == {'name': 'LP', 'done': 1300, 'total': 2000, 'estimated': True, 'state': 'running', 'note': ''}
    assert s['job']['tail'] == ['lp 20', 'lp 1,300', 'red']
    with pytest.raises(ValueError):
        J.counters_of([('x', r'\d+')], [])


def test_a_rerun_starts_its_history_afresh(tmp_path):
    launch(tmp_path)
    hist = {'j': {'LP': [[1, 5]]}}
    shown(tmp_path, {'j': {'started': 1, 'counts': {'LP': 5}}}, hist, is_(UP))
    assert hist == {}


def test_set_cannot_change_a_jobs_state_and_remove_refuses_a_running_one(tmp_path):
    launch(tmp_path)
    h = ['--home', str(tmp_path)]
    for bad in (['set', 'j', '--state', 'done'], ['remove', 'j']):
        with pytest.raises(SystemExit):
            S.main(h + bad)
    S.main(h + ['set', 'j', '--note', 'hello'])
    assert read(tmp_path)['note'] == 'hello' and read(tmp_path)['job']


def test_cli_run_keeps_the_commands_own_dashes(tmp_path, monkeypatch):
    got = {}
    monkeypatch.setattr(J, 'launch', lambda sid, title, cmd, **kw: got.update(cmd=cmd) or {'job': {'unit': 'u', 'log': 'l'}})
    S.main(['run', 'j', '--title', 'T', '--', 'env', '-i', '--', 'x', '--title', 'y'])
    assert got['cmd'] == ['env', '-i', '--', 'x', '--title', 'y']


def test_launcher_is_the_headless_agent_whose_unit_it_runs_in():
    assert S.writer(cgroup='0::/user.slice/app.slice/headless-t13-research.service\n') == {'agent': 't13-research'}


def test_no_process_badge_after_twenty_minutes():
    s = lambda running: [{'id': 'a', 'state': 'running', 'processes': [{}], 'running': running}]
    since = {}
    for t, run, want in ((0, [], False), (1000, [], False), (1300, [], True), (1400, [1], False), (1500, [], False)):
        secs = s(run)
        M.unseen(secs, since, t)
        assert ('no_process' in secs[0]) == want


def test_no_process_badge_at_once_on_a_stale_section():
    secs = [{'id': 'a', 'state': 'running', 'stale': True, 'processes': [{}], 'running': []}]
    M.unseen(secs, {}, 5)
    assert secs[0]['no_process'] == 5


def test_card_types(tmp_path):
    k = S.kind_of
    assert k('x', {'job': {'unit': 'u'}}) == 'job'
    assert k('headless-a', {'kind': 'script'}) == 'agent' and k('carve-1', {'kind': 'script'}) == 'carve'
    assert k('q', {'owner': 'systemd user unit oai-queue.service'}) == 'script' and k('q', {'owner': 'Claude'}) == 'report'
    h = ['--home', str(tmp_path)]
    S.main(h + ['set', 'r', '--title', 'R'])
    S.publish('s', 'S', home=str(tmp_path))
    S.main(h + ['set', 's', '--note', 'by hand'])
    assert read(tmp_path, 'r')['kind'] == 'report' and read(tmp_path, 's')['kind'] == 'script'


def test_a_jobs_own_cards_belong_to_the_agent_that_started_it(tmp_path, monkeypatch):
    monkeypatch.setattr(S, 'writer', lambda home=None: {'agent': 'a1'})
    launch(tmp_path)
    monkeypatch.undo()
    assert S.writer(str(tmp_path), '0::/app.slice/job-j.service\n') == {'agent': 'a1'}


def test_creator_is_kept_and_the_last_writer_recorded(tmp_path, monkeypatch):
    h = ['--home', str(tmp_path), 'set', 'r']
    for who in ('a1', 'a2'):
        monkeypatch.setenv('HEADLESS_AGENT_NAME', who)
        S.main(h + ['--title', 'R'])
    assert read(tmp_path, 'r')['by'] == {'agent': 'a1'} and read(tmp_path, 'r')['last_by'] == {'agent': 'a2'}


def test_parent_of_cards_written_before_creators_were_recorded():
    p = lambda **s: M.parent_name(dict({'id': 'x'}, **s), lambda n: n in ('a1', 'q9'))
    assert p(by={'agent': 'zz'}, owner='worker a1') == 'zz' and p(by={'session': 's'}, owner='worker a1') is None
    assert p(owner='Claude worker a1') == 'a1' and p(id='q9') == 'q9' and p(owner='Claude session') is None


def report(**k):
    return dict({'id': 'r', 'kind': 'report', 'state': 'waiting', 'stale': True, 'age_secs': 5000,
                 'parent': {'name': 'a1'}}, **k)


def test_a_stale_report_of_an_ended_agent_is_retired_and_later_leaves():
    ho = [{'key': 'old', 'state': 'done', 'from': 'a1'},
          {'key': 'h2', 'state': 'waiting', 'from': 'w9', 'hold': '/m/a1/HOLD', 'section': 'carve-1'}]
    since, ended = {}, lambda n: 'done'
    s, = M.retire([report()], since, 100, ended, ho)
    assert s['state'] == 'done' and s['retired']['was'] == 'waiting' and s['retired']['handoff'] == 'h2'
    assert s['retired']['section'] == 'carve-1' and since == {'r': 100}
    assert M.retire([report()], since, 100 + 86401, ended) == [] and since == {'r': 100}
    assert M.retire([report(stale=False)], since, 200, ended)[0]['state'] == 'waiting' and since == {}


@pytest.mark.parametrize('k,state', [
    ({}, 'running'), ({'alerts': ['x']}, 'done'), ({'running': [1]}, 'done'), ({'kind': 'script'}, 'done'),
    ({'parent': None}, 'done')])
def test_reports_that_stay(k, state):
    assert M.retire([report(**k)], {}, 100, lambda n: state)[0]['state'] == 'waiting'


def test_a_running_last_writer_keeps_the_card_and_a_sessions_card_goes_after_a_day():
    s = report(last_by={'agent': 'w1'})
    assert M.retire([s], {}, 1, {'a1': 'done', 'w1': 'running'}.get)[0]['state'] == 'waiting'
    assert M.retire([report(parent=None, age_secs=90000)], {}, 1, lambda n: None)[0]['state'] == 'done'


def test_an_old_note_of_an_active_agent_is_not_stale_but_a_silent_agent_is_flagged():
    def judged(quiet, **k):
        s = report(**k)
        s['parent'] = {'name': 'a1', 'state': 'running', 'active': 100000 - quiet}
        M.judge_agents([s], 100000)
        return s
    s = judged(500)
    assert not s['stale'] and s['note_old']
    assert judged(10000)['stale'] and 'silent' not in judged(10000)
    assert judged(10000, kind='agent', stale=False)['silent'] == 90000
    assert 'silent' not in judged(7300, kind='agent', stale=False)


def test_count_counts_this_runs_lines_across_samples(tmp_path):
    log = tmp_path / 'l.log'
    log.write_text('ok [9/9] Built z\n')
    launch(tmp_path, log=str(log), counters=J.counters_of([], [('Built', '3')], [('Built', r'\] Built ')]))
    mem = {}

    def add(x):
        with open(log, 'a') as f:
            f.write(x)
        return shown(tmp_path, mem, {}, is_(UP))['phases'][0]['done']
    assert [add(''), add('ok [2/3] Built b\nok [1/3] Bu'), add('ilt a\nbad [3/3] FAIL c\n'), add('')] == [0, 1, 2, 2]


FAIL = {'SERVICE_RESULT': 'success', 'EXIT_CODE': 'killed', 'EXIT_STATUS': 'TERM'}


def test_a_unit_restarted_through_systemctl_is_running_again(tmp_path):
    launch(tmp_path)
    J.ended('j', FAIL, str(tmp_path), ask=is_(UP))
    assert shown(tmp_path, {}, {}, is_(dict(UP, ActiveState='deactivating')))['state'] == 'failed'     # its ExecStopPost still runs
    now = int(time.time()) + 100
    s = shown(tmp_path, {}, {}, is_(UP), now)
    assert s['state'] == 'running' and not s['alerts'] and 'ended' not in s['job'] and s['job']['started'] == now
    assert read(tmp_path)['state'] == 'running'
    J.ended('j', FAIL, str(tmp_path), ask=is_(UP))                              # a later failure is recorded again
    assert len(read(tmp_path)['alerts']) == 1


@pytest.mark.parametrize('agent_state,later,state,alert', [
    ('running', 0, 'waiting', False), ('done', 50, 'failed', False), ('done', -50, 'failed', True), ('failed', 50, 'failed', True)])
def test_a_failed_job_is_its_running_agents_business(tmp_path, agent_state, later, state, alert):
    launch(tmp_path)
    J.ended('j', FAIL, str(tmp_path), ask=is_(UP))
    end = read(tmp_path)['updated']
    ag = {'name': 'a', 'state': agent_state, 'ended': end + later if agent_state != 'running' else None}
    s = M.load_sections(str(tmp_path / 'sections'), end + 60, agent_of=lambda sec: ag)[0][0]
    assert s['state'] == state and bool(s['alerts']) == alert
    assert s.get('handled_by') == ('a' if agent_state == 'running' else None)
