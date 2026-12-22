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
    assert J.launcher('0::/user.slice/app.slice/headless-t13-research.service\n') == {'agent': 't13-research'}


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
