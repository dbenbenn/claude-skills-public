"""carve_measure's second timing of slow items on a reserved core (p2mlib/timingcore.py)."""
import json
import os

import pytest

from p2mlib import timingcore, verifierlimits
from test_carve_measure import _obj


@pytest.fixture
def core(tmp_path, monkeypatch):
    """A stand-in for timing-core: notes its arguments, answers `answer`, exits `rc`."""
    def make(cpu=70.0, rc=0, stderr=None, **cfg):
        exe = tmp_path / 'core.sh'
        line = json.dumps({'cpu_seconds': cpu, 'wall_seconds': 0.0, 'exit': 0}) if stderr is None else stderr
        exe.write_text("#!/bin/sh\necho \"$@\" >> '%s'\necho 'some Lean output' >&2\necho '%s' >&2\nexit %d\n" % (
            tmp_path / 'calls', line, rc))
        exe.chmod(0o755)
        (tmp_path / 'core.json').write_text(json.dumps(dict(command=str(exe), **cfg)))
        monkeypatch.setenv('P2M_TIMING_CORE', str(tmp_path / 'core.json'))
        monkeypatch.setenv('P2M_TIMING_CORE_LOG', str(tmp_path / 'core.jsonl'))
        return lambda: (tmp_path / 'calls').read_text().splitlines() if (tmp_path / 'calls').exists() else []
    return make


def _bundle(tmp_path, monkeypatch, secs):
    M, m = _obj(tmp_path, {'bundles': [{'name': 'B', 'imports': [], 'nodes': []}], 'pieces': {}, 'stubs': {}})
    (tmp_path / 'lib' / 'Def_B.lean').write_text('def b := 1\n')
    m.lean_ws = str(tmp_path)

    def lean(args, cwd, env=None, **kw):
        with open(args[args.index('-o') + 1], 'w') as f:
            f.write('measured')
        return 0, '', secs, 100
    monkeypatch.setattr(M, 'run_lean', lean)
    m.env = lambda: dict(os.environ)
    return m


def test_a_slow_item_counts_the_reserved_cores_seconds_scaled(tmp_path, monkeypatch, core):
    calls = core(cpu=70.0)
    m = _bundle(tmp_path, monkeypatch, 110.0)
    r = m.measure('bundle:B', m.env())
    assert (r['secs'], r['secs_first'], r['secs_core'], r['ok']) == (84.0, 110.0, 70.0, True)
    args = calls()[0].split()
    assert args[:5] == ['--json', '--wait', '900', '--', 'lean'] and args[-1].endswith('stage/Definitions/Def_B.lean')
    # the olean other files import is the first compile's; the second one's went elsewhere
    out = args[args.index('-o') + 1]
    assert not out.startswith(m.olean) and not os.path.exists(out)
    assert open(m.olean_path('Definitions.Def_B')).read() == 'measured'
    row = json.loads((tmp_path / 'core.jsonl').read_text())
    assert (row['item'], row['first'], row['core']) == ('bundle:B', 110.0, 70.0)
    assert verifierlimits.metrics(m.plan, {'bundle:B': r})['bundle:B']['secs_core'] == 70.0


def test_a_scaled_reading_never_raises_the_first(tmp_path, monkeypatch, core):
    core(cpu=90.0)
    m = _bundle(tmp_path, monkeypatch, 95.0)
    assert m.measure('bundle:B', m.env())['secs'] == 95.0


@pytest.mark.parametrize('case', ['fast', 'live', 'no config'])
def test_items_that_are_not_timed_again(tmp_path, monkeypatch, core, case):
    calls = core()
    m = _bundle(tmp_path, monkeypatch, 80.0 if case == 'fast' else 110.0)
    if case == 'live':
        (tmp_path / 'publish').mkdir()
        (tmp_path / 'publish' / 'run_state.json').write_text(json.dumps({'bundle:B': {'state': 'live'}}))
    if case == 'no config':
        monkeypatch.setenv('P2M_TIMING_CORE', str(tmp_path / 'none.json'))
    r = m.measure('bundle:B', m.env())
    assert calls() == [] and 'secs_core' not in r


@pytest.mark.parametrize('how', [dict(rc=75), dict(rc=1), dict(stderr='no json')])
def test_without_an_answer_the_first_reading_stands(tmp_path, monkeypatch, core, how, capsys):
    core(**how)
    m = _bundle(tmp_path, monkeypatch, 110.0)
    r = m.measure('bundle:B', m.env())
    assert r['secs'] == 110.0 and r['ok'] and 'secs_core' not in r
    assert 'not timed on the reserved core' in capsys.readouterr().out
    assert 'error' in json.loads((tmp_path / 'core.jsonl').read_text())


def test_a_missing_command_or_a_broken_config_changes_nothing(tmp_path, monkeypatch, core):
    core()
    cfg = {'command': str(tmp_path / 'gone'), 'scale': 1.2, 'over': 80, 'wait': 1}
    assert timingcore.seconds(cfg, ['lean'], str(tmp_path), dict(os.environ)) is None
    (tmp_path / 'core.json').write_text('{')
    assert timingcore.config() is None
