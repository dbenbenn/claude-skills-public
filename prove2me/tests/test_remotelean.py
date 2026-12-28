"""p2mlib/remotelean.py: a carve's compiles on a second machine. "The other machine" is a directory (the worker's ROOT),
reached by `sh -c` in place of ssh, with a fake `lean` first on PATH."""
import json
import os
import sys
import time

import pytest

from p2mlib import localcheck as L
from p2mlib import remotelean as R

LEAN = r'''#!%s
import os, sys, time
if os.environ.get('REMOTE_ROOT_MARK') is None and os.environ.get('ELAN_TOOLCHAIN') is None: print('ran here')
if sys.argv[1] == '--run':               # lean --run TOOL MODULE ROOT...
    p = [os.path.join(d, *sys.argv[3].split('.')) + '.olean' for d in os.environ['LEAN_PATH'].split(':')]
    print(open(sys.argv[2]).read().strip(), [open(x).read() for x in p if os.path.exists(x)], sys.argv[4:]); sys.exit(0)
src = open(sys.argv[-1]).read()
if 'SLOW' in src:
    while True: pass
for d in os.environ['LEAN_PATH'].split(':'):
    p = os.path.join(d, 'Definitions', 'Def_B.olean')
    if os.path.exists(p): print('B is', open(p).read())
if 'BIG' in src: b = bytearray(200 * 2 ** 20); time.sleep(1)
if 'FAIL' in src: print('x.lean:1:0: error: no'); sys.exit(1)
if '-o' in sys.argv: open(sys.argv[sys.argv.index('-o') + 1], 'w').write('compiled ' + src)
''' % sys.executable


def olean(d, mod, imports, body):
    p = os.path.join(str(d), *mod.split('.'))
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p + '.olean', 'w').write(body)
    json.dump({'decls': {}, 'directImports': [[m, False, False, False] for m in imports], 'module': mod},
              open(p + '.ilean', 'w'), separators=(',', ':'))


@pytest.fixture
def rig(tmp_path, monkeypatch):
    home = tmp_path / 'home'
    ws, carve, other, b = home / 'ws', home / 'carve', tmp_path / 'other', tmp_path / 'bin'
    for d in (ws, carve / 'olean', b, other / str(ws)[1:], other / str(home)[1:]):
        d.mkdir(parents=True, exist_ok=True)
    (b / 'lean').write_text(LEAN)
    (b / 'lean').chmod(0o755)
    monkeypatch.setenv('PATH', '%s:%s' % (b, os.environ['PATH']))
    monkeypatch.setenv('HOME', str(home))
    monkeypatch.setenv('P2M_REMOTE_LEAN', str(tmp_path / 'cfg.json'))
    monkeypatch.setenv('P2M_REMOTE_LEAN_STATE', str(tmp_path / 'state'))
    monkeypatch.setenv('P2M_REMOTE_LEAN_LOG', str(tmp_path / 'log.jsonl'))
    monkeypatch.delenv('ELAN_TOOLCHAIN', raising=False)
    (tmp_path / 'cfg.json').write_text(json.dumps(
        {'host': 'x', 'jobs': 2, 'scale': 2, 'accept_under': 10, 'ssh': ['sh', '-c'], 'root': str(other)}))
    for w in (ws, other / str(ws)[1:]):
        (w / 'lake-manifest.json').write_text('{"mathlib": 1}')
    (ws / 'lean-toolchain').write_text('leanprover/lean4:v4\n')
    pk = ws / '.lake' / 'packages' / 'mathlib' / '.lake' / 'build' / 'lib' / 'lean'
    olean(pk, 'Mathlib.X', [], 'mathlib')
    olean(carve / 'olean', 'Definitions.Def_A', ['Mathlib.X', 'Init'], 'A1')
    olean(carve / 'olean', 'Definitions.Def_B', ['Definitions.Def_A'], 'B1')
    env = dict(os.environ, LEAN_PATH='%s:%s' % (carve / 'olean', pk))

    def run(text, outs=True):
        f = carve / 'P.lean'
        f.write_text(text)
        o = carve / 'olean' / 'P.olean'
        if o.exists():
            o.unlink()
        rc, out, cpu, rss = L.run_lean(['lean', '-j1'] + (['-o', str(o)] if outs else []) + [str(f)], str(ws), env)
        rows = [json.loads(x) for x in open(tmp_path / 'log.jsonl')] if (tmp_path / 'log.jsonl').exists() else []
        return dict(rc=rc, out=out, cpu=cpu, here='ran here' in out, olean=o.read_text() if o.exists() else None,
                    log=rows[-1] if rows else None)
    run.tmp, run.other, run.carve, run.ws = tmp_path, other, carve, ws
    return run


def test_a_clean_compile_comes_from_the_other_machine_with_its_closure_sent_once(rig):
    r = rig('import Definitions.Def_B\nok')
    assert not r['here'] and r['rc'] == 0 and 'B is B1' in r['out']
    assert r['olean'] == 'compiled import Definitions.Def_B\nok'
    assert r['cpu'] == pytest.approx(2 * r['log']['cpu'], abs=0.2) and r['log']['used']
    there = rig.other / str(rig.carve)[1:] / 'olean'
    assert (there / 'Definitions/Def_A.olean').read_text() == 'A1'
    assert not list(rig.other.rglob('Mathlib'))                       # packages are the other machine's own
    first = r['log']['sent']
    r = rig('import Definitions.Def_B\nok 2')
    assert not r['here'] and r['log']['sent'] == len('import Definitions.Def_B\nok 2') < first


def test_the_other_machine_samples_the_memory_too_when_asked(rig):
    env = dict(os.environ, LEAN_PATH='%s:%s' % (rig.carve / 'olean', rig.ws / '.lake/packages/mathlib/.lake/build/lib/lean'))
    f = rig.carve / 'M.lean'
    f.write_text('import Definitions.Def_B\nok BIG')
    rc, out, _, rss = L.run_lean(['lean', '-j1', str(f)], str(rig.ws), env)
    peaks = {}
    rc2, out2, _, full = L.run_lean(['lean', '-j1', str(f)], str(rig.ws), env, peaks=peaks)
    assert rc == rc2 == 0 and 'ran here' not in out + out2
    assert peaks['private'] >= 200 and peaks['mapped'] > 0 and peaks['maxrss'] >= 200
    assert full == max(peaks['maxrss'], peaks['private'] + peaks['mapped'])


def test_a_tool_run_on_a_compiled_module_goes_there_too(rig):
    # q888 (2026-12-24): carve_measure's edge check (`lean --run EdgeUses.lean MODULE`, a few seconds) follows every
    # compile; it ran here only, so each item timed over there still waited an hour in this machine's Lean queue
    tool = rig.carve / 'Tool.lean'
    tool.write_text('the tool')
    env = dict(os.environ, LEAN_PATH='%s:%s' % (rig.carve / 'olean', rig.ws / '.lake/packages/mathlib/.lake/build/lib/lean'))
    r = R.try_run(['lean', '--run', str(tool), 'Definitions.Def_B', 'root1'], str(rig.ws), env)
    assert r and r[0] == 0 and r[1].strip() == "the tool ['B1'] ['root1']"
    assert (rig.other / str(rig.carve)[1:] / 'olean/Definitions/Def_A.olean').exists()      # with its closure
    assert R.try_run(['lean', '--run', str(tool), 'Definitions.Def_None'], str(rig.ws), env) is None


def test_a_changed_module_is_sent_again(rig):
    rig('import Definitions.Def_B\nok')
    olean(rig.carve / 'olean', 'Definitions.Def_B', ['Definitions.Def_A'], 'B2')      # same size, new mtime
    assert 'B is B2' in rig('import Definitions.Def_B\nok')['out']
    olean(rig.carve / 'olean', 'Definitions.Def_B', ['Definitions.Def_A'], 'B2')      # copied anew, unchanged: not sent
    r = rig('import Definitions.Def_B\nok')
    assert 'B is B2' in r['out'] and r['log']['sent'] == 0 and r['log']['used']


def test_failures_and_slow_items_are_decided_here(rig):
    r = rig('import Definitions.Def_B\nFAIL')
    assert r['here'] and r['rc'] == 1 and not r['log']['used'] and r['log']['why'].startswith('rc 1')
    cfg = json.loads((rig.tmp / 'cfg.json').read_text())
    (rig.tmp / 'cfg.json').write_text(json.dumps(dict(cfg, scale=1000)))     # every compile is slow in our seconds
    r = rig('import Definitions.Def_B\nok')
    assert r['here'] and r['olean'] and r['log']['why'].startswith('slow')


def test_a_runaway_is_cut_short_there(rig):
    cfg = json.loads((rig.tmp / 'cfg.json').read_text())
    req_env = dict(os.environ, LEAN_PATH=str(rig.ws / '.lake/packages/mathlib/.lake/build/lib/lean'))
    f = rig.carve / 'S.lean'
    f.write_text('SLOW')
    q = R.request(['lean', str(f)], str(rig.ws), req_env, dict(R.config()))
    t = time.time()
    r, _, _ = R.call(dict(q, cpu_limit=1), R.config())
    assert r['rc'] < 0 and time.time() - t < 20 and cfg


def test_another_mathlib_or_no_ilean_or_no_connection_compiles_here(rig):
    (rig.other / str(rig.ws)[1:] / 'lake-manifest.json').write_text('{"mathlib": 2}')
    r = rig('import Definitions.Def_B\nok')
    assert r['here'] and r['olean'] and 'lake-manifest' in r['log']['why']
    os.unlink(rig.carve / 'olean/Definitions/Def_A.ilean')
    assert 'no .ilean' in rig('import Definitions.Def_B\nok')['log']['why']
    olean(rig.carve / 'olean', 'Definitions.Def_A', [], 'A1')
    cfg = json.loads((rig.tmp / 'cfg.json').read_text())
    (rig.tmp / 'cfg.json').write_text(json.dumps(dict(cfg, ssh=['false'])))
    r = rig('import Definitions.Def_B\nok')
    assert r['here'] and r['olean'] and r['log']['why'].startswith('connection')
    n = len(open(rig.tmp / 'log.jsonl').readlines())
    assert rig('import Definitions.Def_B\nok')['here']                 # left alone for a while: not even tried
    assert len(open(rig.tmp / 'log.jsonl').readlines()) == n


def test_a_busy_machine_is_left_alone(rig, monkeypatch):
    q = rig.other / ('tmp/lean-cap-%d/queue' % os.getuid())
    q.mkdir(parents=True)
    (q / '4-1-1').write_text('')
    r = rig('import Definitions.Def_B\nok')
    assert r['here'] and r['olean'] and r['log']['why'] == 'busy'
    (q / '4-1-1').unlink()
    assert rig('import Definitions.Def_B\nok')['here']                 # not asked again at once
    monkeypatch.setattr(R, 'BUSY_SECS', 0)
    assert not rig('import Definitions.Def_B\nok')['here']


def test_a_machine_whose_disk_stalls_is_left_alone(rig, monkeypatch):
    # q900 (2026-12-26): beelink, its memory full of other work, took 329 s of wall time over 12 s of Lean, and the
    # whole wave of the carve waited for it
    f = rig.other / 'proc/pressure/io'
    f.parent.mkdir(parents=True)
    f.write_text('some avg10=24.65 avg60=31.89 avg300=27.62 total=1\nfull avg10=20.00 avg60=25.00 avg300=20.00 total=1\n')
    r = rig('import Definitions.Def_B\nok')
    assert r['here'] and r['olean'] and r['log']['why'] == 'busy'
    monkeypatch.setattr(R, 'BUSY_SECS', 0)
    f.write_text('some avg10=30.00 avg60=9.50 avg300=27.62 total=1\n')
    assert not rig('import Definitions.Def_B\nok')['here']


def test_full_slots_or_no_config_compile_here(rig):
    with R._slot(2) as a, R._slot(2) as b:
        assert {a, b} == {0, 1}
        assert rig('import Definitions.Def_B\nok')['here']
    assert R.jobs() == 2
    os.unlink(rig.tmp / 'cfg.json')
    assert rig('import Definitions.Def_B\nok')['here'] and R.jobs() == 0


def test_a_killed_caller_stops_the_compile_there(rig, tmp_path):
    import subprocess
    f = rig.carve / 'S.lean'
    f.write_text('SLOW')
    env = dict(os.environ, LEAN_PATH=str(rig.ws / '.lake/packages/mathlib/.lake/build/lib/lean'))
    q = R.request(['lean', str(f)], str(rig.ws), env, R.config())
    c = R.config()
    p = subprocess.Popen(c['ssh'] + ['exec python3 -I -c %s %s' % (R.shlex.quote(R.WORKER), c['root'])],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    p.stdin.write(json.dumps(dict(q, cpu_limit=60)).encode() + b'\n')
    p.stdin.flush()
    send = json.loads(p.stdout.readline())['missing']
    p.stdin.write(json.dumps({'same': [], 'send': send}).encode() + b'\n')
    for i in send:
        p.stdin.write(open(q['files'][i][0], 'rb').read())
    p.stdin.flush()
    time.sleep(1)
    p.stdin.close()                                                    # what a dropped connection looks like
    assert json.loads(p.stdout.readline())['rc'] == -9
    p.wait(10)
