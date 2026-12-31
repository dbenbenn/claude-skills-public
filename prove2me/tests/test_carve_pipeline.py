"""scripts/carve_pipeline.py: the one driver for the module-route carve, run from a skill snapshot.
All sub-tools are stubs in a synthetic skills repo (the real carve tools need Lean); nothing here
touches prove2.me."""
import json
import os
import shutil
import stat
import subprocess
import sys
import textwrap

import pytest

from conftest import SCRIPTS

ROOT = os.path.dirname(SCRIPTS)
STUB = textwrap.dedent('''
    import json, os, sys
    NAME = %r
    VERSION = %r
    with open(os.environ['STUB_LOG'], 'a') as f:
        f.write(json.dumps({'tool': NAME, 'version': VERSION, 'file': os.path.abspath(__file__),
                            'argv': sys.argv[1:], 'cwd': os.getcwd(),
                            'skill': os.environ.get('P2M_SKILL_ROOT')}) + '\\n')
    if os.environ.get('STUB_FAIL') == NAME + ' ' + (sys.argv[1] if len(sys.argv) > 1 else ''):
        print('boom from ' + NAME)
        sys.exit(1)
    if NAME == 'carve_prep' and sys.argv[1] == 'config':
        json.dump({'targets': [], 'external': ['E']}, open(os.path.join(sys.argv[2], 'config.json'), 'w'))
    if NAME == 'fetch_theorems':
        ws = os.environ['P2M_WORKSPACE']
        for n in sys.argv[2:]:
            if n.startswith('--'):
                continue
            if '.' in n:
                p = os.path.join(ws, 'Theorems', 'Thm_' + n.replace('.', '_') + '.lean')
                open(p, 'w').write('import Mathlib\\nimport Definitions.Def_A\\n\\ntheorem ' + n + ' : True := by sorry\\n')
                os.makedirs(os.path.join(ws, 'Definitions'), exist_ok=True)
                open(os.path.join(ws, 'Definitions', 'Def_A.lean'), 'w').write('def A := 1\\n')
            else:
                os.makedirs(os.path.join(ws, 'Definitions'), exist_ok=True)
                open(os.path.join(ws, 'Definitions', 'Def_' + n + '.lean'), 'w').write('def X := 1\\n')
    if NAME == 'carve_prep' and sys.argv[1] == 'prose-template':
        print('needs written prose: goal (goal)')
    if NAME == 'carve_prep' and sys.argv[1] == 'publish-prep':
        import shutil
        d = sys.argv[2]
        os.makedirs(os.path.join(d, 'publish', 'out', 'lib'), exist_ok=True)
        if os.path.exists(os.path.join(d, 'carve_work', 'plan.json')):
            shutil.copy(os.path.join(d, 'carve_work', 'plan.json'), os.path.join(d, 'publish', 'plan.json'))
        if os.path.isdir(os.path.join(d, 'out', 'lib')):
            for f in os.listdir(os.path.join(d, 'out', 'lib')):
                shutil.copy(os.path.join(d, 'out', 'lib', f), os.path.join(d, 'publish', 'out', 'lib', f))
        open(os.path.join(d, 'publish', 'run_early.json'), 'w').write('{}')
        open(os.path.join(d, 'publish', 'run_stream.json'), 'w').write('{}')
    if NAME == 'carve' and sys.argv[1] == 'split-piece':
        # carve.py split-piece: each node's lemma_<node> becomes a statement of its own
        _pp = os.path.join(os.getcwd(), 'carve_work', 'plan.json')
        _plan = json.load(open(_pp))
        _done, _un = {}, {}
        for _spec in sys.argv[3].split(','):
            _n = _spec.split('=')[0]
            if _n in json.loads(os.environ.get('STUB_UNSPLITTABLE', '[]')):
                if '--skip-unsplittable' not in sys.argv:
                    sys.exit('split-piece: ' + _n + ': nothing in its piece can be a statement')
                _un[_n] = 'nothing in its piece can be a statement'
                continue
            _m = 'lemma_' + _n
            _plan['pieces'][_n] = dict(_plan['pieces'][_n], keep=[_n], imports=[_m])
            _plan['pieces'][_m] = {'cost': 1, 'keep': [_m], 'bundles': ['B0'], 'imports': []}
            _plan['stubs'][_m] = {'bundles': ['B0']}
            _done[_n] = [_m]
            # its gen rewrites the split piece's file
            os.makedirs(os.path.join(os.getcwd(), 'out', 'solutions'), exist_ok=True)
            open(os.path.join(os.getcwd(), 'out', 'solutions', 'Sol_' + _n + '.lean'), 'w').write('split ' + _n)
        json.dump(_plan, open(_pp, 'w'))
        print('UNSPLITTABLE_PIECES ' + json.dumps(_un))
        print('SPLIT_PIECES ' + json.dumps(_done))
    if NAME == 'carve' and sys.argv[1] == 'rekeep':
        # carve.py rekeep: the pieces STUB_REKEPT names (and the run asks about) are re-derived once each
        _pp = os.path.join(os.getcwd(), 'carve_work', 'plan.json')
        _plan = json.load(open(_pp))
        _ask = json.load(open(sys.argv[3][1:])) if sys.argv[3].startswith('@') else sys.argv[3].split(',')
        _ch = [n for n in json.loads(os.environ.get('STUB_REKEPT', '[]'))
               if n in _ask and n in _plan['pieces'] and not _plan['pieces'][n].get('rekept')]
        for _n in _ch:
            _plan['pieces'][_n] = dict(_plan['pieces'][_n], rekept=True)
        if _ch:
            json.dump(_plan, open(_pp, 'w'))
        print('REKEPT_PIECES ' + json.dumps(_ch))
    # a test scripts a tool's behaviour: STUB_HOOK_<tool>_<first argument, . and - as _>
    exec(os.environ.get('STUB_HOOK_' + NAME + '_' + (sys.argv[1] if len(sys.argv) > 1 else '').replace('.', '_').replace('-', '_'), ''))
''')
TOOLS = ['fetch_theorems', 'oai_fetch', 'oai_port_modules', 'oai_build_modules', 'carve_prep', 'carve', 'carve_measure', 'split_run']


def git(repo, *a):
    return subprocess.run(['git', '-C', str(repo), '-c', 'user.name=t', '-c', 'user.email=t@t', *a],
                          check=True, capture_output=True, text=True).stdout.strip()


def write_tools(repo, version):
    d = repo / 'prove2me' / 'scripts'
    d.mkdir(parents=True, exist_ok=True)
    for t in TOOLS:
        (d / (t + '.py')).write_text(STUB % (t, version))


@pytest.fixture
def env(tmp_path, monkeypatch):
    repo = tmp_path / 'skills'
    write_tools(repo, 'v1')
    shutil.copytree(os.path.join(ROOT, 'p2mlib'), repo / 'prove2me' / 'p2mlib',
                    ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copy(os.path.join(SCRIPTS, 'carve_pipeline.py'), repo / 'prove2me' / 'scripts' / 'carve_pipeline.py')
    (repo / '.gitignore').write_text('__pycache__/\n')
    git(repo, 'init', '-q', '-b', 'main')
    git(repo, 'add', '-A')
    git(repo, 'commit', '-qm', 'v1')
    ws = tmp_path / 'ws'
    (ws / 'Solutions' / 'F').mkdir(parents=True)
    (ws / 'Solutions' / 'F' / 'Pre_Main.lean').write_text('')
    (ws / 'Theorems').mkdir()
    (ws / 'Theorems' / 'Thm_OAI_X_main.lean').write_text('import Mathlib\nimport Definitions.Def_A\n\ntheorem OAI.X.main : True := by sorry\n')
    (ws / 'Definitions').mkdir()
    (ws / 'Definitions' / 'Def_A.lean').write_text('def A := 1\n')
    d = tmp_path / 'carve'
    (d / 'src' / 'lean' / 'OAI' / 'Pre').mkdir(parents=True)
    (d / 'oai_meta.json').write_text('{"title": "T", "date": "d", "family": "1", "commit": "%s", "prefixes": ["OAI.Pre"]}' % ('a' * 40))
    bin = tmp_path / 'bin'
    bin.mkdir()
    lake = bin / 'lake'
    lake.write_text('#!/bin/sh\necho "lake $@ (cwd $PWD)" >> "$STUB_LOG"\n')
    lake.chmod(lake.stat().st_mode | stat.S_IXUSR)
    # never the real systemd: a --detach in a test must not start a user unit
    for name, body in (('systemd-run', 'echo "systemd-run $@" >> "$STUB_LOG"\n'), ('systemctl', 'exit 3\n')):
        f = bin / name
        f.write_text('#!/bin/sh\n' + body)
        f.chmod(f.stat().st_mode | stat.S_IXUSR)
    log = tmp_path / 'stub.log'
    for k, v in {'P2M_SKILL_REPO': str(repo), 'P2M_SNAPSHOT_CACHE': str(tmp_path / 'cache'), 'P2M_WORKSPACE': str(ws),
                 'STUB_LOG': str(log), 'P2M_LOCK_DIR': str(tmp_path / 'locks'), 'P2M_LEAN_CAP': '',
                 'PATH': str(bin) + os.pathsep + os.environ['PATH']}.items():
        monkeypatch.setenv(k, v)
    monkeypatch.delenv('STUB_FAIL', raising=False)
    return type('E', (), dict(repo=repo, ws=ws, dir=d, log=log, tmp=tmp_path))


ARGS = ['--folder', 'F', '--root-module', 'OAI.Pre.Main', '--target', 'OAI.X.main', '--bundle-prefix', 'B', '--no-overlap']
ARGS_NEW = ARGS[:-1]                    # a carve created now: overlap mode by default


def run(env, *extra, dir=True):
    live = env.repo / 'prove2me' / 'scripts' / 'carve_pipeline.py'
    return subprocess.run([sys.executable, str(live), str(env.dir), *extra], capture_output=True, text=True)


def calls(env):
    return [json.loads(l) for l in env.log.read_text().splitlines() if l.startswith('{')] if env.log.exists() else []


def tools_called(env):
    return [(c['tool'], c['argv'][0] if c['argv'] else '') for c in calls(env) if 'tool' in c]


def test_full_run_calls_every_step_in_order_from_one_snapshot(env):
    r = run(env, *ARGS)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert ('carve', 'graph') in seq and seq.index(('carve', 'graph')) < seq.index(('carve', 'plan')) < seq.index(('carve', 'gen'))
    assert seq.index(('carve_prep', 'config')) < seq.index(('carve', 'graph'))
    assert seq.index(('carve_prep', 'publish-prep')) < seq.index(('carve_prep', 'prose-template')) < seq.index(('carve_prep', 'check-text'))
    assert seq[-1][0] == 'split_run'
    sha = git(env.repo, 'rev-parse', 'HEAD')
    snap = str(env.tmp / 'cache' / sha)
    for c in calls(env):
        if 'tool' in c:
            assert c['file'].startswith(snap + os.sep), c
            assert c['skill'] == snap
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['snapshot']['sha'] == sha and all(v['status'] in ('done', 'skipped') for v in st['steps'].values())
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['targets'] == ['OAI.X.main'] and 'OAI.X.main' in cfg['external']
    assert any('lake build' in l for l in env.log.read_text().splitlines() if l.startswith('lake'))
    assert (env.dir / 'logs' / 'graph.log').exists()


def test_dry_run_step_never_passes_go_and_publish_does(env):
    run(env, *ARGS)
    assert not any('--go' in c['argv'] for c in calls(env) if c.get('tool') == 'split_run')
    env.log.unlink()
    r = run(env, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert [c['argv'] for c in calls(env) if c.get('tool') == 'split_run'] == [['publish/run.json', '--go']]


def test_failure_stops_with_message_and_resume_skips_done_steps(env, monkeypatch):
    monkeypatch.setenv('STUB_FAIL', 'carve plan')
    r = run(env, *ARGS)
    assert r.returncode == 1
    assert "step 'plan' failed" in r.stderr and 'boom from carve' in r.stderr and 'logs/plan.log' in r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['steps']['plan']['status'] == 'failed' and st['steps']['graph']['status'] == 'done'
    assert 'gen' not in st['steps']
    before = tools_called(env)
    monkeypatch.delenv('STUB_FAIL')
    r = run(env)                                           # resume: no parameters needed
    assert r.returncode == 0, r.stdout + r.stderr
    after = tools_called(env)[len(before):]
    assert ('carve', 'graph') not in after and ('oai_build_modules', 'F') not in after
    assert after[0] == ('carve', 'plan') and after[-1][0] == 'split_run'


def test_resume_stays_on_its_snapshot_until_upgrade(env, monkeypatch):
    monkeypatch.setenv('STUB_FAIL', 'carve plan')
    run(env, *ARGS)
    sha1 = git(env.repo, 'rev-parse', 'HEAD')
    write_tools(env.repo, 'v2')                           # a skill fix is pushed mid-carve
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', 'v2')
    monkeypatch.delenv('STUB_FAIL')
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stderr
    assert {c['version'] for c in calls(env)} == {'v1'}
    assert json.load(open(env.dir / 'pipeline_state.json'))['snapshot']['sha'] == sha1
    env.log.write_text('')
    r = run(env, '--upgrade', '--redo', 'dryrun')
    assert r.returncode == 0, r.stderr
    assert {c['version'] for c in calls(env)} == {'v2'}
    assert json.load(open(env.dir / 'pipeline_state.json'))['snapshot']['sha'] == git(env.repo, 'rev-parse', 'HEAD')


def test_live_edit_during_a_run_does_not_reach_the_run(env, monkeypatch):
    # the stub carve.py graph edits the live repo's tools (uncommitted, as a careless agent would)
    live = env.repo / 'prove2me' / 'scripts' / 'carve.py'
    text = live.read_text()
    live.write_text(text.replace("if os.environ.get('STUB_FAIL')", "open(%r, 'w').write('x')\nif os.environ.get('STUB_FAIL')" % str(env.tmp / 'touched')))
    git(env.repo, 'commit', '-qam', 'carve touches')
    r = run(env, *ARGS)
    assert r.returncode == 0, r.stderr
    (env.repo / 'prove2me' / 'scripts' / 'carve.py').write_text('raise SystemExit("live edit reached the run")\n')
    # resume (all done) must not care, and --redo plan must still use the snapshot
    r = run(env, '--redo', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr


def test_a_dirty_skill_tree_runs_from_head_with_a_warning(env):
    (env.repo / 'prove2me' / 'scripts' / 'carve.py').write_text('# edited\n')
    r = run(env, *ARGS, '--stop-after', 'config')
    assert r.returncode == 0, r.stderr
    assert 'not in this snapshot' in r.stderr
    assert {c['version'] for c in calls(env)} == {'v1'}            # the committed tools ran


def test_stop_after_and_from_and_redo(env):
    r = run(env, *ARGS, '--stop-after', 'graph')
    assert r.returncode == 0 and tools_called(env)[-1] == ('carve', 'graph')
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'plan' not in st['steps']
    env.log.write_text('')
    run(env, '--from', 'gen', '--stop-after', 'gen')       # earlier steps still done: gen first needs extdefs and plan
    assert [t for t in tools_called(env)] == [('carve_prep', 'ext-defs'), ('carve', 'plan'), ('carve', 'gen')]
    env.log.write_text('')
    run(env, '--redo', 'gen', '--stop-after', 'gen')
    assert tools_called(env) == [('carve', 'gen')]


def test_parameters_are_remembered_and_a_change_is_refused(env):
    run(env, *ARGS, '--stop-after', 'config')
    p = json.load(open(env.dir / 'pipeline.json'))
    assert p['folder'] == 'F' and p['targets'] == ['OAI.X.main']
    r = run(env, '--folder', 'G')
    assert r.returncode != 0 and 'differ' in r.stderr


def test_options_reach_the_tools(env):
    (env.tmp / 'patches.json').write_text('[]')
    r = run(env, *ARGS, '--patches', str(env.tmp / 'patches.json'), '--compat-imports', 'narrow', '--budget', '40',
            '--forced', 'OAI.X.lemma', '--def', 'Definitions.Def_Z', '--def', 'Definitions.Def_A',
            '--measure-flag=--drop-false-edges')
    assert r.returncode == 0, r.stderr
    by = {}
    for c in calls(env):
        if 'tool' in c:
            by.setdefault((c['tool'], c['argv'][0] if c['argv'] else ''), c['argv'])
    port = [c for c in calls(env) if c.get('tool') == 'oai_port_modules'][0]['argv']
    assert '--compat-imports' in port and port[port.index('--compat-imports') + 1] == 'narrow'
    assert '--patches' in port and 'OAI.Pre' in port
    cfg = by[('carve_prep', 'config')]
    assert cfg[cfg.index('--budget') + 1] == '40' and '--forced' in cfg and 'OAI.X.lemma' in cfg
    defs = [cfg[i + 1] for i, a in enumerate(cfg) if a == '--def']
    assert defs == ['Definitions.Def_Z', 'Definitions.Def_A']   # explicit --def replaces the derived list
    assert '--drop-false-edges' in by[('carve_measure', 'config.json')]
    assert json.load(open(env.dir / 'config.json'))['collapse_mathlib'] is False
    assert ('carve_prep', 'filter-patches') in by
    fp = by[('carve_prep', 'filter-patches')]
    assert fp[fp.index('--folder') + 1] == json.load(open(env.dir / 'pipeline.json'))['folder']


def test_defs_derived_from_the_targets_statement_imports(env):
    run(env, *ARGS, '--stop-after', 'config')
    cfg = [c for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'config'][0]['argv']
    assert [cfg[i + 1] for i, a in enumerate(cfg) if a == '--def'] == ['Definitions.Def_A']
    assert cfg[2:5] == ['F', 'Pre_Main', 'OAI.X.main']


def test_second_driver_on_the_same_carve_exits_3(env):
    sys.path.insert(0, ROOT)
    from p2mlib import runlock
    key = runlock.dir_key('pipeline', str(env.dir))
    holder = subprocess.Popen([sys.executable, '-c', textwrap.dedent('''
        import sys, time
        sys.path.insert(0, %r)
        from p2mlib import runlock
        runlock.hold(%r, 'holder'); print('held', flush=True); time.sleep(60)''' % (ROOT, key))],
        stdout=subprocess.PIPE, text=True, env=dict(os.environ))
    try:
        assert holder.stdout.readline().strip() == 'held'
        assert run(env, *ARGS).returncode == 3
    finally:
        holder.kill()


def test_module_root_name():
    sys.path.insert(0, ROOT)
    from p2mlib.carvepipeline import module_root_name
    assert module_root_name('OAI.A.B.Main', ['OAI.A.B', 'OAI.A'], ['Main.lean', 'X.lean']) == 'Main'
    assert module_root_name('OAI.A.B.Sub.Main', ['OAI.A.B'], ['Sub_Main.lean']) == 'Sub_Main'
    assert module_root_name('OAI.A.B.Sub.Main', ['OAI.A.B'], ['Q_Sub_Main.lean', 'Main.lean']) == 'Q_Sub_Main'
    assert module_root_name('OAI.A.B', ['OAI.A.B'], ['B.lean']) == 'B'


# ---------------------------------------------------------------- calibration of the cost model

from p2mlib import carvepipeline as CP


def _plan(costs, pieces=None):
    return {'bundles': [{'name': n, 'cost': c} for n, c in costs.items()],
            'pieces': {n: {'cost': c} for n, c in (pieces or {}).items()}}


def _t(secs, ok=True):
    return {'secs': secs, 'ok': ok}


def test_calibration_leaves_a_model_that_fits_alone():
    r = CP.calibration(_plan({'B0': 55, 'B1': 55}, {'P': 50}),
                       {'bundle:B0': _t(15), 'bundle:B1': _t(80), 'piece:P': _t(60)}, 1.2, 55)
    assert r['over'] == [] and r['new_scale'] == 1.2 and r['measured'] == 3
    assert r['slowest'] == ('bundle:B1', 80)


def test_calibration_scales_by_the_worst_item_over_the_limit():
    # Kirchberg's first plan: bundles of planned cost 55 measured 85-128 s (limit 1.6 x 55 = 88 s)
    r = CP.calibration(_plan({'B0': 55, 'B1': 55, 'B2': 30}, {'P': 50}),
                       {'bundle:B0': _t(85), 'bundle:B1': _t(128), 'bundle:B2': _t(20), 'piece:P': _t(90)},
                       1.2, 55)
    # a piece under the cap is resubmittable; B0 (85 s) is over the unpublished bundles' own limit (q172)
    assert [x[0] for x in r['over']] == ['bundle:B0', 'bundle:B1']
    assert r['new_scale'] == round(1.2 * 128 / 55, 1) == 2.8
    # the old key form of times.json (the bare bundle name) counts
    assert CP.calibration(_plan({'B0': 55}), {'B0': _t(128)}, 1.2, 55)['over']


def test_calibration_ignores_published_failed_and_unmeasured_items_and_caps_the_scale():
    plan = _plan({'B0': 55, 'B1': 55, 'B2': 55, 'B3': 1})
    r = CP.calibration(plan, {'bundle:B0': _t(200), 'bundle:B1': _t(200, ok=False), 'bundle:B3': _t(500)},
                       2.0, 55, frozen=['B0'])
    assert [x[0] for x in r['over']] == ['bundle:B3']             # B0 is live, B1 failed, B2 unmeasured
    assert r['new_scale'] == CP.MAX_SCALE                          # 500 s against a planned 1 s
    assert CP.calibration(_plan({'B': 55}), {'bundle:B': _t(89)}, 2.0, 55)['new_scale'] == 3.2
    # always a real step up, never the same scale again
    assert CP.calibration(_plan({'B': 100}), {'bundle:B': _t(89)}, 2.0, 55)['new_scale'] == 2.2


CALIBRATING_MEASURE = textwrap.dedent('''
    import json, os, sys
    d = os.path.join(os.getcwd(), 'carve_work')
    n = len(open(os.environ['STUB_LOG']).read().split('"tool": "carve_measure"')) - 1
    after = os.environ.get('STUB_TIMES_AFTER')
    with open(os.environ['STUB_LOG'], 'a') as f:
        f.write(json.dumps({'tool': 'carve_measure', 'version': 'cal', 'file': os.path.abspath(__file__),
                            'argv': sys.argv[1:], 'cwd': os.getcwd(), 'skill': os.environ.get('P2M_SKILL_ROOT')}) + '\\n')
    if after and n >= 1:
        open(os.path.join(d, 'times.json'), 'w').write(after)
''')


def _calibration_setup(env, monkeypatch, after):
    work = env.dir / 'carve_work'
    work.mkdir(parents=True, exist_ok=True)
    (work / 'plan.json').write_text(json.dumps(_plan({'B0': 55, 'B1': 55})))
    (work / 'times.json').write_text(json.dumps({'bundle:B0': _t(20), 'bundle:B1': _t(128)}))
    (env.repo / 'prove2me' / 'scripts' / 'carve_measure.py').write_text(CALIBRATING_MEASURE)
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', 'calibrating measure stub')
    if after is not None:
        monkeypatch.setenv('STUB_TIMES_AFTER', json.dumps(after))


def test_a_measure_over_the_limit_raises_the_scale_and_replans_before_anything_is_published(env, monkeypatch):
    _calibration_setup(env, monkeypatch, {'bundle:B0': _t(30), 'bundle:B1': _t(50)})
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    first = [i for i, t in enumerate(seq) if t == ('carve', 'plan')]
    assert len(first) == 2 and [t[0] for t in seq].count('carve_measure') == 2
    assert seq[first[1]:first[1] + 6] == [('carve', 'plan'), ('carve', 'gen'), ('carve_prep', 'name-check'), ('carve', 'order'),
                                          ('carve_measure', 'config.json'), ('carve_prep', 'publish-prep')]
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['time_scale'] == round(1.2 * 128 / 55, 1)
    assert json.load(open(env.dir / 'pipeline_state.json'))['replans'] == 1
    assert 'time_scale 1.2 -> 2.8' in (env.dir / 'logs' / 'calibrate.log').read_text()
    # a resume does not plan again
    n = len(calls(env))
    assert run(env).returncode == 0 and len(calls(env)) == n


def test_a_carve_that_still_does_not_fit_after_two_replans_stops_with_the_offenders(env, monkeypatch):
    _calibration_setup(env, monkeypatch, None)
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 1
    assert 'bundle:B1' in r.stderr and 'carve.py split' in r.stderr
    assert json.load(open(env.dir / 'pipeline_state.json'))['replans'] == CP.MAX_REPLANS
    assert [t[0] for t in tools_called(env)].count('carve_measure') == CP.MAX_REPLANS + 1


def test_a_measure_that_fits_calibrates_nothing(env, monkeypatch):
    _calibration_setup(env, monkeypatch, None)
    (env.dir / 'carve_work' / 'times.json').write_text(json.dumps({'bundle:B0': _t(20), 'bundle:B1': _t(70)}))
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 0, r.stdout + r.stderr
    assert [t[0] for t in tools_called(env)].count('carve_measure') == 1
    assert 'kept' in (env.dir / 'logs' / 'calibrate.log').read_text()


# ---------------------------------------------------------------- inputs: statements and Def_ bundles

def test_missing_statement_and_bundles_are_fetched_before_wsbuild(env):
    (env.ws / 'Theorems' / 'Thm_OAI_X_main.lean').unlink()
    r = run(env, *ARGS)
    assert r.returncode == 0, r.stdout + r.stderr
    fetch = [c for c in calls(env) if c.get('tool') == 'fetch_theorems']
    assert len(fetch) == 1 and fetch[0]['argv'] == ['--names', 'OAI.X.main', '--no-build']
    lines = [l for l in env.log.read_text().splitlines()]
    i_fetch = next(i for i, l in enumerate(lines) if '"fetch_theorems"' in l)
    i_build = next(i for i, l in enumerate(lines) if l.startswith('lake build'))
    assert i_fetch < i_build


def test_missing_def_bundle_alone_is_fetched_too(env):
    (env.ws / 'Definitions' / 'Def_A.lean').unlink()
    assert run(env, *ARGS).returncode == 0
    assert [c['argv'] for c in calls(env) if c.get('tool') == 'fetch_theorems'] == [['--names', 'OAI.X.main', '--no-build']]


def test_present_inputs_are_not_fetched(env):
    assert run(env, *ARGS).returncode == 0
    assert not [c for c in calls(env) if c.get('tool') == 'fetch_theorems']


def test_explicit_def_missing_from_workspace_is_fetched_by_name(env):
    assert run(env, *ARGS, '--def', 'Definitions.Def_Z', '--def', 'Definitions.Def_A').returncode == 0
    f = [c['argv'] for c in calls(env) if c.get('tool') == 'fetch_theorems']
    assert f == [['--names', 'Z', '--no-build']]


# ---------------------------------------------------------------- `defs`: the targets' own bundles, transitively

def _config_defs(env):
    cfg = [c for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'config'][-1]['argv']
    return [cfg[i + 1] for i, a in enumerate(cfg) if a == '--def']


def test_defs_without_the_targets_own_bundle_stop_at_inputs(env):
    # q238 (2026-11): `defs` copied from a sibling carve's pipeline.json named Def_KMedianRefinedRecovery while the
    # goal's statement imports Def_KMedianRecovery; it surfaced at measure, after the publisher had posted bundles
    (env.ws / 'Definitions' / 'Def_Z.lean').write_text('def Z := 1\n')
    r = run(env, *ARGS, '--def', 'Definitions.Def_Z')
    assert r.returncode == 1
    out = r.stdout + r.stderr
    assert "step 'inputs'" in out and 'Definitions.Def_A' in out and 'Thm_OAI_X_main.lean' in out, out
    assert not any(c.get('tool') == 'oai_port_modules' for c in calls(env))


def test_a_def_bundle_importing_another_brings_it_along(env):
    # q227 (2026-11): the statement imported Def_CKSBondiPenrose_002, which imports Def_CKSBondiPenrose; with only
    # _002 as --def its declarations were not external, and a carve bundle clashed with it ("environment already
    # contains OAI.CKSRound.MetricJet.noConfusion")
    (env.ws / 'Definitions' / 'Def_B.lean').write_text('import Definitions.Def_A\ndef B := 1\n')
    (env.ws / 'Theorems' / 'Thm_OAI_X_main.lean').write_text(
        'import Mathlib\nimport Definitions.Def_B\n\ntheorem OAI.X.main : True := by sorry\n')
    r = run(env, *ARGS, '--stop-after', 'extdefs')
    assert r.returncode == 0, r.stdout + r.stderr
    assert _config_defs(env) == ['Definitions.Def_B', 'Definitions.Def_A']
    ext = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'ext-defs'][0]
    assert [ext[i + 1] for i, a in enumerate(ext) if a == '--def'] == ['Definitions.Def_B', 'Definitions.Def_A']
    assert any('Definitions.Def_A' in l for l in env.log.read_text().splitlines() if l.startswith('lake build'))


def test_an_explicit_def_satisfies_the_target_through_its_imports_and_a_missing_import_is_fetched(env):
    (env.ws / 'Definitions' / 'Def_B.lean').write_text('import Definitions.Def_A\nimport Definitions.Def_C\ndef B := 1\n')
    r = run(env, *ARGS, '--def', 'Definitions.Def_B', '--stop-after', 'config')
    assert r.returncode == 0, r.stdout + r.stderr
    assert [c['argv'] for c in calls(env) if c.get('tool') == 'fetch_theorems'] == [['--names', 'C', '--no-build']]
    assert _config_defs(env) == ['Definitions.Def_B', 'Definitions.Def_A', 'Definitions.Def_C']


def test_editing_defs_in_pipeline_json_runs_config_again_without_re_porting(env):
    # q227: `defs` changed in pipeline.json alone gave "pipeline ok"; it took `--redo config`
    assert run(env, *ARGS).returncode == 0
    (env.ws / 'Definitions' / 'Def_Z.lean').write_text('def Z := 1\n')
    p = json.load(open(env.dir / 'pipeline.json'))
    p['defs'] = ['Definitions.Def_A', 'Definitions.Def_Z']
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert ('carve_prep', 'config') in seq and ('carve_prep', 'ext-defs') in seq and ('carve', 'plan') in seq, seq
    assert not any(t[0] in ('oai_port_modules', 'oai_build_modules') for t in seq) and ('carve', 'graph') not in seq
    assert _config_defs(env) == ['Definitions.Def_A', 'Definitions.Def_Z'] and 'stale' in r.stdout
    env.log.write_text('')
    assert run(env).returncode == 0 and tools_called(env) == []          # recorded: no second re-run



def test_a_changed_external_defs_makes_plan_stale(env):
    # q361 (2026-11-13): `--redo extdefs` added a derived instance to config.json's external_defs, and the
    # run went on to measure with the old plan and gen output, which still re-declared it
    assert run(env, *ARGS).returncode == 0
    cfg = json.load(open(env.dir / 'config.json'))
    cfg['external_defs'] = dict(cfg.get('external_defs') or {}, **{'X.instDecidableEqT': 'Definitions.Def_A'})
    json.dump(cfg, open(env.dir / 'config.json', 'w'))
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert ('carve', 'plan') in seq and ('carve', 'gen') in seq, seq
    assert ('carve_prep', 'ext-defs') not in seq and 'stale: plan' in r.stdout, r.stdout
    env.log.write_text('')
    assert run(env).returncode == 0 and tools_called(env) == []          # recorded: no second re-run


def test_once_publishing_started_a_defs_edit_stops_for_a_person(env):
    assert run(env, *ARGS, '--publish').returncode == 0
    (env.ws / 'Definitions' / 'Def_Z.lean').write_text('def Z := 1\n')
    p = json.load(open(env.dir / 'pipeline.json'))
    p['defs'] = ['Definitions.Def_A', 'Definitions.Def_Z']
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 1 and 'publishing has started' in r.stdout + r.stderr and 'defs' in r.stdout + r.stderr
    assert ('carve_prep', 'config') not in tools_called(env)


# ---------------------------------------------------------------- frozen bundles that declare the goal's names

CLASH_DEF = 'namespace OAI.X\n\ndef Graph := 1\n\ndef deg := 2\n\nend OAI.X\n'


def _frozen(env, text, imports=''):
    lib = env.tmp / 'frozen_lib'
    lib.mkdir(exist_ok=True)
    (lib / 'Def_OLD000.lean').write_text('import Mathlib\n' + imports + text)
    (env.tmp / 'frozen_plan.json').write_text(json.dumps({'bundles': [{'name': 'OLD000'}]}))
    return {'frozen': {'plan': str(env.tmp / 'frozen_plan.json'), 'bundles': ['OLD000'], 'lib': str(lib)}}


def test_frozen_bundles_declaring_the_goals_definitions_stop_at_config(env):
    # q228/q236/q240/q245 (2026-11): extensions of an earlier carve whose bundles (or the Def_ bundle they import)
    # declare the same names as the goal's own Def_ bundle: no file can import both; each cost an hour or more
    (env.ws / 'Definitions' / 'Def_A.lean').write_text(CLASH_DEF)
    cs = _frozen(env, 'namespace OAI.X\ndef Graph := 1\n/- def deg := 2 -/\nend OAI.X\n')
    r = run(env, *ARGS, '--config-set', json.dumps(cs))
    assert r.returncode == 1
    out = r.stdout + r.stderr
    assert "step 'config'" in out and 'Def_A' in out and 'frozen bundle Def_OLD000' in out, out
    assert 'both declare 1 name' in out and 'OAI.X.Graph' in out and 'statement_suffix' in out
    assert ('carve', 'graph') not in tools_called(env)


def test_a_def_bundle_a_frozen_bundle_imports_is_compared_too(env):
    # q236/q240: the frozen bundles import the earlier goal's Def_ bundle, a second comparator file's copy
    (env.ws / 'Definitions' / 'Def_A.lean').write_text(CLASH_DEF)
    (env.ws / 'Definitions' / 'Def_Other.lean').write_text(CLASH_DEF)
    cs = _frozen(env, 'def unrelated := 3\n', imports='import Definitions.Def_Other\n')
    r = run(env, *ARGS, '--config-set', json.dumps(cs))
    out = r.stdout + r.stderr
    assert r.returncode == 1 and 'Def_Other (imported by frozen bundle Def_OLD000)' in out, out
    assert 'both declare 2 names' in out


def test_frozen_bundles_with_other_names_pass(env):
    (env.ws / 'Definitions' / 'Def_A.lean').write_text(CLASH_DEF)
    cs = _frozen(env, 'namespace OAI.Y\ndef Graph := 1\nend OAI.Y\n')
    r = run(env, *ARGS, '--config-set', json.dumps(cs), '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr


def test_frozen_bundles_set_after_config_are_checked_at_plan(env):
    (env.ws / 'Definitions' / 'Def_A.lean').write_text(CLASH_DEF)
    assert run(env, *ARGS).returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    p['config_set'] = dict(p.get('config_set') or {}, **_frozen(env, 'namespace OAI.X\ndef deg := 2\nend OAI.X\n'))
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env)
    out = r.stdout + r.stderr
    assert r.returncode == 1 and "step 'plan'" in out and 'OAI.X.deg' in out, out
    assert ('carve', 'plan') not in tools_called(env)


# ---------------------------------------------------------------- oai_meta.json is checked at config

def test_missing_meta_fails_at_config(env):
    (env.dir / 'oai_meta.json').unlink()
    r = run(env, *ARGS)
    assert r.returncode == 1 and "step 'config' failed" in r.stderr and 'oai_meta.json' in r.stderr
    assert ('carve_prep', 'config') not in tools_called(env)


def test_meta_without_prefixes_or_with_foreign_prefixes_fails_at_config(env):
    c = '"commit": "%s"' % ('a' * 40)
    for meta in ('{"title": "T", "date": "d", "family": "1", %s}' % c,
                 '{"title": "T", "date": "d", "family": "1", %s, "prefixes": ["OAI.Other"]}' % c):
        (env.dir / 'oai_meta.json').write_text(meta)
        env.log.write_text('')
        r = run(env, *ARGS, '--stop-after', 'config')
        assert r.returncode == 1 and "step 'config' failed" in r.stderr and 'prefixes' in r.stderr, meta
        assert ('carve_prep', 'config') not in tools_called(env)
        (env.dir / 'pipeline_state.json').unlink()


# ---------------------------------------------------------------- stale steps: changed output reaches its consumers

def _patches_setup(env, text='[]'):
    (env.tmp / 'patches.json').write_text(text)
    return ['--patches', str(env.tmp / 'patches.json')]


def test_redo_filter_patches_with_changed_output_reruns_port_and_what_follows(env):
    # six batches: edited the patches, ran `--redo filter_patches`, and the port stayed unpatched
    extra = _patches_setup(env)
    assert run(env, *ARGS, *extra).returncode == 0
    n = len(tools_called(env))
    # the stub filter-patches writes nothing; make the redo change port_patches.json
    pp = env.dir / 'port_patches.json'
    pp.write_text('[{"old": "a", "new": "b"}]')
    env.log.write_text('')
    r = run(env, '--redo', 'filter_patches')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert seq[0] == ('carve_prep', 'filter-patches') and ('oai_port_modules', next(c['argv'][0] for c in calls(env) if c['tool'] == 'oai_port_modules')) in seq
    assert ('carve_prep', 'config') in seq and ('carve', 'plan') in seq        # everything after was re-run
    assert 'stale' in r.stdout


def test_redo_with_unchanged_output_leaves_later_steps_alone(env):
    extra = _patches_setup(env)
    assert run(env, *ARGS, *extra).returncode == 0
    env.log.write_text('')
    assert run(env, '--redo', 'filter_patches').returncode == 0
    assert tools_called(env) == [('carve_prep', 'filter-patches')]


def test_editing_the_patches_file_alone_marks_filter_patches_stale(env):
    extra = _patches_setup(env)
    assert run(env, *ARGS, *extra).returncode == 0
    (env.tmp / 'patches.json').write_text('[{"old": "a", "new": "b"}]')
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    assert tools_called(env)[0] == ('carve_prep', 'filter-patches') and ('carve', 'plan') in tools_called(env)


def test_editing_the_post_carve_patches_file_reruns_gen(env):
    # oaiq-114: a fix to config `patches` (same path, new text) was not seen; gen kept the broken patch
    cp = env.tmp / 'gen_patches.json'
    cp.write_text('[]')
    assert run(env, *ARGS, '--config-set', json.dumps({'patches': str(cp)})).returncode == 0
    cp.write_text('[{"literal_old": "a", "literal_new": "b", "why": "w"}]')
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert ('carve', 'gen') in seq and ('carve', 'plan') not in seq and 'stale' in r.stdout


def test_a_plan_changed_by_hand_reruns_gen(env, monkeypatch):
    # q172: `carve.py split --only E011` by hand (a bundle stopped on own timeouts, after publishing began);
    # the resume went straight on to measure_pieces with the old out/lib: no E196, E011 unchanged
    monkeypatch.setenv('STUB_HOOK_carve_plan', "os.makedirs('carve_work', exist_ok=True); "
                       "open('carve_work/plan.json', 'w').write(json.dumps({'bundles': []}))")
    r = run(env, *ARGS)
    assert r.returncode == 0, r.stdout + r.stderr
    plan = env.dir / 'carve_work' / 'plan.json'
    plan.write_text(json.dumps({'bundles': [], 'split': 1}))
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert ('carve', 'gen') in seq and ('carve', 'plan') not in seq and 'stale: gen' in r.stdout, (seq, r.stdout)


def test_state_from_before_hashes_existed_is_not_called_stale(env):
    assert run(env, *ARGS).returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    for rec in st['steps'].values():
        rec.pop('in', None)
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    (env.dir / 'port_patches.json').write_text('[1]')
    env.log.write_text('')
    assert run(env).returncode == 0 and tools_called(env) == []


def test_a_build_from_before_hashes_is_stale_when_a_ported_file_is_newer(env):
    # oaiq-122: oaiq-011's state (snapshot 59dd682) had no input hashes on build/config; --upgrade re-ported and
    # rewrote Compat.lean (the compat shim grew), build was skipped, and graph paired the old .olean's
    # declaration ranges with the new text: bundle 000 carved `Finset.equivOfEq` for a compat lemma
    assert run(env, *ARGS).returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    for rec in st['steps'].values():
        rec.pop('in', None)
    for s in ('build', 'wsbuild', 'config'):
        st['steps'][s]['finished'] = '2026-10-26T13:02:44'
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    (env.ws / 'Solutions' / 'F' / 'Compat.lean').write_text('-- grown\n')
    env.log.write_text('')
    r = run(env, '--stop-after', 'build')
    assert r.returncode == 0, r.stdout + r.stderr
    assert any(c[0] == 'oai_build_modules' for c in tools_called(env)) and 'stale: build' in r.stdout, (tools_called(env), r.stdout)


def test_patches_added_to_a_state_from_before_hashes_existed_reruns_filter_patches(env):
    # oaiq-119: a carve from before input hashes, run without patches (filter_patches `skipped`, no `in`),
    # got a patches file in pipeline.json; the resume went straight to `measure` on the unpatched port
    assert run(env, *ARGS).returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['steps']['filter_patches']['status'] == 'skipped'
    for rec in st['steps'].values():
        rec.pop('in', None)
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    (env.tmp / 'patches.json').write_text('[{"old": "a", "new": "b"}]')
    pj = json.load(open(env.dir / 'pipeline.json'))
    pj['patches'] = str(env.tmp / 'patches.json')
    json.dump(pj, open(env.dir / 'pipeline.json', 'w'))
    (env.dir / 'port_patches.json').write_text('[{"old": "a", "new": "b"}]')
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert seq and seq[0] == ('carve_prep', 'filter-patches') and 'stale' in r.stdout, (seq, r.stdout)
    assert any(c[0] == 'oai_port_modules' for c in seq) and ('carve', 'plan') in seq


def test_from_still_forgets_the_step_and_everything_after(env):
    assert run(env, *ARGS).returncode == 0
    env.log.write_text('')
    assert run(env, '--from', 'graph', '--stop-after', 'plan').returncode == 0
    assert tools_called(env) == [('carve', 'graph'), ('carve_prep', 'ext-defs'), ('carve', 'plan')]


def test_calibration_excuses_accepted_items_under_the_hard_cap():
    # pieces under the cap are excused anyway (test_a_piece_under_the_cap_never_forces_a_replan);
    # accept_over excuses another item, e.g. a bundle one declaration re-planning cannot split
    plan = _plan({'B0': 55, 'B1': 10})
    times = {'bundle:B0': _t(101), 'bundle:B1': _t(5)}
    assert CP.calibration(plan, times, 8.0, 55)['over']
    assert CP.calibration(plan, times, 8.0, 55, accepted=['bundle:B0'])['over'] == []
    # the hard cap still applies to an accepted item
    assert CP.calibration(plan, {'bundle:B0': _t(250)}, 8.0, 55, accepted=['bundle:B0'])['over']


def test_calibration_holds_unpublished_bundles_to_their_own_time_limit():
    # q154/q172: data bundles measured 83.3, 87.7 and 88.6 s (limit 1.6 x 55 = 88 s) hit the server's own
    # "Compilation timed out after 300s"; an unpublished bundle over BUNDLE_OWN_LIMIT (80 s) is over
    plan = _plan({'B0': 55, 'B1': 55, 'B2': 55}, {'P': 50})
    times = {'bundle:B0': _t(83.3), 'bundle:B1': _t(79), 'bundle:B2': _t(87.7), 'piece:P': _t(85)}
    r = CP.calibration(plan, times, 1.5, 55, frozen=['B2'])
    assert [x[0] for x in r['over']] == ['bundle:B0'] and r['bundle_limit'] == 80 and r['limit'] == 88
    # a smaller budget's own limit is lower still
    assert CP.calibration(_plan({'B': 30}), {'bundle:B': _t(60)}, 1.5, 35)['bundle_limit'] == 35 * 1.6
    # accept_over excuses it, and says so
    r = CP.calibration(plan, times, 1.5, 55, accepted=['bundle:B0'])
    assert [x[0] for x in r['over']] == ['bundle:B2'] and r['excused'] == [('bundle:B0', 83.3)]


def _chain_plan():
    # E001 <- E004 <- six importers; D stands alone
    bundles = [{'name': 'E001', 'imports': []}, {'name': 'E004', 'imports': ['E001']}]
    bundles += [{'name': 'I%d' % i, 'imports': ['E004']} for i in range(6)]
    bundles += [{'name': 'D', 'imports': []}]
    return {'bundles': bundles, 'stubs': {'s': {'bundles': ['I0']}, 't': {'bundles': ['D']}}}


def test_measured_chains_sum_local_times_over_each_bundles_imports():
    # q154: the plan's heaviest chain was 369 s, the measured one 576 s; E004 (3 s of its own) timed out
    # six times as a cold worker built E001 and the rest within its 300 s
    plan = _chain_plan()
    times = {'bundle:E001': _t(88.6), 'bundle:E004': _t(3.1), 'bundle:D': _t(10)}
    times.update({'bundle:I%d' % i: _t(70) for i in range(5)})
    rows = CP.measured_chains(plan, times, skip=['E001'])
    assert rows[0] == (161.7, 'I0', 3, 0)
    assert (91.7, 'E004', 2, 0) in rows and not any(r[1] == 'E001' for r in rows)
    assert next(r for r in rows if r[1] == 'I5') == (91.7, 'I5', 3, 1)        # I5 unmeasured
    assert CP.importers(plan, 'E001') == (7, 1) and CP.importers(plan, 'D') == (0, 1)


def test_chain_lines_warn_of_heavy_chains_and_of_accepting_a_bundle_many_items_import():
    plan = _chain_plan()
    times = {'bundle:E001': _t(88.6), 'bundle:E004': _t(3.1), 'bundle:D': _t(10)}
    times.update({'bundle:I%d' % i: _t(70 + 200 * (i == 0)) for i in range(6)})
    res = CP.calibration(plan, times, 1.5, 55, accepted=['bundle:E001'])
    assert res['over'] == [('bundle:I0', 270, 0)]
    lines = CP.chain_lines(plan, times, res)
    text = '\n'.join(lines)
    assert 'heaviest 362 s (I0); 6 of 9 over 150 s, 1 over the server\'s 300 s cold build' in text
    assert 'cold build' in next(l for l in lines if 'I0 (3 bundles)' in l)
    assert 'WARNING: a cold verifier worker' in text
    assert 'accept_over excuses bundle:E001 (88.6 s, limit 80 s) and 7 bundle(s) and 1 statement(s)' in text
    # light chains, and an excused bundle few items import: no warning
    light = {k: _t(20) for k in times}
    r2 = CP.calibration(plan, dict(light, **{'bundle:D': _t(85)}), 1.5, 55, accepted=['bundle:D'])
    assert not any('WARNING' in l for l in CP.chain_lines(plan, dict(light, **{'bundle:D': _t(85)}), r2))


def test_calibrate_logs_measured_chains_and_goes_on(env, monkeypatch):
    # a warning, never a stop: q172's cold-worker retries cleared chains up to ~340 s local
    bundles = {'B%d' % i: (55, 70) for i in range(4)}
    plan = _overlap_carve(env, monkeypatch, bundles=bundles)
    for i, b in enumerate(plan['bundles']):
        b['imports'] = ['B%d' % (i - 1)] if i else []
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    r = run(env, *ARGS_NEW, '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr
    log = (env.dir / 'logs' / 'calibrate.log').read_text()
    assert 'heaviest 280 s (B3); 2 of 4 over 150 s' in log and 'fits the model' in log
    assert 'calibrate:  WARNING: a cold verifier worker' in r.stderr


# ---- the cold-closure ceiling (q257 lesson, 2026-11-11) -----------------------------------------------
# q250/q257 `tr`: every item that went live summed <= 1,108 s of local -j1 time over its import closure; the
# ones the verifier gave up on 1,294 s and 1,959 s. All imported ~300-380 MB (accept_heavy_imports); other
# carves had light-import items summing up to ~2,200 s accepted.

def _closure_plan():
    # B0 <- B1 <- B2, B2 also imports statement S1 (which imports B0); S0 imports B1; piece P imports B2 and S0
    return {'bundles': [{'name': 'B0', 'cost': 50, 'imports': []}, {'name': 'B1', 'cost': 60, 'imports': ['B0']},
                        {'name': 'B2', 'cost': 70, 'imports': ['B1'], 'statements': ['S1']}],
            'stubs': {'S0': {'bundles': ['B1']}, 'S1': {'bundles': ['B0']}, 'X': {'bundles': ['B0']}},
            'pieces': {'P': {'cost': 30, 'bundles': ['B2'], 'imports': ['S0']}},
            'external': ['X']}


def test_import_closures_follow_bundles_statements_and_pieces():
    from p2mlib import carve as CV
    c = CV.import_closures(_closure_plan())
    assert c['bundle:B0'] == {'bundle:B0'}
    assert c['bundle:B2'] == {'bundle:B0', 'bundle:B1', 'bundle:B2', 'statement:S1'}
    assert c['statement:S0'] == {'statement:S0', 'bundle:B0', 'bundle:B1'}
    assert c['piece:P'] == {'piece:P', 'bundle:B0', 'bundle:B1', 'bundle:B2', 'statement:S0', 'statement:S1'}


def test_closure_sums_add_measured_times_and_estimate_the_rest_from_the_plan():
    plan = _closure_plan()
    times = {'bundle:B0': _t(500), 'bundle:B1': _t(400), 'statement:S0': _t(4), 'statement:S1': _t(6)}
    rows = {r[1]: r for r in CP.closure_sums(plan, times)}
    assert rows['bundle:B2'] == (906, 'bundle:B2', 4, 1)            # B2 itself unmeasured
    assert rows['piece:P'] == (910, 'piece:P', 6, 2)
    assert 'statement:X' not in rows                                # someone else's
    est = {r[1]: r for r in CP.closure_sums(plan, times, planned=True)}
    assert est['bundle:B2'] == (976, 'bundle:B2', 4, 1) and est['piece:P'] == (1010, 'piece:P', 6, 2)
    assert 'bundle:B0' not in {r[1] for r in CP.closure_sums(plan, times, skip=['B0'])}


def test_closure_stops_need_heavy_imports_unless_the_mode_is_all():
    rows = [(1300, 'bundle:H', 3, 0), (1200, 'bundle:L', 3, 0), (1100, 'bundle:U', 3, 1), (900, 'bundle:S', 2, 0)]
    times = {'bundle:H': dict(_t(1), closure_bytes=350e6), 'bundle:L': dict(_t(1), closure_bytes=90e6),
             'bundle:S': dict(_t(1), closure_bytes=400e6)}
    assert [r[1] for r in CP.closure_stops(rows, times, 1000, 'heavy')] == ['bundle:H']
    assert [r[1] for r in CP.closure_stops(rows, times, 1000, 'heavy', unknown_heavy=True)] == ['bundle:H', 'bundle:U']
    assert [r[1] for r in CP.closure_stops(rows, times, 1000, 'all')] == ['bundle:H', 'bundle:L', 'bundle:U']
    assert CP.closure_stops(rows, times, 1000, 'off') == [] and CP.closure_stops(rows, times, 0, 'all') == []


def _deep_carve(env, monkeypatch, n=15, secs=75, mb=350, cost=55, **pipeline):
    """An overlap carve whose bundles B0 <- B1 <- ... form one chain of n bundles measured `secs` s each (inside
    the 80 s bundle limit), the top ones importing `mb` MB; pipeline.json gets `pipeline`."""
    plan = _overlap_carve(env, monkeypatch, bundles={'B%d' % i: (cost, secs) for i in range(n)})
    for i, b in enumerate(plan['bundles']):
        b['imports'] = ['B%d' % (i - 1)] if i else []
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    times = json.load(open(env.dir / 'carve_work' / 'times.orig.json'))
    for i in range(n):
        times['bundle:B%d' % i]['closure_bytes'] = mb * 1e6 * (i + 1) / n
    for f in ('times.orig.json', 'times.json'):
        (env.dir / 'carve_work' / f).write_text(json.dumps(times))
    assert run(env, *ARGS_NEW, '--stop-after', 'config').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, **pipeline)))
    return plan


def test_a_heavy_cold_closure_over_the_ceiling_stops_calibrate_before_anything_is_published(env, monkeypatch):
    _deep_carve(env, monkeypatch, accept_heavy_imports=True, closure_stop='heavy')
    r = run(env, '--stop-after', 'calibrate')
    assert r.returncode == 1 and "step 'calibrate'" in r.stderr, r.stdout + r.stderr
    assert 'cold import closure over 1000 s' in r.stderr and 'bundle:B14 (1125 s, 350 MB)' in r.stderr
    assert 'closure_stop' in r.stderr
    log = (env.dir / 'logs' / 'calibrate.log').read_text()
    assert 'closure sums' in log and 'heaviest 1125 s (bundle:B14); 2 of' in log


def test_the_closure_stop_can_be_turned_off_or_raised(env, monkeypatch):
    _deep_carve(env, monkeypatch, accept_heavy_imports=True, closure_stop='off')
    r = run(env, '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'WARNING: 2 item(s) over the 1000 s closure ceiling' in r.stderr
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, closure_stop='heavy', closure_limit=1200)))
    r = run(env, '--redo', 'calibrate', '--stop-after', 'calibrate')
    assert r.returncode == 0 and 'closure ceiling' not in r.stderr, r.stdout + r.stderr


def test_a_light_closure_over_the_ceiling_only_warns(env, monkeypatch):
    # oaiq-081 had items summing ~2,000 s accepted, importing little: the sum alone is no stop by default
    _deep_carve(env, monkeypatch, mb=100)
    r = run(env, '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'calibrate:  WARNING: 2 item(s) over the 1000 s closure ceiling' in r.stderr
    # closure_stop "all": the sum alone stops
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, closure_stop='all')))
    r = run(env, '--redo', 'calibrate', '--stop-after', 'calibrate')
    assert r.returncode == 1 and 'bundle:B14 (1125 s, 100 MB)' in r.stderr, r.stdout + r.stderr


def test_once_publishing_began_the_closure_ceiling_only_warns(env, monkeypatch):
    # carves past their first publish when this check arrived: the shape is frozen, a stop would only strand them
    _deep_carve(env, monkeypatch, accept_heavy_imports=True, closure_stop='heavy')
    (env.dir / 'publish').mkdir(exist_ok=True)
    (env.dir / 'publish' / 'run_state.json').write_text('{}')
    r = run(env, '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'publishing began, so no stop' in r.stderr


def test_a_streaming_measure_releases_nothing_while_a_heavy_closure_is_estimated_over_the_ceiling(env, monkeypatch):
    _deep_carve(env, monkeypatch, cost=75, accept_heavy_imports=True, closure_stop='heavy')
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert any('closure ceiling' in l and 'none released' in l for l in _stream_lines(r)), r.stdout
    assert not any(l.startswith('systemd-run') for l in _raw(env))
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'auto_config' not in st and 'publishing_started' not in st


# ---- lean_src must be the root's import closure (2026-10-27) -------------------------------------
# oaiq-033/034/038/040/046/048: after a GitHub 429, workers passed the whole OpenAI tree (1.4 GB,
# 121,736 modules) as --lean-src; filter_patches and port then took every OAI.* module as input
# (25-50 min, then ~340 "not ported" lines, or a port of everything).

def _tree(root, outside):
    lean = root / 'lean'
    (lean / 'OAI' / 'Pre').mkdir(parents=True)
    (lean / 'OAI' / 'Pre' / 'Main.lean').write_text('import Mathlib\nimport OAI.Pre.A\n')
    (lean / 'OAI' / 'Pre' / 'A.lean').write_text('import Mathlib\n')
    (lean / 'OAI' / 'Other').mkdir(parents=True)
    for i in range(outside):
        (lean / 'OAI' / 'Other' / ('M%d.lean' % i)).write_text('import Mathlib\n')
    return lean


def test_closure_check_counts_modules_outside_the_closure(tmp_path):
    sys.path.insert(0, ROOT)
    from p2mlib import carvepipeline as CP
    lean = _tree(tmp_path, 3)
    assert CP.outside_closure(str(lean), 'OAI.Pre.Main') == (3, 2)
    assert CP.outside_closure(str(_tree(tmp_path / 'b', 0)), 'OAI.Pre.Main') == (0, 2)


def test_a_whole_tree_as_lean_src_is_refused_before_port(env):
    lean = _tree(env.tmp / 'whole', 60)
    r = run(env, *ARGS, '--lean-src', str(lean), '--stop-after', 'port')
    assert r.returncode != 0 and 'import closure' in (r.stdout + r.stderr)
    assert ('oai_port_modules', str(lean)) not in tools_called(env)


def test_a_closure_only_lean_src_passes(env):
    lean = _tree(env.tmp / 'closure', 0)
    r = run(env, *ARGS, '--lean-src', str(lean), '--stop-after', 'port')
    assert r.returncode == 0, r.stderr
    assert ('oai_port_modules', str(lean)) in tools_called(env)


def test_a_bare_def_name_means_the_definitions_module(env):
    # oaiq-042: `--def Def_CriticalStripMass` reached `lake build Def_CriticalStripMass` ("unknown
    # target") after an hour of fetch, port and build
    run(env, *ARGS, '--def', 'Def_A', '--stop-after', 'inputs')
    assert json.load(open(env.dir / 'pipeline.json'))['defs'] == ['Definitions.Def_A']


def test_a_bare_def_name_stored_before_the_rule_is_read_as_the_definitions_module(env):
    # oaiq-125: oaiq-022's pipeline.json (2026-10-26) held a bare "Def_AffineBernstein", so its resume
    # reached `lake build Def_AffineBernstein` ("unknown target") in wsbuild
    run(env, *ARGS, '--def', 'Def_A', '--stop-after', 'fetch')
    p = json.load(open(env.dir / 'pipeline.json'))
    p['defs'] = ['Def_A']
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    r = run(env, '--def', 'Def_A', '--stop-after', 'inputs')
    assert r.returncode == 0, r.stdout + r.stderr
    assert json.load(open(env.dir / 'pipeline.json'))['defs'] == ['Definitions.Def_A']


# ---- --detach / --wait (2026-10-27) ------------------------------------------------------------
# oaiq-033/034/036/038/041/042/046/049: the driver ran inside a Bash background command, which the
# harness kills at 2 h, mid-build or mid-graph. Detached, the driver is its own systemd user unit;
# what an agent arms is a --wait, and a killed wait costs nothing.

def _cp():
    sys.path.insert(0, SCRIPTS)
    import carve_pipeline
    return carve_pipeline


def test_detach_command_runs_the_same_arguments_as_a_user_unit(tmp_path):
    cp = _cp()
    env = {'PATH': '/x/lean-cap:/usr/bin', 'HOME': '/h', 'P2M_WORKSPACE': '/ws', 'LEAN_PRIORITY': '7', 'SECRET': 's'}
    unit, cmd = cp.detach_command(str(tmp_path / 'carve'), ['--from', 'graph', '--detach'], '/s/carve_pipeline.py', env)
    assert unit.startswith('carve-') and cmd[:3] == ['systemd-run', '--user', '--unit=' + unit]
    assert '--collect' in cmd and '-p' in cmd and 'WorkingDirectory=%s' % (tmp_path / 'carve') in cmd
    for kv in ('PATH=/x/lean-cap:/usr/bin', 'HOME=/h', 'P2M_WORKSPACE=/ws', 'LEAN_PRIORITY=7'):
        assert '--setenv=' + kv in cmd
    assert not any('SECRET' in c for c in cmd)
    inner = cmd[-1]
    assert '/s/carve_pipeline.py' in inner and '--from graph' in inner and '--detach' not in inner
    assert '== driver exit' in inner and 'driver.log' in inner
    assert cp.detach_command(str(tmp_path / 'carve'), [], 'x', env)[0] == unit   # one unit name per carve


def test_snapshot_rev_moves_a_carve_recorded_on_another_snapshot(monkeypatch):
    # q145: a large built carve takes a tool fix on a private commit (openai-ports.md, "--snapshot <commit>")
    # instead of HEAD, whose compat change would rebuild every module; `--upgrade --snapshot REV` went to
    # HEAD, and `--snapshot REV` alone exited "Use --upgrade"
    import types
    cp = _cp()
    calls = []
    monkeypatch.setattr(cp.snapshot, 'snapshot', lambda rev=None, allow_dirty=False: calls.append(rev) or '/c/' + (rev or 'HEAD'))
    state = {'snapshot': {'sha': 'aaa', 'path': '/c/aaa'}}
    for here, up in (('/c/aaa', True), ('/c/aaa', False), (None, True), (None, False)):
        monkeypatch.setattr(cp.snapshot, 'snapshot_root_of', lambda path, h=here: h)
        a = types.SimpleNamespace(upgrade=up, snapshot='bbb', allow_dirty=False)
        assert cp.choose_snapshot(a, state) == '/c/bbb'
    # already inside the requested snapshot: run there
    monkeypatch.setattr(cp.snapshot, 'snapshot_root_of', lambda path: '/c/bbb')
    a = types.SimpleNamespace(upgrade=False, snapshot='bbb', allow_dirty=False)
    assert cp.choose_snapshot(a, state) == '/c/bbb'


def test_wait_reads_the_last_detached_run():
    cp = _cp()
    assert cp.wait_result('') is None
    assert cp.wait_result('== detached 1\n== driver exit 1\n== detached 2\nrunning graph\n') is None
    assert cp.wait_result('== detached 1\n== driver exit 1\n== detached 2\npipeline ok\n== driver exit 0\n') == 0
    assert cp.wait_result('== detached 1\nstep failed\n== driver exit 1\n') == 1



def test_a_piece_under_the_cap_never_forces_a_replan():
    # oaiq-035/037 (KMedian): one piece measured 101-106 s against a 88 s limit; calibrate raised the
    # scale twice (~1 h of measuring each, 11 -> 80 bundles), then stopped. A piece is a proof: it can
    # be resubmitted, and the rule is to submit as is and split after two real timeouts. Bundles and
    # statements freeze at publish, so they keep the strict limit.
    r = CP.calibration(_plan({'B0': 55}, {'P': 46}), {'bundle:B0': _t(20), 'piece:P': _t(98)}, 8, 55)
    assert r['over'] == [] and r['new_scale'] == 8
    r = CP.calibration(_plan({'B0': 55}, {'P': 46}), {'bundle:B0': _t(250), 'piece:P': _t(250)}, 8, 55)
    assert [x[0] for x in r['over']] == ['bundle:B0', 'piece:P']
    # oaiq-031: a 192 s piece timed out three times at the verifier's 300 s; pieces are excused only
    # up to 100 s (dbenbenn 2026-11-08, was 120: 119 s and 126 s whole-file solutions timed out twice in q209,
    # q196, as 118-126 s pieces did 3x in oaiq-078; 94-103 s passed first time)
    r = CP.calibration(_plan({'B0': 55}, {'P': 10}), {'bundle:B0': _t(20), 'piece:P': _t(192)}, 8, 55)
    assert [x[0] for x in r['over']] == ['piece:P']
    r = CP.calibration(_plan({'B0': 55}, {'P': 10}), {'bundle:B0': _t(20), 'piece:P': _t(135)}, 8, 55)
    assert [x[0] for x in r['over']] == ['piece:P']
    r = CP.calibration(_plan({'B0': 55}, {'P': 10}), {'bundle:B0': _t(20), 'piece:P': _t(118)}, 8, 55)
    assert [x[0] for x in r['over']] == ['piece:P']
    r = CP.calibration(_plan({'B0': 55}, {'P': 10}), {'bundle:B0': _t(20), 'piece:P': _t(100)}, 8, 55)
    assert r['over'] == []
    r = CP.calibration(_plan({'B0': 55}), {'bundle:B0': _t(106)}, 8, 55)
    assert [x[0] for x in r['over']] == ['bundle:B0']


def test_upgrade_works_when_run_from_the_old_snapshot(env, monkeypatch):
    # oaiq-034: `--upgrade` invoked through the carve's old snapshot (the path an agent had recorded)
    # silently kept the old sha, and the port re-ran with the old rewrite in 2 s
    monkeypatch.setenv('STUB_FAIL', 'carve plan')
    run(env, *ARGS)
    old = json.load(open(env.dir / 'pipeline_state.json'))['snapshot']['path']
    write_tools(env.repo, 'v2')
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', 'v2')
    monkeypatch.delenv('STUB_FAIL')
    env.log.write_text('')
    r = subprocess.run([sys.executable, os.path.join(old, 'prove2me', 'scripts', 'carve_pipeline.py'), str(env.dir),
                        '--upgrade', '--redo', 'dryrun'], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    assert {c['version'] for c in calls(env)} == {'v2'}
    assert json.load(open(env.dir / 'pipeline_state.json'))['snapshot']['sha'] == git(env.repo, 'rev-parse', 'HEAD')


def test_prose_template_gets_the_sources_for_its_module_links(env):
    # oaiq-035: with oai_meta.json lacking lean_root, the guessed module paths doubled a directory
    # (KMedian/KMedian/Analysis/..., 225 broken links); the pipeline knows the sources, so it says
    run(env, *ARGS, '--stop-after', 'prose')
    prose = [c for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'prose-template']
    a = prose[0]['argv']
    assert a[a.index('--lean-root') + 1] == str(env.dir / 'src' / 'lean')



def test_a_slow_piece_alone_stops_calibrate_with_the_forcing_hint(env, monkeypatch):
    # oaiq-031: a piece of 20 private `decide +kernel` lemmas measured 192 s (planned 10 s); re-planning
    # does not shrink a piece (KMedian's stayed at 106 s through two), so calibrate stops at once and
    # says what worked: force the lemmas by their graph node names (20 pieces of ~11 s)
    work = env.dir / 'carve_work'
    work.mkdir(parents=True, exist_ok=True)
    (work / 'plan.json').write_text(json.dumps(_plan({'B0': 55}, {'OAI.X.certificate_valid': 10})))
    (work / 'times.json').write_text(json.dumps({'bundle:B0': _t(20), 'piece:OAI.X.certificate_valid': _t(192)}))
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 1
    assert 'piece:OAI.X.certificate_valid' in r.stderr and 'forced' in r.stderr and 'decide +kernel' in r.stderr
    assert json.load(open(env.dir / 'pipeline_state.json')).get('replans', 0) == 0
    assert [t[0] for t in tools_called(env)].count('carve_measure') == 1


def test_meta_prefixes_must_be_the_ports(tmp_path):
    # oaiq-031: prefixes ["OAI.Algebra.AuslanderReiten"] (the result's folder) while the port strips
    # OAI.Algebra: 181 prose files linked lean/OAI/Algebra/AuslanderReiten/AuslanderReiten/... (404)
    lean = tmp_path / 'lean'
    (lean / 'OAI' / 'Algebra' / 'AuslanderReiten').mkdir(parents=True)
    meta = tmp_path / 'oai_meta.json'
    base = {'title': 'T', 'date': 'd', 'family': '1', 'commit': 'a' * 40}
    meta.write_text(json.dumps(dict(base, prefixes=['OAI.Algebra.AuslanderReiten'])))
    why = CP.check_meta(str(meta), str(lean), 'OAI.Algebra.AuslanderReiten.All')
    assert why and 'OAI.Algebra' in why and 'port' in why
    meta.write_text(json.dumps(dict(base, prefixes=['OAI.Algebra'])))
    assert CP.check_meta(str(meta), str(lean), 'OAI.Algebra.AuslanderReiten.All') is None


def test_vendored_packages_are_ported_with_the_oai_prefixes(tmp_path):
    # oaiq-083: JointDickman imports PrimeNumberTheoremAnd and StrongPNT, third-party packages the
    # openai/math repo does not ship; their sources placed beside OAI/ in src/lean must be ported
    # (as modules under their own top directory) and must not make the OAI-only meta prefixes wrong
    lean = tmp_path / 'lean'
    (lean / 'OAI' / 'NumberTheory').mkdir(parents=True)
    (lean / 'PrimeNumberTheoremAnd' / 'Erdos970').mkdir(parents=True)
    (lean / 'PrimeNumberTheoremAnd' / 'Erdos970' / 'A.lean').write_text('import Mathlib\n')
    (lean / 'StrongPNT').mkdir()
    (lean / 'StrongPNT' / 'B.lean').write_text('import Mathlib\n')
    (lean / 'Empty').mkdir()
    assert CP.openai_prefixes(str(lean)) == ['OAI.NumberTheory', 'PrimeNumberTheoremAnd', 'StrongPNT']
    meta = tmp_path / 'oai_meta.json'
    meta.write_text(json.dumps({'title': 'T', 'date': 'd', 'family': '12', 'commit': 'a' * 40,
                                'prefixes': ['OAI.NumberTheory']}))
    assert CP.check_meta(str(meta), str(lean), 'OAI.NumberTheory.Main') is None


# ---- config_set edits after `config` ran (oaiq-051, 2026-10-27) ----------------------------------
# A post-carve proof fix goes in config `patches`; set in pipeline.json's config_set on a resume, it
# never reached config.json (the config step was done), so measure kept failing on unpatched text.

def test_a_changed_config_set_reaches_config_json_and_reruns_from_gen(env):
    run(env, *ARGS, '--config-set', json.dumps({'budget_note': 'a'}), '--stop-after', 'measure')
    cfg_path = env.dir / 'config.json'
    cfg = json.load(open(cfg_path))
    cfg['time_scale'] = 8                                    # what calibrate wrote: must survive
    json.dump(cfg, open(cfg_path, 'w'))
    p = json.load(open(env.dir / 'pipeline.json'))
    p['config_set'] = {'budget_note': 'a', 'patches': 'carve_patches.json'}
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env, '--stop-after', 'measure')
    assert r.returncode == 0, r.stderr
    cfg = json.load(open(cfg_path))
    assert cfg['patches'] == 'carve_patches.json' and cfg['time_scale'] == 8
    called = tools_called(env)
    assert ('carve_prep', 'config') not in called and called[0] == ('carve', 'gen')
    assert 'config_set changed' in r.stdout
    # so does an instance to hide: only lines of the generated files change (q902)
    p['config_set']['hide_library_instances'] = {'Lib.loop': 'Mathlib.A'}
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    run(env, '--stop-after', 'measure')
    assert tools_called(env)[0] == ('carve', 'gen')
    # another key re-plans
    p['config_set']['forced_note'] = 1
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    run(env, '--stop-after', 'measure')
    assert tools_called(env)[0] == ('carve', 'plan')


def test_changed_parents_rerun_only_what_prepares_the_publisher(env):
    # q900: `parents` is read by publish-prep alone, yet adding it to a planned and generated extension re-ran the
    # plan and the generation (an hour)
    run(env, *ARGS, '--stop-after', 'publish_prep')
    p = json.load(open(env.dir / 'pipeline.json'))
    parents = [{'plan': '/x/plan.json', 'state': '/x/run_state.json'}]
    p['config_set'] = {**(p.get('config_set') or {}), 'parents': parents, 'template_forced': ['A.b']}
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env, '--stop-after', 'publish_prep')
    assert r.returncode == 0, r.stderr
    assert json.load(open(env.dir / 'config.json'))['parents'] == parents
    called = tools_called(env)
    assert ('carve_prep', 'publish-prep') in called
    assert not {('carve', 'plan'), ('carve', 'gen')} & set(called) and 'carve_measure' not in {t for t, _ in called}
    # together with new patches the generation runs again, not the plan
    p['config_set'] = {**p['config_set'], 'parents': [], 'patches': 'carve_patches.json'}
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    run(env, '--stop-after', 'gen')
    assert tools_called(env)[0] == ('carve', 'gen')


def test_patch_rows_added_after_gen_go_into_the_files_without_a_generation(env, monkeypatch):
    # q900: 65 minutes of generation for each round of proof patches
    monkeypatch.setenv('STUB_HOOK_carve_gen', "os.makedirs('out/solutions', exist_ok=True); "
                       "open('out/solutions/Sol_t.lean', 'w').write('by simp [x]')")
    rows = env.dir / 'carve_patches.json'
    env.dir.mkdir(exist_ok=True)
    rows.write_text('[]')
    r = run(env, *ARGS, '--config-set', json.dumps({'patches': 'carve_patches.json'}), '--stop-after', 'gen')
    assert r.returncode == 0, r.stdout + r.stderr
    sol = env.dir / 'out' / 'solutions' / 'Sol_t.lean'

    def edit(new):
        rows.write_text(json.dumps([{'literal_old': a, 'literal_new': b} for a, b in new]))
        env.log.write_text('')
        r = run(env, '--stop-after', 'gen')
        return r, ('carve', 'gen') in tools_called(env)
    r, gen = edit([('simp [x]', 'simp [y]')])
    assert r.returncode == 0 and not gen and sol.read_text() == 'by simp [y]', r.stdout
    r, gen = edit([('simp [x]', 'simp [y]'), ('nowhere', '')])
    assert r.returncode != 0 and not gen and 'MATCHING NO GENERATED FILE' in r.stdout + r.stderr
    r, gen = edit([('simp [x]', 'simp [y]'), ('[y]', '[z]')])          # the idle row corrected
    assert r.returncode == 0 and not gen and sol.read_text() == 'by simp [z]', r.stdout
    r, gen = edit([('[y]', '[z]')])                                    # a row taken back
    assert gen
    env.log.write_text('')
    run(env, '--redo', 'gen', '--stop-after', 'gen')                   # asked for with the same rows
    assert ('carve', 'gen') in tools_called(env)


def test_a_config_set_added_to_a_state_from_before_the_record_still_applies(env):
    # oaiq-120: a carve from before `config_set_applied` was recorded; config_set gained `frozen`/`forced` on the
    # resume, which took it as already applied, so the run went straight to publish with the old plan
    run(env, *ARGS, '--stop-after', 'measure')
    sp = env.dir / 'pipeline_state.json'
    st = json.load(open(sp))
    st.pop('config_set_applied', None)
    json.dump(st, open(sp, 'w'))
    p = json.load(open(env.dir / 'pipeline.json'))
    p['config_set'] = {'forced_note': 1}
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env, '--stop-after', 'measure')
    assert r.returncode == 0, r.stderr
    assert json.load(open(env.dir / 'config.json'))['forced_note'] == 1
    assert tools_called(env)[0] == ('carve', 'plan')
    # nothing changed: nothing re-runs
    env.log.write_text('')
    run(env, '--stop-after', 'measure')
    assert ('carve', 'plan') not in tools_called(env)


def test_measure_keeps_going_past_a_failed_file(env):
    # oaiq-051: carve_measure stopped at the first failing proof, ~12 min per fix
    run(env, *ARGS, '--stop-after', 'measure')
    m = [c for c in calls(env) if c.get('tool') == 'carve_measure'][0]
    assert '--keep-going' in m['argv']


def test_a_replan_sets_aside_the_repairs_of_the_old_bundle_numbering(env, monkeypatch):
    # work/repairs.json keys cuts by file name (Def_X030.lean); a re-plan renumbers the bundles, so
    # the old cuts would be re-applied to different files (oaiq-039: C030 lost two needed imports)
    _calibration_setup(env, monkeypatch, {'bundle:B0': _t(30), 'bundle:B1': _t(50)})
    (env.dir / 'carve_work' / 'repairs.json').write_text(json.dumps({'Def_X030.lean': ['import Definitions.Def_X007']}))
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 0, r.stdout + r.stderr
    assert not (env.dir / 'carve_work' / 'repairs.json').exists()
    assert (env.dir / 'carve_work' / 'repairs.before-replan-1.json').exists()



def test_meta_needs_the_prose_keys_at_config(tmp_path):
    # oaiq-066: a meta without `family` passed config and crashed publish_prep with a KeyError after the
    # hour of measuring; the prose template's own check came later still
    lean = tmp_path / 'lean'
    (lean / 'OAI' / 'Pre').mkdir(parents=True)
    meta = tmp_path / 'oai_meta.json'
    good = {'title': 'T', 'date': 'd', 'family': '250', 'commit': 'a' * 40, 'prefixes': ['OAI.Pre']}
    meta.write_text(json.dumps(good))
    assert CP.check_meta(str(meta), str(lean), 'OAI.Pre.Main') is None
    for k in ('title', 'date', 'family', 'commit'):
        meta.write_text(json.dumps({x: v for x, v in good.items() if x != k}))
        why = CP.check_meta(str(meta), str(lean), 'OAI.Pre.Main')
        assert why and repr(k) in why, k
    meta.write_text(json.dumps(dict(good, commit='adc7f12')))
    assert '40' in CP.check_meta(str(meta), str(lean), 'OAI.Pre.Main')


def test_publish_runs_again_whenever_publish_is_asked(env):
    # oaiq-065/071: after a re-split, `--publish` said "pipeline ok" in 2 s because the publish step
    # was recorded done; split_run resumes from its run state, so running it again is always safe
    assert run(env, *ARGS, '--publish').returncode == 0
    env.log.write_text('')
    assert run(env, '--publish').returncode == 0
    assert ('split_run', 'publish/run.json') in tools_called(env)
    go = [c['argv'] for c in calls(env) if c.get('tool') == 'split_run']
    assert any('--go' in a for a in go)


def _pieces_over(env, times):
    work = env.dir / 'carve_work'
    work.mkdir(parents=True, exist_ok=True)
    plan = _plan({'B0': 55}, {'P%d' % i: 40 for i in range(len(times))})
    (work / 'plan.json').write_text(json.dumps(plan))
    t = {'bundle:B0': _t(20)}
    t.update({'piece:P%d' % i: _t(s) for i, s in enumerate(times)})
    (work / 'times.json').write_text(json.dumps(t))


def test_pieces_uniformly_over_plan_replan_at_their_ratio(env, monkeypatch):
    # oaiq-073 (VlasovMaxwell): 10 pieces at 151-203 s against plans of 32-52 s (ratio 3.5-4.3, heavy
    # analysis, no kernel computation); calibrate stopped, and raising time_scale to ~4 by hand re-planned
    # into 364 items that all fitted. Several pieces over by a similar large ratio: the model underestimates
    # this port, so re-plan at the median ratio.
    _pieces_over(env, [160, 170, 155])
    (env.repo / 'prove2me' / 'scripts' / 'carve_measure.py').write_text(CALIBRATING_MEASURE)
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', 'calibrating measure stub')
    monkeypatch.setenv('STUB_TIMES_AFTER', json.dumps({'bundle:B0': _t(20), 'piece:P0': _t(40),
                                                       'piece:P1': _t(45), 'piece:P2': _t(38)}))
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}), '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stderr
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['time_scale'] == round(1.2 * 160 / 40, 1)
    assert json.load(open(env.dir / 'pipeline_state.json'))['replans'] == 1


def test_a_lone_or_scattered_slow_piece_still_stops_with_the_profiling_hint(env, monkeypatch):
    # oaiq-031/075: one slow piece is something specific (kernel computation; or oaiq-075's statement whose
    # .olean serialization took 316 s while elaboration took 4 s): profile it, don't re-plan
    _pieces_over(env, [192])
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 1 and 'olean' in r.stderr and 'profiler' in r.stderr
    assert json.load(open(env.dir / 'pipeline_state.json')).get('replans', 0) == 0


def test_names_are_checked_right_after_gen(env):
    # oaiq-068, oaiq-074: names already live with other text stopped publish after ~6 h of porting and
    # measuring; the same lookup split_run's dry run does now runs right after gen
    run(env, *ARGS, '--stop-after', 'measure')
    seq = tools_called(env)
    i = seq.index(('carve', 'gen'))
    assert seq[i + 1] == ('carve_prep', 'name-check')
    assert seq.index(('carve_prep', 'name-check')) < [t[0] for t in seq].index('carve_measure')


def test_name_check_builds_a_read_only_run_from_the_carve(tmp_path, monkeypatch):
    sys.path.insert(0, SCRIPTS)
    import carve_prep as CPR
    from p2mlib import splitrun as R
    work, out = tmp_path / 'work', tmp_path / 'out'
    (out / 'lib').mkdir(parents=True)
    work.mkdir()
    (work / 'plan.json').write_text('{}')
    seen = {}

    class FakeRunner:
        def __init__(self, cfg, api):
            seen['cfg'] = cfg
            seen['readonly'] = isinstance(api, R.ReadOnly)

        def reconcile(self, write=True):
            seen['write'] = write
            return {'statement:A.t': 'id1'}, [{'item': 'bundle:B0', 'kind': 'bundle', 'name': 'B0', 'id': 'x',
                                                'author': 'someone', 'file': str(out / 'lib' / 'Def_B0.lean'),
                                                'diff': 'their text'}]
    monkeypatch.setattr(R, 'Runner', FakeRunner)
    monkeypatch.setattr(R, 'LiveApi', lambda: object())
    cfg = {'plan': str(work / 'plan.json'), 'out': str(out), 'work': str(work)}
    ok, msg = CPR.name_check(cfg)
    assert not ok and 'B0' in msg and 'statement_suffix' in msg
    assert seen['readonly'] and seen['write'] is False
    assert seen['cfg']['plan'] == str(work / 'plan.json') and seen['cfg']['out'] == str(out)
    assert not os.path.exists(seen['cfg']['state'])            # nothing written


def test_calibration_reports_a_slow_statement_apart_and_accept_over_does_not_excuse_it():
    # opus-kadison (oaiq-039): statements at 110 s and 176 s published, then every verify that imported
    # them failed ("Failed to resolve platform imports: Module compilation timed out"); calibrate never
    # looked at statements
    plan = dict(_plan({'B0': 55}), stubs={'A.slow': {}, 'A.fine': {}, 'A.live': {}}, external=['A.ext'])
    times = {'bundle:B0': _t(20), 'statement:A.slow': _t(110), 'statement:A.fine': _t(16),
             'statement:A.live': _t(120), 'statement:A.ext': _t(300)}
    r = CP.calibration(plan, times, 1.2, 55, frozen=['A.live'], accepted=['statement:A.slow'])
    assert r['over'] == [] and r['statements_over'] == [('statement:A.slow', 110)]


def test_a_slow_statement_stops_calibrate_with_the_abbrev_remedy(env):
    work = env.dir / 'carve_work'
    work.mkdir(parents=True, exist_ok=True)
    (work / 'plan.json').write_text(json.dumps(dict(_plan({'B0': 55}), stubs={'A.big': {}})))
    (work / 'times.json').write_text(json.dumps({'bundle:B0': _t(20), 'statement:A.big': _t(176)}))
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 1 and 'A.big' in r.stderr and 'abbrev' in r.stderr
    assert json.load(open(env.dir / 'pipeline_state.json')).get('replans', 0) == 0


# ---- port rules, LeanInfo and config consumers are step inputs (oaiq-047, oaiq-085, oaiq-092) ----------

def _commit(env, rel, text, msg='edit'):
    p = env.repo / 'prove2me' / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', msg)


def _ported(env):
    return [c for c in calls(env) if c.get('tool') == 'oai_port_modules']


def test_upgrade_with_changed_port_rules_ports_again_by_itself(env):
    # oaiq-085/092: after a skill fix to an oaiport rewrite, `--upgrade` kept the old ported text and the
    # build failed the same way; it took `--upgrade --redo port`
    assert run(env, *ARGS, '--stop-after', 'port').returncode == 0
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    assert _ported(env) and 'stale: port' in r.stdout and 'port rules' in r.stdout


def test_a_changed_compat_source_ports_again_too(env):
    _commit(env, 'lean/compat_4_34.lean', '-- compat v1\n')
    assert run(env, *ARGS, '--stop-after', 'port').returncode == 0
    _commit(env, 'lean/compat_4_34.lean', '-- compat v2\n')
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_upgrade_that_leaves_the_port_rules_alone_does_not_port_again(env):
    assert run(env, *ARGS).returncode == 0
    _commit(env, 'scripts/carve.py', (env.repo / 'prove2me' / 'scripts' / 'carve.py').read_text() + '\n# other fix\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not _ported(env) and ('carve', 'graph') not in tools_called(env)


def test_a_carver_change_runs_gen_again_before_publishing(env):
    # q145 (2026-11-01): a carver fix (an info command kind missing from DIAGNOSTIC) did not reach the staged
    # files: the resume re-ran measure on the old gen output, and it took `--redo gen` (25 minutes lost)
    assert run(env, *ARGS).returncode == 0
    _commit(env, 'p2mlib/carve.py', open(os.path.join(ROOT, 'p2mlib', 'carve.py')).read() + '\n# a carver fix\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'stale: gen' in r.stdout and 'carver' in r.stdout
    assert ('carve', 'gen') in tools_called(env) and ('carve', 'graph') not in tools_called(env)
    assert not _ported(env)


def test_once_publishing_started_a_carver_change_keeps_gen(env):
    assert run(env, *ARGS, '--publish').returncode == 0
    _commit(env, 'p2mlib/carve.py', open(os.path.join(ROOT, 'p2mlib', 'carve.py')).read() + '\n# a carver fix\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    assert ('carve', 'gen') not in tools_called(env)
    assert 'publishing has started' in r.stdout and '--redo gen' in r.stdout


def test_changed_port_options_port_again(env):
    assert run(env, *ARGS).returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    p['compat_imports'] = 'narrow'
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env, '--stop-after', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr
    assert '--compat-imports' in _ported(env)[0]['argv']


def test_hide_instances_reach_every_ported_module_and_port_again(env):
    # oaiq-122: FactorGeneration builds its own CStarAlgebra/order instances on `M.toStarSubalgebra`, and the compat
    # block's global von Neumann instances (for Kadison similarity, whose closure shares modules with it) made `whnf`
    # time out; pipeline.json `hide_instances` hides them in every module through the port's --header
    assert run(env, *ARGS).returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    p['hide_instances'] = ['OAI.vonNeumannToStarSubalgebraIsClosed', 'OAI.starSubalgebraStarOrderedRing']
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env, '--stop-after', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr
    argv = _ported(env)[0]['argv']
    h = argv[argv.index('--header') + 1]
    assert open(h).read() == ('attribute [-instance] OAI.vonNeumannToStarSubalgebraIsClosed '
                              'OAI.starSubalgebraStarOrderedRing\n')
    filt = [c for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'filter-patches']
    assert all('--header' in c['argv'] for c in filt)


def test_unif_integrable_reaches_port_and_filter_patches_and_ports_again(env):
    # q141 (Boltzmann): pipeline.json `unif_integrable` turns on the uniform integrability shim; patches are
    # counted against the shimmed text, so filter_patches must get the option too, and a changed value re-ports
    assert run(env, *ARGS).returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    p['unif_integrable'] = 'on'
    json.dump(p, open(env.dir / 'pipeline.json', 'w'))
    env.log.write_text('')
    r = run(env, '--stop-after', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr
    argv = _ported(env)[0]['argv']
    assert argv[argv.index('--unif-integrable') + 1] == 'on'
    filt = [c for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'filter-patches']
    assert all('--unif-integrable' in c['argv'] for c in filt)


def _forget_rule_hashes(env):
    """A state written before the rule hashes were recorded."""
    st = json.load(open(env.dir / 'pipeline_state.json'))
    for rec in st['steps'].values():
        for k in list(rec.get('in') or {}):
            if k in ('port rules', 'filter rules', 'port options', 'LeanInfo tool'):
                del rec['in'][k]
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))


def test_a_state_without_rule_hashes_compares_with_the_snapshot_that_ported(env):
    # the live carves of 2026-10-29 have no rule hash recorded; logs/port.log names the snapshot
    # that ported, so an --upgrade over a rule change still re-ports
    assert run(env, *ARGS, '--stop-after', 'port').returncode == 0
    _forget_rule_hashes(env)
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_a_state_without_rule_hashes_is_not_stale_without_an_upgrade(env):
    assert run(env, *ARGS).returncode == 0
    _forget_rule_hashes(env)
    env.log.write_text('')
    assert run(env).returncode == 0 and tools_called(env) == []


def test_a_changed_leaninfo_reruns_graph_with_a_warning_before_plan(env):
    # oaiq-047: an upgrade across a LeanInfo.lean change left `graph` done, and `plan` re-ran LeanInfo
    # on 1259 modules one at a time for ~3 h with no output. Re-running `graph` instead does it in
    # parallel with progress, and the driver says what is coming first.
    _commit(env, 'lean/LeanInfo.lean', '-- v1\n')
    assert run(env, *ARGS, '--stop-after', 'graph').returncode == 0
    _commit(env, 'lean/LeanInfo.lean', '-- v2\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert seq.index(('carve', 'graph')) < seq.index(('carve', 'plan')) and not _ported(env)
    assert 'LeanInfo' in r.stdout and '1 module' in r.stdout
    # once every step that loads the graph is done, a LeanInfo change costs nothing
    _commit(env, 'lean/LeanInfo.lean', '-- v3\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0 and tools_called(env) == [], r.stdout


def test_redo_config_that_changes_config_json_reruns_its_consumers(env):
    # oaiq-047: `--redo config` reset time_scale but left `plan` done; the old 2758-node plan was measured
    assert run(env, *ARGS).returncode == 0
    cfg = json.load(open(env.dir / 'config.json'))
    cfg['time_scale'] = 6.6                                  # what calibrate wrote
    json.dump(cfg, open(env.dir / 'config.json', 'w'))
    env.log.write_text('')
    r = run(env, '--redo', 'config')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert seq[0] == ('carve_prep', 'config') and ('carve_prep', 'ext-defs') in seq and ('carve', 'plan') in seq
    assert ('carve', 'graph') not in seq                     # what graph reads did not change


def test_redo_config_with_the_same_config_json_leaves_the_rest(env):
    assert run(env, *ARGS).returncode == 0
    env.log.write_text('')
    assert run(env, '--redo', 'config').returncode == 0
    assert tools_called(env) == [('carve_prep', 'config')]


# ---- --wait reports this run's exit; --detach names what holds the carve (oaiq-084) -------------------

def test_wait_ignores_an_exit_line_of_another_run():
    # oaiq-084: `--wait` returned 0 at once while the unit was still in `publish`, reading an old
    # "driver exit 0". Each detached run carries an id, and only its own exit line ends it.
    cp = _cp()
    old = '== detached 1 run r1\npipeline ok\n== driver exit 0 run r1\n'
    assert cp.wait_result(old) == 0
    # a second --detach whose unit never started, then the first run's exit line lands after it
    assert cp.wait_result('== detached 1 run r1\n== detached 2 run r2\n== driver exit 0 run r1\n') is None
    assert cp.wait_result(old + '== detached 2 run r2\n== publish\n== driver exit 1 run r2\n') == 1
    # a log from before run ids
    assert cp.wait_result('== detached 1\n== driver exit 1\n') == 1


def test_detach_command_tags_the_exit_line_with_the_run(tmp_path):
    cp = _cp()
    unit, cmd = cp.detach_command(str(tmp_path / 'carve'), [], '/s/carve_pipeline.py', {}, run_id='r7')
    assert '== driver exit $? run r7' in cmd[-1]


def _wait_args(d, minutes):
    return type('A', (), {'dir': str(d), 'wait': minutes})()


def test_wait_keeps_waiting_while_the_unit_is_active(tmp_path, monkeypatch, capsys):
    # whatever the log says, an active unit is a run that has not ended
    cp = _cp()
    log = tmp_path / 'logs' / 'driver.log'
    log.parent.mkdir(parents=True)
    log.write_text('== detached 2026-10-28 22:51:00 run r1\npipeline ok\n== driver exit 0 run r1\n')
    states = iter([True, True, False])
    monkeypatch.setattr(cp, 'unit_active', lambda unit: next(states))
    monkeypatch.setattr(cp.time, 'sleep', lambda s: None)
    assert cp.wait(_wait_args(tmp_path, 100)) == 0
    out = capsys.readouterr().out
    assert 'run r1' in out and '2026-10-28 22:51:00' in out
    monkeypatch.setattr(cp, 'unit_active', lambda unit: True)
    assert cp.wait(_wait_args(tmp_path, 0)) == 4


def test_wait_says_when_the_run_had_already_ended(tmp_path, monkeypatch, capsys):
    cp = _cp()
    log = tmp_path / 'logs' / 'driver.log'
    log.parent.mkdir(parents=True)
    log.write_text('== detached 2026-10-28 22:51:00 run r1\npipeline ok\n== driver exit 0 run r1\n')
    monkeypatch.setattr(cp, 'unit_active', lambda unit: False)
    assert cp.wait(_wait_args(tmp_path, 100)) == 0
    assert 'already ended' in capsys.readouterr().out


def test_detach_wait_hint_runs_the_script_with_python(tmp_path, monkeypatch, capsys):
    # q540 (2026-12-01): the "wait with:" line named the snapshot script alone, which is not executable (exit 126)
    cp = _cp()
    monkeypatch.setattr(cp.runlock, 'held_by', lambda key: None)
    monkeypatch.setattr(cp.shutil, 'which', lambda x: None)
    monkeypatch.setattr(cp.subprocess, 'Popen', lambda *a, **k: None)
    a = type('A', (), {'dir': str(tmp_path), 'dir_arg': str(tmp_path)})()
    assert cp.detach(a, [str(tmp_path), '--detach']) == 0
    line = next(l for l in capsys.readouterr().out.split('\n') if l.startswith('wait with:'))
    assert line.startswith('wait with: python3 %s %s --wait' % (os.path.abspath(cp.__file__), tmp_path))


def test_detach_refuses_at_once_naming_the_driver_that_holds_the_carve(env):
    # oaiq-084: a foreground `--stop-after prose` run kept the lock for 10 min after the harness
    # backgrounded it; the later --detach "started", its unit exited 3, and an hour went on stale logs
    assert run(env, *ARGS, '--stop-after', 'config').returncode == 0
    sys.path.insert(0, ROOT)
    from p2mlib import runlock
    key = runlock.dir_key('pipeline', str(env.dir))
    holder = subprocess.Popen([sys.executable, '-c', textwrap.dedent('''
        import sys, time
        sys.path.insert(0, %r)
        from p2mlib import runlock
        runlock.hold(%r, 'holder'); print('held', flush=True); time.sleep(60)''' % (ROOT, key)),
        '--stop-after', 'prose'], stdout=subprocess.PIPE, text=True, env=dict(os.environ))
    try:
        assert holder.stdout.readline().strip() == 'held'
        r = run(env, '--detach')
        assert r.returncode == 3, r.stdout + r.stderr
        assert 'pid %d' % holder.pid in r.stderr and '--stop-after prose' in r.stderr
        assert 'run' not in (env.dir / 'logs' / 'driver.log').read_text() if (env.dir / 'logs' / 'driver.log').exists() else True
    finally:
        holder.kill()


def test_once_built_a_port_rule_change_keeps_the_port_until_redo_port(env):
    # 2026-12-23: a new port rule re-ported a built carve at its next --upgrade; a patch no longer matched and
    # 3,589 modules rebuilt (oaiq-098: two 11-hour rebuilds, the second only to pick up a planner fix)
    def rule(text):
        _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + text)
        env.log.write_text('')
    (env.tmp / 'patches.json').write_text('[]')
    assert run(env, *ARGS, '--patches', str(env.tmp / 'patches.json'), '--stop-after', 'build').returncode == 0
    rule('\n# a new rewrite\n')
    r = run(env, '--upgrade', '--stop-after', 'build')
    assert r.returncode == 0 and not _ported(env), r.stdout + r.stderr
    assert ('carve_prep', 'filter-patches') not in tools_called(env)
    assert 'the port is built' in r.stdout and '--redo port' in r.stdout, r.stdout
    # a changed compat file is a port rule too
    _commit(env, 'lean/compat_4_34.lean', '-- compat v2\n')
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'build')
    assert r.returncode == 0 and not _ported(env), r.stdout + r.stderr
    # deliberately: the new rules
    r = run(env, '--redo', 'port', '--stop-after', 'build')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_before_the_build_is_done_a_port_rule_change_re_ports(env):
    # while drift is still being repaired the new rules are wanted
    assert run(env, *ARGS, '--stop-after', 'port').returncode == 0
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_once_publishing_started_a_port_rule_change_keeps_the_port_and_says_so(env):
    # live items freeze their text: a carve that has started publishing never re-ports by itself
    assert run(env, *ARGS, '--publish').returncode == 0
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not _ported(env) and 'publishing has started' in r.stdout and '--redo port' in r.stdout
    # the same once split_run has a run state (a --go run outside the pipeline)
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['steps'].pop('publish', None)
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    (env.dir / 'publish').mkdir(exist_ok=True)
    (env.dir / 'publish' / 'run_state.json').write_text('{}')
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# another\n')
    env.log.write_text('')
    r = run(env, '--upgrade')
    assert r.returncode == 0 and not _ported(env), r.stdout + r.stderr


def test_closure_follows_module_system_imports(tmp_path):
    # `public import`, `meta import` and `import all M` are imports too (leantext.import_names)
    lean = tmp_path / 'lean' / 'OAI' / 'Pre'
    lean.mkdir(parents=True)
    (lean / 'Main.lean').write_text('module\npublic import OAI.Pre.A\nmeta import OAI.Pre.B\nimport all OAI.Pre.C\n')
    for m in 'ABC':
        (lean / (m + '.lean')).write_text('module\n')
    (lean / 'Other.lean').write_text('')
    assert CP.outside_closure(str(tmp_path / 'lean'), 'OAI.Pre.Main') == (1, 4)


# ---------------------------------------------------------------- overlap mode (2026-10-29)
# dbenbenn: "a slow proof really shouldn't need to block submitting definition bundles". Bundles and
# statements are measured, calibrated and checked first and published from a background publisher
# while the pieces are measured (oaiq-081: 194 bundles and 696 statements fine after ~1.5 h of
# measuring, then ~4 h more of pieces, five of them slow, before anything could publish).

MEASURE_HOOK = textwrap.dedent('''
    _kinds = sys.argv[sys.argv.index('--kinds') + 1].split(',') if '--kinds' in sys.argv else ['bundle', 'statement', 'piece']
    _i = open(os.environ['STUB_LOG']).read().count('"tool": "carve_measure"') - 1
    _seq = json.loads(os.environ.get('STUB_TIMES_SEQ', '[]'))
    _tp = os.path.join(os.getcwd(), 'carve_work', 'times.json')
    _t = json.load(open(_tp)) if os.path.exists(_tp) else {}
    # an entry the pipeline dropped to have it re-measured comes back as first measured, unless _seq says otherwise
    _op = os.path.join(os.getcwd(), 'carve_work', 'times.orig.json')
    _o = json.load(open(_op)) if os.path.exists(_op) else {}
    _t.update({k: v for k, v in _o.items() if k not in _t and k.split(':')[0] in _kinds})
    if _i < len(_seq):
        _t.update({k: v for k, v in _seq[_i].items() if k.split(':')[0] in _kinds})
    json.dump(_t, open(_tp, 'w'))
    if os.environ.get('STUB_MEASURE_FAIL') in _kinds:
        print('piece FAIL'); sys.exit(1)
''')


def _overlap_carve(env, monkeypatch, pieces=None, bundles=None, stimes=None, seq=()):
    """A carve whose plan has bundles B0..., statements and pieces P0...; times all fine unless given."""
    work = env.dir / 'carve_work'
    work.mkdir(parents=True, exist_ok=True)
    pieces = pieces or {'P0': (10, 30), 'P1': (40, 30)}            # name: (planned cost, measured s)
    bundles = bundles or {'B0': (55, 20), 'B1': (55, 20)}
    plan = {'bundles': [{'name': n, 'cost': c, 'nodes': ['d_' + n, 'e_' + n], 'imports': []} for n, (c, _) in bundles.items()],
            'stubs': {n: {'bundles': ['B0']} for n in pieces},
            'pieces': {n: {'cost': c, 'keep': [n, 'lemma_' + n], 'bundles': ['B0'], 'imports': []}
                       for n, (c, _) in pieces.items()},
            'external': []}
    (work / 'plan.json').write_text(json.dumps(plan))
    t = {'bundle:' + n: _t(s) for n, (_, s) in bundles.items()}
    t.update({'statement:' + n: _t((stimes or {}).get(n, 5)) for n in pieces})
    t.update({'piece:' + n: _t(s) for n, (_, s) in pieces.items()})
    (work / 'times.json').write_text(json.dumps(t))
    (work / 'times.orig.json').write_text(json.dumps(t))
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', MEASURE_HOOK)
    monkeypatch.setenv('STUB_TIMES_SEQ', json.dumps(list(seq)))
    return plan


def _raw(env):
    return env.log.read_text().splitlines()


def _index(lines, pred):
    return next(i for i, l in enumerate(lines) if pred(l))


def test_a_new_carve_is_in_overlap_mode_and_an_old_one_stays_classic(env):
    assert run(env, *ARGS_NEW, '--stop-after', 'config').returncode == 0
    assert json.load(open(env.dir / 'pipeline.json'))['overlap'] is True
    listing = run(env, '--list').stdout.split()
    assert 'measure_pieces' in listing and 'publish_early' in listing
    # a pipeline.json from before (no key): classic, also after --upgrade
    p = json.load(open(env.dir / 'pipeline.json'))
    del p['overlap']
    (env.dir / 'pipeline.json').write_text(json.dumps(p))
    assert 'measure_pieces' not in run(env, '--list').stdout.split()
    r = run(env, '--upgrade', '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stderr
    measure = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure']
    assert measure and all('--kinds' not in a for a in measure)


def test_overlap_measures_and_checks_bundles_and_statements_before_the_pieces(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    r = run(env, *ARGS_NEW)
    assert r.returncode == 0, r.stdout + r.stderr
    seq = [(c['tool'], c['argv']) for c in calls(env)]
    i = seq.index(('carve_measure', ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'bundle,statement']))
    j = seq.index(('carve_measure', ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'piece']))
    tail = [(t, a[0]) for t, a in seq[i:]]
    assert tail[:6] == [('carve_measure', 'config.json'), ('carve_prep', 'publish-prep'), ('carve_prep', 'prose-template'),
                        ('carve_prep', 'check-text'), ('split_run', 'publish/run_early.json'), ('carve_measure', 'config.json')]
    assert seq[i + 3][1][-2:] == ['--kinds', 'bundle,statement']           # check-text: no explanations yet
    after = [(t, a) for t, a in seq[j + 1:]]
    assert [x[0] for x in after] == ['carve_prep', 'carve_prep', 'carve_prep', 'split_run']
    assert after[0][1][0] == 'publish-prep' and after[0][1][-1] == '--sync'
    assert after[2][1][0] == 'check-text' and after[2][1][-2:] == ['--kinds', 'piece']   # prose checked before
    assert after[3][1] == ['publish/run.json']                                # the full dry run
    # without --publish nothing is published, and nothing started in the background
    assert not any(l.startswith('systemd-run') for l in _raw(env))
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'publish_early' not in st['steps'] and 'auto_config' not in st
    assert 'pieces fit' in (env.dir / 'logs' / 'calibrate.log').read_text()


def test_with_publish_bundles_and_statements_go_in_the_background_before_the_pieces_are_measured(env, monkeypatch):
    plan = _overlap_carve(env, monkeypatch)
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    lines = _raw(env)
    i_bg = _index(lines, lambda l: l.startswith('systemd-run'))
    i_pieces = _index(lines, lambda l: '"--kinds", "piece"' in l)
    i_final = _index(lines, lambda l: '"tool": "split_run"' in l and '"--go"' in l)
    assert i_bg < i_pieces < i_final
    bg = lines[i_bg]
    assert '--unit=carve-pub-' in bg and 'split_run.py publish/run_early.json --go' in bg
    assert json.loads(lines[i_final])['argv'] == ['publish/run.json', '--go']
    # what goes out is frozen first: a later re-plan keeps every bundle and statement
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['frozen']['bundles'] == ['B0', 'B1'] and cfg['frozen']['plan'] == str(env.dir / 'published' / 'plan.json')
    assert set(cfg['forced']) >= {'P0', 'P1'} and set(cfg['template_forced']) == {'P0', 'P1'}
    assert json.load(open(env.dir / 'published' / 'plan.json')) == plan
    # the pieces are released for exactly this plan
    import hashlib
    rel = json.load(open(env.dir / 'publish' / 'release.json'))
    assert rel['pieces'] == 'all'
    assert rel['plan_sha'] == hashlib.sha1((env.dir / 'publish' / 'plan.json').read_bytes()).hexdigest()
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['publisher']['unit'].startswith('carve-pub-') and st['steps']['publish_early']['status'] == 'done'


# ---------------------------------------------------------------- streaming bundles and statements (2026-11-07)
# dbenbenn: "streaming bundles is a good idea, as we could catch problems earlier ... At worst, frozen just
# means we have to use a different name". q153's re-carve measured 1,699 bundles and 2,893 statements for
# ~6 h before sending one.

def _stream_lines(r):
    return [l for l in r.stdout.splitlines() if l.startswith('== measure: ')]


def test_with_publish_bundles_and_statements_stream_to_the_publisher_as_they_are_measured(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = [(c['tool'], c['argv']) for c in calls(env)]
    i = next(k for k, (t, a) in enumerate(seq) if t == 'carve_measure')
    # proofs stream too, each behind its statement (dbenbenn 2026-11-07)
    assert seq[i][1][:6] == ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'bundle,statement,piece']
    assert sorted(seq[i][1][7].split(',')) == ['bundle:B0', 'bundle:B1', 'piece:P0', 'piece:P1',
                                               'statement:P0', 'statement:P1']
    # the gates that read only the generated files run once the sample is measured, then the closing measure
    assert [(t, a[0]) for t, a in seq[i + 1:i + 5]] == [('carve_prep', 'publish-prep'), ('carve_prep', 'prose-template'),
                                                        ('carve_prep', 'check-text'), ('carve_measure', 'config.json')]
    assert seq[i + 4][1] == ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'bundle,statement']
    lines = _raw(env)
    i_bg = _index(lines, lambda l: l.startswith('systemd-run'))
    i_close = _index(lines, lambda l: '"tool": "carve_measure"' in l and '"--only"' not in l)
    assert i_bg < i_close and 'split_run.py publish/run_stream.json --go' in lines[i_bg]
    assert 'released 4 bundle(s)/statement(s) (4 in all; a streaming publisher was started)' in r.stdout
    assert 'released 2 piece(s) (2 in all; ' in r.stdout
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['frozen']['bundles'] == ['B0', 'B1'] and set(cfg['template_forced']) == {'P0', 'P1'}
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['streamed_stubs'] == ['P0', 'P1'] and st['publishing_started']
    rel = json.load(open(env.dir / 'publish' / 'release.json'))
    assert rel['items'] == 'all' and rel['pieces'] == 'all' and not rel['open']


def test_check_text_runs_beside_the_measure_and_a_failure_releases_nothing(env, monkeypatch):
    # q153: check_text took 22 min over 4,592 items before the first release; it now runs in the background
    _overlap_carve(env, monkeypatch)
    monkeypatch.setenv('STUB_FAIL', 'carve_prep check-text')
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 1 and "step 'check_text'" in r.stderr, r.stdout + r.stderr
    assert any('check_text failed' in l for l in _stream_lines(r)), r.stdout
    assert not any(l.startswith('systemd-run') for l in _raw(env))
    assert not (env.dir / 'publish' / 'release.json').exists()
    assert 'beside the streaming measure' in (env.dir / 'logs' / 'check_text.log').read_text()


def test_pieces_measured_while_check_text_runs_go_once_it_passes(env, monkeypatch):
    # q153 (2026-11-07): only the batch measured when check_text passed released its pieces; those of the 25
    # batches before waited for the end of measure
    _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--stop-after', 'config').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, stream_batch=1)))
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', MEASURE_HOOK + "\nimport time; time.sleep(1)\n")
    monkeypatch.setenv('STUB_HOOK_carve_prep_check_text', "import time; time.sleep(4.5)")
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    batch = [l for l in _stream_lines(r) if 'batch 6/6' in l]
    assert batch and 'released 2 piece(s)' in batch[0], r.stdout

def test_a_slow_bundle_stays_back_with_its_importers_while_the_rest_streams(env, monkeypatch):
    plan = _overlap_carve(env, monkeypatch, bundles={'B0': (55, 20), 'B1': (55, 200)})
    plan['stubs']['P1'] = {'bundles': ['B1']}
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    rel = json.load(open(env.dir / 'publish' / 'release.json'))
    assert rel['items'] == ['bundle:B0', 'statement:P0'] and rel['open']
    # only what went is frozen: calibrate may split B1 alone, and its importer P1 with it
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['frozen']['bundles'] == ['B0'] and set(cfg['template_forced']) == {'P0'}
    pub = json.load(open(env.dir / 'published' / 'plan.json'))
    assert [b['name'] for b in pub['bundles']] == ['B0'] and list(pub['stubs']) == ['P0']
    from p2mlib import carvepipeline as CPL
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['publisher']['gated'] is True
    assert CPL.released_lib_files(str(env.dir)) == {'Def_B0.lean', 'Thm_P0.lean'}


def test_a_systematic_overrun_streams_nothing_so_calibrate_can_replan(env, monkeypatch):
    _overlap_carve(env, monkeypatch, bundles={'B%d' % k: (55, 200) for k in range(4)})
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert any('systematic' in l for l in _stream_lines(r)), r.stdout
    assert not any(l.startswith('systemd-run') for l in _raw(env))
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'auto_config' not in st and 'publishing_started' not in st


def test_a_bundle_importing_too_much_is_not_streamed(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    times = json.load(open(env.dir / 'carve_work' / 'times.orig.json'))
    times['bundle:B1'] = dict(times['bundle:B1'], closure_bytes=600e6)
    (env.dir / 'carve_work' / 'times.orig.json').write_text(json.dumps(times))
    (env.dir / 'carve_work' / 'times.json').write_text(json.dumps(times))
    assert run(env, *ARGS_NEW, '--stop-after', 'config').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, accept_heavy_imports=False)))   # on request only since 2026-12-31
    r = run(env, '--publish')
    assert r.returncode == 1 and "step 'calibrate'" in r.stderr and 'bundle:B1 (600 MB)' in r.stderr
    rel = json.load(open(env.dir / 'publish' / 'release.json'))
    assert 'bundle:B1' not in rel['items'] and 'bundle:B0' in rel['items']


def test_publish_early_freezes_only_the_plans_bundles_and_statements(env, monkeypatch):
    # oaiq-122: publish/out/lib kept the files of earlier plans (an automatic split's statements, old bundle
    # numbers: 227 beside 83 published); freezing them all made every later re-plan that reused one of those
    # names fail "published or being published changed", though none was ever posted
    _overlap_carve(env, monkeypatch)
    lib = env.dir / 'out' / 'lib'
    lib.mkdir(parents=True)
    for f in ('Def_B0.lean', 'Def_B1.lean', 'Thm_P0.lean', 'Thm_P1.lean', 'Def_B7.lean', 'Thm_Stale_lemma.lean'):
        (lib / f).write_text('-- ' + f + '\n')
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert sorted(os.listdir(env.dir / 'published' / 'lib')) == ['Def_B0.lean', 'Def_B1.lean', 'Thm_P0.lean', 'Thm_P1.lean']


def test_a_failing_piece_does_not_hold_back_the_bundles_and_statements(env, monkeypatch):
    # oaiq-081: rounds of piece compile errors (08:40: 6 pieces, nothing else) each held back everything
    _overlap_carve(env, monkeypatch)
    monkeypatch.setenv('STUB_MEASURE_FAIL', 'piece')
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 1 and "step 'measure_pieces' failed" in r.stderr
    assert any(l.startswith('systemd-run') for l in _raw(env))
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['steps']['publish_early']['status'] == 'done' and st['steps']['measure_pieces']['status'] == 'failed'


def test_forced_named_results_keep_their_written_prose_requirement(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    r = run(env, *ARGS_NEW, '--forced', 'P1', '--publish')
    assert r.returncode == 0, r.stderr
    cfg = json.load(open(env.dir / 'config.json'))
    assert cfg['template_forced'] == ['P0'] and set(cfg['forced']) >= {'P0', 'P1'}


def test_a_slow_piece_is_split_alone_without_a_replan(env, monkeypatch):
    # oaiq-081: HighQueryCorrect.marked 283 s against a plan of 40 s. dbenbenn 2026-11-06: the frozen global
    # re-plan this used to get (cost_factors) changed ~2,000 other pieces of q153; the piece is split alone
    # (carve.py split-piece), gen is not re-run, and only the split piece and its new statement are measured
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)}, seq=[{}] * 6 + [{'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert [x['new'] for x in st['piece_splits']['P0']] == [['lemma_P0']] and st['auto_split']['P0']['secs'] == 192
    assert 'cost_factors' not in st['auto_config'] and not st.get('piece_replans')
    assert 'lemma_P0' in st['auto_config']['forced'] and 'lemma_P0' in st['auto_config']['template_forced']
    seq = tools_called(env)
    assert seq.count(('carve', 'plan')) == 1 and seq.count(('carve', 'gen')) == 1 and seq.count(('carve', 'split-piece')) == 1
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [['split-piece', 'config.json', 'P0=4', '--skip-unsplittable']]           # 192 s against a 55 s budget
    i = seq.index(('carve', 'split-piece'))
    assert seq[i + 1:i + 3] == [('carve_prep', 'name-check'), ('carve', 'order')]   # from names on, gen kept
    assert 'split-piece' in (env.dir / 'logs' / 'calibrate.log').read_text()
    # a resumed config keeps the new statement forced (pipeline_state.json auto_config)
    assert run(env, '--redo', 'config', '--stop-after', 'config').returncode == 0
    assert 'lemma_P0' in json.load(open(env.dir / 'config.json'))['forced']


def test_a_bundle_importing_too_much_stops_before_publishing(env, monkeypatch):
    # q153 (2026-11-06): proofs and bundles importing more than ~150 MB ran out of memory on the verifier
    _overlap_carve(env, monkeypatch)
    times = json.load(open(env.dir / 'carve_work' / 'times.orig.json'))
    times['bundle:B1'] = dict(times['bundle:B1'], closure_bytes=600e6)
    (env.dir / 'carve_work' / 'times.orig.json').write_text(json.dumps(times))
    (env.dir / 'carve_work' / 'times.json').write_text(json.dumps(times))
    # a gate only on request since 2026-12-31: the verifier caches compiled bundles, and the outcome log shows no limit
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--stop-after', 'config').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, accept_heavy_imports=False)))
    r = run(env, '--publish')
    assert r.returncode == 1 and "step 'calibrate'" in r.stderr and 'bundle:B1 (600 MB)' in r.stderr
    assert 'chunker' in r.stderr and not any(l.startswith('systemd-run') for l in _raw(env))
    (env.dir / 'pipeline.json').write_text(json.dumps(p))
    r = run(env, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr


def test_by_default_neither_closure_limit_stops_a_carve(env, monkeypatch):
    # dbenbenn 2026-12-31: clean at 14,694-35,873 s and to 3.14 GB in the outcome log; cold timeouts are resent
    _deep_carve(env, monkeypatch)
    r = run(env, '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr


def test_split_piece_by_hand_splits_before_the_run_resumes(env, monkeypatch):
    # q153: four pieces failed on the verifier with the cause cut off (verdicts `hidden`); a person splits them
    _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--publish').returncode == 0
    env.log.write_text('')
    r = run(env, '--split-piece', 'P0=3', '--split-piece', 'P1', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [['split-piece', 'config.json', 'P0=3,P1=2', '--skip-unsplittable']]
    seq = tools_called(env)
    assert ('carve', 'plan') not in seq and ('carve', 'gen') not in seq
    assert seq[seq.index(('carve', 'split-piece')) + 1] == ('carve_prep', 'name-check')
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert set(st['piece_splits']) == {'P0', 'P1'} and 'by hand' in st['piece_splits']['P0'][0]['why']
    assert {'lemma_P0', 'lemma_P1'} <= set(json.load(open(env.dir / 'published' / 'plan.json'))['stubs'])


def test_a_slow_piece_is_measured_again_before_its_automatic_split(env, monkeypatch):
    # q138 (2026-10-31): computeLDL_14_3_2 measured 1595 s of CPU while the machine thrashed (swap full,
    # network down); alone it compiles in 2 s, siblings 5-9 s. A slow piece is measured once more first, and
    # split only if it is still slow
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)},
                   seq=[{}, {}, {}, {'piece:P0': _t(3)}])
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['remeasured'] == {'P0': 192} and not st.get('piece_splits')
    seq = tools_called(env)
    assert ('carve', 'split-piece') not in seq and [t[0] for t in seq].count('carve_measure') == 5
    assert 'measuring piece:P0 again' in (env.dir / 'logs' / 'calibrate.log').read_text()


def test_promote_private_true_survives_the_automatic_split():
    # q152: `promote_private: true` (every private theorem) is not a list to merge the slow piece's into
    assert CP.merged_promote_private(True, ['_private.M.0.x']) is True
    assert CP.merged_promote_private(['b'], ['a', 'b']) == ['a', 'b']
    assert CP.merged_promote_private(None, ['a']) == ['a']


def test_a_piece_the_verifier_timed_out_on_is_split_alone_once_per_stop(env, monkeypatch):
    # verdicts.decide puts a piece in state `split` after own verifier timeouts; it is halved alone, and not
    # again while its file is no longer the text that stopped (split_run sends the new text by itself)
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 30), 'P1': (40, 30), 'P2': (40, 30)})
    _run_state(env, {'piece:P1': 'live', 'piece:P2': 'split'})
    st = json.load(open(env.dir / 'publish' / 'run_state.json'))
    st['piece:P2']['sha'] = 'the-stopped-text'
    (env.dir / 'publish' / 'run_state.json').write_text(json.dumps(st))
    _gen_writes(monkeypatch, solutions__Sol_P2='the new text')
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [], 'the file changed since it stopped: not split again'
    # the stopped text is still the file: split, halved
    import hashlib
    st['piece:P2']['sha'] = hashlib.sha1(b'the new text').hexdigest()
    (env.dir / 'publish' / 'run_state.json').write_text(json.dumps(st))
    env.log.write_text('')
    r = run(env, '--redo', 'calibrate_pieces', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [['split-piece', 'config.json', 'P2=2', '--skip-unsplittable']]
    assert json.load(open(env.dir / 'pipeline_state.json'))['piece_splits']['P2'][0]['new'] == ['lemma_P2']


def test_a_piece_still_slow_after_its_automatic_split_stops_for_a_person(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)},
                   seq=[{}] * 6 + [{'piece:P0': _t(180), 'piece:lemma_P0': _t(5)}])
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 1
    assert "step 'calibrate_pieces'" in r.stderr and 'still over after an automatic split' in r.stderr
    assert 'accept_over' in r.stderr and '--split-piece' in r.stderr
    # the slow piece holds back only itself (q129): the others are released
    assert json.load(open(env.dir / 'publish' / 'release.json'))['pieces'] == ['piece:P1', 'piece:lemma_P0']
    assert tools_called(env).count(('carve', 'split-piece')) == 1 and tools_called(env).count(('carve', 'plan')) == 1


def test_a_slow_piece_whose_statement_is_the_cost_is_not_split(env, monkeypatch):
    # oaiq-075: 316 s of 328 in .olean serialization of the statement's type (`sorry` just as slow):
    # forcing lemmas cannot help, so no automatic split; the statement itself fits (80 s), so it is live
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 150), 'P1': (40, 30)}, stimes={'P0': 80})
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 1, r.stdout + r.stderr
    assert "step 'calibrate_pieces'" in r.stderr and 'the type is the cost' in r.stderr
    assert 'theorem _root_.solution' in r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert not st['auto_config'].get('cost_factors') and st['steps']['publish_early']['status'] == 'done'
    assert tools_called(env).count(('carve', 'plan')) == 1


def test_a_lone_slow_piece_before_anything_is_published_is_split_alone_too(env, monkeypatch):
    # it used to stop ("re-planning does not shrink a piece"); a split of the piece alone does
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)},
                   seq=[{}, {}, {}, {}, {'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    r = run(env, *ARGS_NEW)
    assert r.returncode == 0, r.stdout + r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['piece_splits']['P0'][0]['new'] == ['lemma_P0'] and not st.get('publishing_started')
    assert tools_called(env).count(('carve', 'plan')) == 1


def test_one_late_slow_bundle_is_split_alone_and_only_what_imports_it_is_regenerated(env, monkeypatch):
    # dbenbenn 2026-10-29: oaiq-081's first calibrate re-planned all 194 bundles for three slow ones;
    # split just the slow bundle (carve.py split --only), keep every other bundle (and its time), and
    # regenerate and re-measure: gen rewrites the files, measure re-runs only changed text
    bundles = {'B%d' % i: (55, 20) for i in range(12)}
    bundles['B10'] = (55, 150)
    _overlap_carve(env, monkeypatch, bundles=bundles, seq=[{}, {'bundle:B10': _t(40), 'bundle:B12': _t(30)}])
    r = run(env, *ARGS_NEW, '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split']
    assert len(split) == 1
    a = split[0]
    assert a[a.index('--only') + 1] == 'B10' and a[a.index('--limit') + 1] == '55'
    assert a[2] == str(env.dir / 'carve_work' / 'times.json')
    seq = tools_called(env)
    assert seq.count(('carve', 'plan')) == 1 and seq.count(('carve', 'gen')) == 2
    after_split = seq[seq.index(('carve', 'split')) + 1:]
    assert after_split[:4] == [('carve', 'gen'), ('carve_prep', 'name-check'), ('carve', 'order'), ('carve_measure', 'config.json')]
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['bundle_splits'] == 1 and st.get('replans', 0) == 0
    times = json.load(open(env.dir / 'carve_work' / 'times.json'))
    assert all(times['bundle:B%d' % i] == _t(20) for i in range(10))     # no other time was touched
    assert 'splitting B10 alone' in (env.dir / 'logs' / 'calibrate.log').read_text()


PROFILE_HOOK = textwrap.dedent('''
    if '--profile' in sys.argv:
        _w = os.path.join(os.getcwd(), 'carve_work')
        _p = os.path.join(_w, 'profiles.json')
        _all = json.load(open(_p)) if os.path.exists(_p) else {}
        for _it in sys.argv[sys.argv.index('--profile') + 1].split(','):
            _all[_it] = {'kind': 'serialization', 'message': 'serialization-bound: `.olean serialization` 91 s of 92 s '
                         '(its one declaration: OAI.KL.bottInterKernelFirst_surjective); name the large sides '
                         'with `abbrev`s', 'key': None}
        json.dump(_all, open(_p, 'w'))
        sys.exit(0)
''')


def _profiled(env):
    return [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure' and '--profile' in c['argv']]


def test_a_slow_bundle_of_one_declaration_is_profiled_not_split(env, monkeypatch):
    # oaiq-124: calibrate split OAIQ124K032 until it was one 7-line theorem, still 92 s (limit 88):
    # `.olean serialization` 91 s. A bundle of one declaration cannot be split: profile it once, and stop
    # with the diagnosis naming the declaration
    plan = _overlap_carve(env, monkeypatch, bundles={'B0': (55, 20), 'B1': (55, 20), 'K032': (55, 92)})
    plan['bundles'][2]['nodes'] = ['OAI.KL.bottInterKernelFirst_surjective']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', PROFILE_HOOK + MEASURE_HOOK)
    r = run(env, *ARGS_NEW, '--stop-after', 'calibrate')
    assert r.returncode == 1
    assert 'splitting cannot shrink' in r.stderr and 'K032 (92 s): serialization-bound' in r.stderr
    assert 'bottInterKernelFirst_surjective' in r.stderr and 'accept_over' in r.stderr
    assert _profiled(env) == [['config.json', '--profile', 'bundle:K032']]
    assert ('carve', 'split') not in tools_called(env) and tools_called(env).count(('carve', 'plan')) == 1
    assert 'cannot shrink: K032' in (env.dir / 'logs' / 'calibrate.log').read_text()
    # a resume reuses the recorded profile of the same text instead of compiling again
    times = json.load(open(env.dir / 'carve_work' / 'times.json'))
    times['bundle:K032']['key'] = 'k1'
    (env.dir / 'carve_work' / 'times.json').write_text(json.dumps(times))
    prof = json.load(open(env.dir / 'carve_work' / 'profiles.json'))
    prof['bundle:K032']['key'] = 'k1'
    (env.dir / 'carve_work' / 'profiles.json').write_text(json.dumps(prof))
    r = run(env, '--stop-after', 'calibrate')
    assert r.returncode == 1 and 'serialization-bound' in r.stderr and len(_profiled(env)) == 1


def test_a_split_that_returns_the_bundle_unchanged_profiles_it_instead_of_another_round(env, monkeypatch):
    # oaiq-124: "34 bundles -> 34": `carve.py split --only` returned the slow bundle as it was; the next
    # rounds cannot do better. Other slow bundles are still split first; the unshrinkable one is profiled
    # once only it is left
    _overlap_carve(env, monkeypatch, bundles={'B%d' % i: (55, 20) for i in range(10)} | {'B10': (55, 150)},
                   seq=[{}, {'bundle:B10': _t(140)}])
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', PROFILE_HOOK + MEASURE_HOOK)
    r = run(env, *ARGS_NEW, '--stop-after', 'calibrate')
    assert r.returncode == 1, r.stdout + r.stderr
    assert tools_called(env).count(('carve', 'split')) == 1          # the stub split returned it unchanged
    assert _profiled(env) == [['config.json', '--profile', 'bundle:B10']]
    assert "step 'calibrate'" in r.stderr and 'B10 (140 s): serialization-bound' in r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['bundle_splits'] == 1 and st['bundle_split_nodes'] == {'B10': ['d_B10', 'e_B10']}


def test_a_split_that_crashed_is_not_taken_for_one_that_returned_the_bundle_unchanged(env, monkeypatch):
    # q249: `carve.py split --only OAIQ249SI006` raised (an import cycle) after calibrate had recorded the
    # bundle's declarations; once the bug was fixed, the resume called 006 unshrinkable and never split it
    _overlap_carve(env, monkeypatch, bundles={'B%d' % i: (55, 20) for i in range(10)} | {'B10': (55, 150)},
                   seq=[{}, {'bundle:B10': _t(140)}])
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', PROFILE_HOOK + MEASURE_HOOK)
    monkeypatch.setenv('STUB_HOOK_carve_split', 'sys.exit(1)')
    r = run(env, *ARGS_NEW, '--stop-after', 'calibrate')
    assert r.returncode == 1 and tools_called(env).count(('carve', 'split')) == 1
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert not st.get('bundle_split_nodes') and not st.get('bundle_splits')
    assert _profiled(env) == []


def test_a_classic_carve_whose_only_slow_bundle_is_one_declaration_stops_without_replanning(env, monkeypatch):
    _calibration_setup(env, monkeypatch, None)
    plan = _plan({'B0': 55, 'B1': 55})
    plan['bundles'][1]['nodes'] = ['OAI.P.ratAdd_comp']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    hook = env.repo / 'prove2me' / 'scripts' / 'carve_measure.py'
    hook.write_text(CALIBRATING_MEASURE.replace('import json, os, sys\n', 'import json, os, sys\n' + PROFILE_HOOK, 1))
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', 'profiling measure stub')
    r = run(env, *ARGS, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}))
    assert r.returncode == 1 and 'B1 (128 s)' in r.stderr and 'serialization-bound' in r.stderr
    assert 'replans' not in json.load(open(env.dir / 'pipeline_state.json'))
    assert tools_called(env).count(('carve', 'plan')) == 1


def test_many_uniformly_slow_bundles_before_publishing_replan_globally_as_before(env, monkeypatch):
    # Batch 3 (2026-10-25): QuarticPowerFree / KirchbergRordam, every bundle 85-128 s against 55 s
    bundles = {'B%d' % i: (55, 100 + i) for i in range(6)}
    _overlap_carve(env, monkeypatch, bundles=bundles, seq=[{}, {'bundle:B%d' % i: _t(40) for i in range(6)}])
    r = run(env, *ARGS_NEW, '--config-set', json.dumps({'time_scale': 1.2, 'budget': 55}), '--stop-after', 'calibrate')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert seq.count(('carve', 'plan')) == 2 and ('carve', 'split') not in seq
    assert json.load(open(env.dir / 'config.json'))['time_scale'] == round(1.2 * 105 / 55, 1)
    assert json.load(open(env.dir / 'pipeline_state.json'))['replans'] == 1


def test_once_published_even_a_systematic_bundle_overrun_is_split_locally(env, monkeypatch):
    bundles = {'B%d' % i: (55, 100 + i) for i in range(6)}
    _overlap_carve(env, monkeypatch, bundles=bundles)
    # an extension of a published carve: its frozen bundles are someone's already
    r = run(env, *ARGS_NEW, '--config-set', json.dumps({'frozen': {'bundles': ['OLD0'], 'plan': 'x.json'}}),
            '--stop-after', 'calibrate')
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split']
    assert split and split[0][split[0].index('--only') + 1] == 'B0,B1,B2,B3,B4,B5'
    assert tools_called(env).count(('carve', 'plan')) == 1


def test_a_change_to_a_published_statement_stops_at_gen(env, monkeypatch):
    # a carve patch meant for a piece that also rewrites a published stub: caught before measuring
    (env.dir / 'out' / 'lib').mkdir(parents=True)
    (env.dir / 'out' / 'lib' / 'Thm_P0.lean').write_text('theorem P0 : True := by sorry\n')
    _overlap_carve(env, monkeypatch)
    monkeypatch.setenv('STUB_HOOK_carve_gen', textwrap.dedent('''
        if open(os.environ['STUB_LOG']).read().count('"gen"') > 1:
            open(os.path.join(os.getcwd(), 'out', 'lib', 'Thm_P0.lean'), 'w').write('theorem P0 : False := by sorry\\n')
    '''))
    assert run(env, *ARGS_NEW, '--publish').returncode == 0
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 1 and "step 'gen'" in r.stderr and 'Thm_P0.lean' in r.stderr and 'frozen' in r.stderr
    assert (env.dir / 'published' / 'lib' / 'Thm_P0.lean').read_text() == 'theorem P0 : True := by sorry\n'


def test_publish_waits_for_the_background_publisher(env, tmp_path):
    sys.path.insert(0, ROOT)
    from p2mlib import carvepipeline as C
    p = C.Pipeline(str(env.dir), {'overlap': True}, str(env.repo), ws=str(env.ws))
    states = iter([True, True, True, False, False])
    p.publisher_running = lambda: next(states)
    slept = []
    C.time.sleep, real = (lambda s: slept.append(s)), C.time.sleep
    try:
        p.join_publisher('the final publish', poll=7)
    finally:
        C.time.sleep = real
    assert slept == [7, 7]


def test_keep_port_takes_new_tools_without_re_porting_a_planned_carve(env):
    # oaiq-081 (2026-10-29): 1,586 items planned and mostly measured on an old snapshot; the skill's port
    # rules changed since, so `--upgrade` re-ran filter_patches, whose output changed, and that would have
    # re-ported, rebuilt and re-planned the whole carve. --keep-port keeps the port, on this and every
    # later resume (test_keep_port_survives_later_upgrades_until_an_explicit_redo_port)
    (env.tmp / 'patches.json').write_text('[]')
    assert run(env, *ARGS, '--patches', str(env.tmp / 'patches.json'), '--stop-after', 'measure').returncode == 0
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    env.log.write_text('')
    r = run(env, '--upgrade', '--keep-port', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not _ported(env) and ('carve_prep', 'filter-patches') not in tools_called(env)
    assert '--keep-port' in r.stdout and 'keep the port' in r.stdout
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'port rules' in st['steps']['port']['in'] and 'filter rules' in st['steps']['filter_patches']['in']
    r = run(env, '--stop-after', 'measure')                                # later resumes: still kept
    assert r.returncode == 0 and not _ported(env) and 'stale' not in r.stdout


def test_a_classic_carve_switched_to_overlap_keeps_its_plan_and_measurements(env, monkeypatch):
    # the same carve: every item measured on the classic route, then "overlap": true in pipeline.json
    _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS, '--stop-after', 'measure').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    p['overlap'] = True
    (env.dir / 'pipeline.json').write_text(json.dumps(p))
    env.log.write_text('')
    r = run(env, '--upgrade', '--keep-port')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert ('carve', 'plan') not in seq and ('carve', 'gen') not in seq
    measures = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure']
    assert measures == [['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'piece']]   # the classic measure stands
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['steps']['calibrate_pieces']['status'] == 'done' and st.get('replans', 0) == 0


# ---------------------------------------------------------------- 2026-10-29: a rehearsal copy of oaiq-081
# (`cp -a` of the carve dir, its config still on the shared workspace) re-ported and rewrote 228 files of the
# live carve's Solutions/OAIQ081_SAT. The port folder now has an owner, publishing-started is a state fact,
# and --keep-port holds until an explicit --redo port.

def run_in(d, *extra):
    live = os.environ['P2M_SKILL_REPO'] + '/prove2me/scripts/carve_pipeline.py'
    return subprocess.run([sys.executable, live, str(d), *extra], capture_output=True, text=True)


def _folder(env):
    f = env.ws / 'Solutions' / 'F'
    return {p.name: p.read_bytes() for p in sorted(f.iterdir())}


OWNER = '.carve_owner.json'


def test_a_copied_carve_refuses_the_port_folder_of_its_original_and_writes_nothing(env):
    assert run(env, *ARGS).returncode == 0
    marker = json.load(open(env.ws / 'Solutions' / 'F' / OWNER))
    assert marker['carve'] == os.path.realpath(env.dir)
    copy = env.tmp / 'copy'
    shutil.copytree(env.dir, copy, symlinks=True)
    before = _folder(env)
    env.log.write_text('')
    for extra in (['--upgrade', '--redo', 'port'], ['--from', 'port'], []):
        r = run_in(copy, *extra)
        assert r.returncode != 0, r.stdout + r.stderr
        assert 'Solutions/F belongs to carve %s' % os.path.realpath(env.dir) in r.stderr and 'P2M_WORKSPACE' in r.stderr
        assert tools_called(env) == [] and _folder(env) == before
    # the owner goes on
    r = run(env, '--redo', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_a_legacy_folder_is_adopted_by_the_carve_whose_port_it_holds(env):
    # running carves have no owner file: the carve whose recorded port hash is the folder's adopts it,
    # a copy (its port log names the original carve) does not
    assert run(env, *ARGS).returncode == 0
    (env.ws / 'Solutions' / 'F' / OWNER).unlink()
    copy = env.tmp / 'copy'
    shutil.copytree(env.dir, copy, symlinks=True)
    env.log.write_text('')
    r = run_in(copy, '--redo', 'port')
    assert r.returncode != 0 and tools_called(env) == [], r.stdout + r.stderr
    assert not (env.ws / 'Solutions' / 'F' / OWNER).exists()
    r = run(env, '--redo', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr
    assert json.load(open(env.ws / 'Solutions' / 'F' / OWNER))['carve'] == os.path.realpath(env.dir)


def test_a_legacy_folder_that_changed_since_the_port_needs_claim_folder(env):
    assert run(env, *ARGS).returncode == 0
    (env.ws / 'Solutions' / 'F' / OWNER).unlink()
    (env.ws / 'Solutions' / 'F' / 'Pre_Main.lean').write_text('-- rewritten by someone\n')
    env.log.write_text('')
    r = run(env)
    assert r.returncode != 0 and '--claim-folder' in r.stderr and tools_called(env) == [], r.stdout + r.stderr
    r = run(env, '--claim-folder')
    assert r.returncode == 0, r.stdout + r.stderr
    assert json.load(open(env.ws / 'Solutions' / 'F' / OWNER))['carve'] == os.path.realpath(env.dir)


def test_a_moved_carve_keeps_its_folder(env):
    assert run(env, *ARGS).returncode == 0
    moved = env.tmp / 'moved'
    shutil.move(str(env.dir), str(moved))
    r = run_in(moved, '--redo', 'port')
    assert r.returncode == 0, r.stdout + r.stderr
    assert json.load(open(env.ws / 'Solutions' / 'F' / OWNER))['carve'] == os.path.realpath(moved)


def test_config_paths_into_another_carve_are_refused(env):
    # a copy's config.json still names the original's out/ and work/, which gen and measure write
    assert run(env, *ARGS).returncode == 0
    other = env.tmp / 'other'
    other.mkdir()
    (other / 'pipeline.json').write_text('{}')
    cfg = json.load(open(env.dir / 'config.json'))
    cfg['out'] = str(other / 'out')
    json.dump(cfg, open(env.dir / 'config.json', 'w'))
    env.log.write_text('')
    r = run(env, '--redo', 'gen')
    assert r.returncode != 0 and 'out' in r.stderr and str(other) in r.stderr and tools_called(env) == []


def test_a_frozen_replan_without_a_run_state_still_counts_as_publishing(env, monkeypatch):
    # a split (like a frozen re-plan) drops publish_early from the step records; with no
    # publish/run_state.json yet (no publisher had written one), a port-rule change was taken as safe to re-port
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)})
    monkeypatch.setenv('STUB_HOOK_carve_prep_name_check', textwrap.dedent('''
        if open(os.environ['STUB_LOG']).read().count('"name-check"') > 1:
            sys.exit(1)
    '''))
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 1 and "step 'names'" in r.stderr, r.stdout + r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'publish_early' not in st['steps'] and st['publishing_started'] and st['piece_splits']
    assert not (env.dir / 'publish' / 'run_state.json').exists()
    monkeypatch.delenv('STUB_HOOK_carve_prep_name_check')
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    env.log.write_text('')
    monkeypatch.setenv('STUB_TIMES_SEQ', json.dumps([{}, {'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}]))
    r = run(env, '--upgrade')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not _ported(env) and 'publishing has started' in r.stdout
    prep = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_prep' and c['argv'][0] == 'publish-prep']
    assert prep and all(a[-1] == '--sync' for a in prep)           # publish/ is synced, never rebuilt


def test_after_publishing_a_changed_patches_file_waits_for_an_explicit_redo(env):
    extra = _patches_setup(env)
    assert run(env, *ARGS, *extra, '--publish').returncode == 0
    (env.tmp / 'patches.json').write_text('[{"old": "a", "new": "b"}]')
    env.log.write_text('')
    r = run(env)
    assert r.returncode != 0 and '--redo filter_patches' in r.stderr and tools_called(env) == [], r.stdout + r.stderr
    (env.dir / 'port_patches.json').write_text('[{"old": "a", "new": "b"}]')    # what the redo writes
    r = run(env, '--redo', 'filter_patches', '--stop-after', 'config')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_keep_port_survives_later_upgrades_until_an_explicit_redo_port(env):
    (env.tmp / 'patches.json').write_text('[]')
    assert run(env, *ARGS, '--patches', str(env.tmp / 'patches.json'), '--stop-after', 'measure').returncode == 0
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a new rewrite\n')
    assert run(env, '--upgrade', '--keep-port', '--stop-after', 'measure').returncode == 0
    assert json.load(open(env.dir / 'pipeline_state.json'))['keep_port']
    # the next skill commits change carve_prep.py and the port rules again
    _commit(env, 'scripts/carve_prep.py', (env.repo / 'prove2me' / 'scripts' / 'carve_prep.py').read_text() + '\n# fix\n')
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# another rewrite\n')
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not _ported(env) and ('carve_prep', 'filter-patches') not in tools_called(env)
    assert 'stale' not in r.stdout and 'keep-port' in r.stdout
    # --redo port ends it: the port is redone now; before the build a later rule change re-ports by itself again
    r = run(env, '--redo', 'port', '--stop-after', 'port')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr
    assert 'keep_port' not in json.load(open(env.dir / 'pipeline_state.json'))
    _commit(env, 'p2mlib/oaiport.py', open(os.path.join(ROOT, 'p2mlib', 'oaiport.py')).read() + '\n# a third\n')
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['steps'].pop('build', None)                                         # not built yet
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'measure')
    assert r.returncode == 0 and _ported(env), r.stdout + r.stderr


def test_filter_patches_is_stale_only_when_its_own_code_changes(env):
    # filter_patches' rule inputs were all of carve_prep.py, which changes almost daily for other reasons
    stub = env.repo / 'prove2me' / 'scripts' / 'carve_prep.py'
    _commit(env, 'scripts/carve_prep.py', stub.read_text() + '\ndef filter_patches(p, t):\n    return p\n')
    extra = _patches_setup(env)
    assert run(env, *ARGS, *extra, '--stop-after', 'port').returncode == 0
    _commit(env, 'scripts/carve_prep.py', stub.read_text() + '\ndef publish_prep():\n    pass\n')
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'port')
    assert r.returncode == 0 and ('carve_prep', 'filter-patches') not in tools_called(env), r.stdout + r.stderr
    _commit(env, 'scripts/carve_prep.py', stub.read_text().replace('return p', 'return p[:1]'))
    env.log.write_text('')
    r = run(env, '--upgrade', '--stop-after', 'port')
    assert r.returncode == 0 and ('carve_prep', 'filter-patches') in tools_called(env), r.stdout + r.stderr


def test_publish_early_refuses_a_publish_dir_without_run_early(env, monkeypatch):
    # a classic publish_prep from a snapshot before overlap mode wrote no run_early.json: the background
    # publisher would die at once and the pieces' gate would never open early
    _overlap_carve(env, monkeypatch)
    monkeypatch.setenv('STUB_HOOK_carve_prep_publish_prep', "os.remove(os.path.join(sys.argv[2], 'publish', 'run_early.json'))")
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 1 and 'run_early.json' in r.stderr and '--redo publish_prep' in r.stderr, r.stdout + r.stderr
    assert not any(l.startswith('systemd-run') for l in _raw(env))
    assert 'auto_config' not in json.load(open(env.dir / 'pipeline_state.json'))


def test_a_legacy_folder_ported_but_not_yet_built_is_adopted_by_its_porter_only(env):
    assert run(env, *ARGS, '--stop-after', 'port').returncode == 0
    (env.ws / 'Solutions' / 'F' / OWNER).unlink()
    copy = env.tmp / 'copy'
    shutil.copytree(env.dir, copy, symlinks=True)
    assert run_in(copy).returncode != 0 and not (env.ws / 'Solutions' / 'F' / OWNER).exists()
    r = run(env, '--stop-after', 'build')
    assert r.returncode == 0, r.stdout + r.stderr
    assert json.load(open(env.ws / 'Solutions' / 'F' / OWNER))['carve'] == os.path.realpath(env.dir)


def test_a_config_on_another_workspace_is_refused(env):
    # a copy run with its own P2M_WORKSPACE whose config.json still reads (and measures in) the old one
    assert run(env, *ARGS).returncode == 0
    cfg = json.load(open(env.dir / 'config.json'))
    cfg['src'] = str(env.tmp / 'other_ws')
    json.dump(cfg, open(env.dir / 'config.json', 'w'))
    env.log.write_text('')
    r = run(env, '--redo', 'gen')
    assert r.returncode != 0 and 'src' in r.stderr and 'other_ws' in r.stderr and tools_called(env) == []
    cfg['src'] = str(env.ws)
    json.dump(cfg, open(env.dir / 'config.json', 'w'))
    assert run(env, '--redo', 'gen').returncode == 0


# ---- a re-run graph whose output changed re-plans (oaiq-123) -------------------------------------------

GRAPH_HOOK = ("w = json.load(open('config.json'))['work']; os.makedirs(w, exist_ok=True); "
              "open(os.path.join(w, 'decl_graph.jsonl'), 'w').write(os.environ.get('GRAPH_TEXT', 'g1'))")


def _graph_carve(env, monkeypatch):
    monkeypatch.setenv('STUB_HOOK_carve_graph', GRAPH_HOOK)
    _commit(env, 'lean/LeanInfo.lean', '-- v1\n')
    r = run(env, *ARGS, '--config-set', json.dumps({'work': str(env.tmp / 'work')}), '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr
    _commit(env, 'lean/LeanInfo.lean', '-- v2\n')
    env.log.write_text('')


def test_a_rerun_graph_with_new_output_reruns_extdefs_and_plan(env, monkeypatch):
    # oaiq-123: an --upgrade across a LeanInfo change re-ran `graph` (gen still to run), whose new edges
    # (830d195: a default-simp call depends on its module's earlier rfl simp lemmas) ran backwards across
    # the old plan's bundles; `plan` stayed done, and calibrate's bundle split died on an import cycle
    _graph_carve(env, monkeypatch)
    monkeypatch.setenv('GRAPH_TEXT', 'g2')
    r = run(env, '--upgrade', '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    assert seq.index(('carve', 'graph')) < seq.index(('carve_prep', 'ext-defs')) < seq.index(('carve', 'plan')), seq


def test_a_rerun_graph_with_the_same_output_keeps_the_plan(env, monkeypatch):
    _graph_carve(env, monkeypatch)
    r = run(env, '--upgrade', '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr
    assert tools_called(env) == [('carve', 'graph')], tools_called(env)


def test_a_plan_from_before_the_graph_hash_is_stale_when_graph_ran_after_it(env, monkeypatch):
    # oaiq-019's state: plan recorded no graph hash; graph re-ran (finished later than plan)
    _graph_carve(env, monkeypatch)
    st = json.load(open(env.dir / 'pipeline_state.json'))
    for s in ('extdefs', 'plan'):
        st['steps'][s].pop('in', None)
        st['steps'][s]['finished'] = '2026-10-26T19:03:20'
    st['steps']['graph']['finished'] = '2026-10-30T05:38:32'
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    r = run(env, '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr
    assert ('carve', 'plan') in tools_called(env), tools_called(env)


def with_monitor(env):
    """The synthetic skills repo with the monitor skill's section.py beside prove2me, as in the real one."""
    src = os.path.join(os.path.dirname(ROOT), 'monitor', 'section.py')
    if not os.path.isfile(src):
        pytest.skip('monitor skill not beside prove2me')
    (env.repo / 'monitor').mkdir()
    shutil.copy(src, env.repo / 'monitor' / 'section.py')
    git(env.repo, 'add', '-A')
    git(env.repo, 'commit', '-qm', 'monitor')


def carve_section(env):
    from p2mlib import carvemonitor
    f = os.path.join(os.environ['MONITOR_HOME'], 'sections', carvemonitor.section_id(str(env.dir)) + '.json')
    return json.load(open(f)) if os.path.exists(f) else None


def test_the_driver_keeps_a_monitor_section_and_marks_it_done(env):
    with_monitor(env)
    r = run(env, *ARGS)
    assert r.returncode == 0, r.stdout + r.stderr
    sec = carve_section(env)
    assert sec['state'] == 'done' and sec['alerts'] == []
    assert sec['note'] == 'all steps done; nothing published (run again with --publish)'
    assert sec['title'].endswith(': OAI.Pre.Main')
    steps = sec['phases'][0]
    assert steps['name'] == 'Steps' and steps['done'] == steps['total'] == 19 and steps['state'] == 'done'
    assert {p['label'] for p in sec['processes']} == {'driver', 'publisher', 'lean'}
    r = run(env, '--stop-after', 'dryrun')
    assert carve_section(env)['note'] == 'stopped after dryrun (--stop-after)'


def test_a_failed_step_marks_the_section_failed_with_the_reason(env, monkeypatch):
    with_monitor(env)
    monkeypatch.setenv('STUB_FAIL', 'carve plan')
    r = run(env, *ARGS)
    assert r.returncode == 1
    sec = carve_section(env)
    assert sec['state'] == 'failed' and sec['note'].startswith('stopped at plan: (exit 1): boom from carve')
    assert sec['alerts'] == [sec['note']]
    assert sec['phases'][0]['state'] == 'failed'


def test_without_the_monitor_skill_the_driver_runs_as_before(env):
    r = run(env, *ARGS)                    # the synthetic repo has no monitor/ directory
    assert r.returncode == 0, r.stdout + r.stderr
    assert carve_section(env) is None


# ---------------------------------------------------------------- gen's output is an input of what reads it
GEN_WRITES = textwrap.dedent('''
    for _f, _x in json.loads(os.environ.get('STUB_GEN_FILES', '{}')).items():
        _p = os.path.join(os.getcwd(), 'out', _f)
        os.makedirs(os.path.dirname(_p), exist_ok=True)
        open(_p, 'w').write(_x)
''')


def _gen_writes(monkeypatch, **files):
    monkeypatch.setenv('STUB_HOOK_carve_gen', GEN_WRITES)
    monkeypatch.setenv('STUB_GEN_FILES', json.dumps({k.replace('__', '/') + '.lean': v for k, v in files.items()}))


def test_a_rerun_gen_whose_pieces_changed_re_measures_and_re_syncs_them(env, monkeypatch):
    # q131 (2026-10-30): after a post-carve patch for two stopped pieces, `--redo gen --publish` rewrote out/,
    # but measure_pieces, calibrate_pieces and pieces_prep stayed done: publish/out kept the old text, and
    # split_run resent nothing ("exit 0")
    _overlap_carve(env, monkeypatch)
    _gen_writes(monkeypatch, lib__Def_B0='b0', solutions__Sol_P0='old')
    assert run(env, *ARGS_NEW, '--publish').returncode == 0
    _gen_writes(monkeypatch, lib__Def_B0='b0', solutions__Sol_P0='patched')
    env.log.write_text('')
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'stale: measure_pieces' in r.stdout
    measures = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure']
    # bundles and statements unchanged: only pieces, streamed in batches, then the full (cached) run
    assert all(a[a.index('--kinds') + 1] == 'piece' for a in measures)
    assert measures[-1] == ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'piece']
    seq = tools_called(env)
    i = seq.index(('carve_measure', 'config.json'))
    assert ('carve_prep', 'publish-prep') in seq[i:] and seq[-1] == ('split_run', 'publish/run.json')
    # a re-run gen that writes the same text re-runs nothing that reads it
    env.log.write_text('')
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'stale' not in r.stdout and ('carve_measure', 'config.json') not in tools_called(env)


def test_a_bundle_or_statement_changed_by_gen_is_measured_again(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    _gen_writes(monkeypatch, lib__Def_B0='b0', solutions__Sol_P0='p0')
    assert run(env, *ARGS_NEW).returncode == 0
    _gen_writes(monkeypatch, lib__Def_B0='b0 fixed', solutions__Sol_P0='p0')
    env.log.write_text('')
    r = run(env, '--redo', 'gen')
    assert r.returncode == 0, r.stdout + r.stderr
    measures = [c['argv'][-1] for c in calls(env) if c.get('tool') == 'carve_measure']
    assert measures == ['bundle,statement', 'piece']


def test_measure_repairs_do_not_make_measure_stale(env, monkeypatch):
    # carve_measure cuts a failing file in place (work/repairs.json): what it measured is what it recorded
    _overlap_carve(env, monkeypatch)
    _gen_writes(monkeypatch, lib__Def_B0='b0 bad', solutions__Sol_P0='p0')
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', MEASURE_HOOK + textwrap.dedent('''
        _p = os.path.join(os.getcwd(), 'out', 'lib', 'Def_B0.lean')
        if 'bundle' in _kinds:
            open(_p, 'w').write('b0')
    '''))
    assert run(env, *ARGS_NEW).returncode == 0
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0 and 'stale' not in r.stdout and tools_called(env) == [], r.stdout


def test_a_measure_from_before_the_gen_hash_is_stale_when_gen_ran_after_it(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW).returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    for s in ('measure', 'measure_pieces'):
        st['steps'][s].pop('in', None)
        st['steps'][s]['finished'] = '2026-10-26T19:03:20'
    st['steps']['gen']['finished'] = '2100-01-01T00:00:00'           # after everything (graph too)
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'stale: measure' in r.stdout and ('carve_measure', 'config.json') in tools_called(env)


def test_a_frozen_file_of_no_item_of_the_published_plan_may_change(env, monkeypatch):
    # oaiq-122 (2026-10-30): published/lib frozen before 54e5524 kept an earlier plan's never-posted statement
    # files; a re-plan that reused one of their names stopped at gen ("published or being published changed")
    _overlap_carve(env, monkeypatch)
    _gen_writes(monkeypatch, lib__Def_B0='b0', lib__Thm_P0='p0', solutions__Sol_P0='s')
    assert run(env, *ARGS_NEW, '--publish').returncode == 0
    (env.dir / 'published' / 'lib' / 'Thm_Stale_lemma.lean').write_text('an earlier plan')
    _gen_writes(monkeypatch, lib__Def_B0='b0', lib__Thm_P0='p0', lib__Thm_Stale_lemma='this plan', solutions__Sol_P0='s')
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    # a file of the published plan stays frozen
    _gen_writes(monkeypatch, lib__Def_B0='b0 changed', lib__Thm_P0='p0', solutions__Sol_P0='s')
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 1 and "step 'gen'" in r.stderr and 'Def_B0.lean' in r.stderr


def test_a_frozen_bundle_stopped_before_it_went_live_takes_a_post_carve_patch(env, monkeypatch):
    # q128 (2026-10-30): publish_early froze every bundle of the plan; OAIQ023F039 then stopped on the
    # verifier (heartbeat timeout) before it was live. A post-carve patch for it ran "cleanly", but gen copied
    # the frozen text, so neither out/lib, publish/out/lib nor published/lib carried it and split_run did not
    # resend it. Frozen but stopped is thawed: gen generates it (config frozen.thawed), published/lib follows.
    _overlap_carve(env, monkeypatch)
    files = dict(lib__Def_B0='b0', lib__Def_B1='b1', lib__Thm_P0='p0', lib__Thm_P1='p1', solutions__Sol_P0='s')
    _gen_writes(monkeypatch, **files)
    assert run(env, *ARGS_NEW, '--publish').returncode == 0
    (env.dir / 'publish' / 'run_state.json').write_text(json.dumps({
        'bundle:B0': {'state': 'raise_heartbeats', 'history': {'heartbeat': 2}, 'sha': 'x'},
        'bundle:B1': {'state': 'live', 'id': 'b1'}, 'statement:P0': {'state': 'live', 'id': 'p0'}}))
    monkeypatch.setenv('STUB_HOOK_carve_gen', GEN_WRITES + textwrap.dedent('''
        open(os.path.join(os.getcwd(), 'thawed.json'), 'w').write(
            json.dumps(json.load(open('config.json'))['frozen'].get('thawed')))
    '''))
    monkeypatch.setenv('STUB_GEN_FILES', json.dumps({'lib/Def_B0.lean': 'b0 patched', 'lib/Def_B1.lean': 'b1',
                                                     'lib/Thm_P0.lean': 'p0', 'lib/Thm_P1.lean': 'p1'}))
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert json.load(open(env.dir / 'thawed.json')) == ['Def_B0.lean']    # P1: not posted, but frozen to send
    assert (env.dir / 'published' / 'lib' / 'Def_B0.lean').read_text() == 'b0 patched'
    assert (env.dir / 'publish' / 'out' / 'lib' / 'Def_B0.lean').read_text() == 'b0 patched'
    assert 'thawed' in r.stdout and 'Def_B0.lean' in r.stdout
    # a live one stays frozen
    monkeypatch.setenv('STUB_GEN_FILES', json.dumps({'lib/Def_B0.lean': 'b0 patched', 'lib/Def_B1.lean': 'b1 changed'}))
    r = run(env, '--redo', 'gen', '--publish')
    assert r.returncode == 1 and "step 'gen'" in r.stderr and 'Def_B1.lean' in r.stderr

def test_a_slow_piece_that_stops_for_a_person_holds_back_only_itself(env, monkeypatch):
    # q129 (2026-10-30): oaiq-122 stopped at calibrate_pieces on three slow pieces and never sent the other 36
    # (10-112 s), so 68 live statements stayed Open leaves for hours; sent by hand, 36 were accepted at once.
    # The pieces within budget go through the pieces' gates and are released to a background publisher;
    # the slow one waits for the person.
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 150), 'P1': (40, 30), 'P2': (40, 100)}, stimes={'P0': 80})
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 1, r.stdout + r.stderr
    assert "step 'calibrate_pieces'" in r.stderr and 'the type is the cost' in r.stderr
    assert 'released' in r.stderr and 'piece:P1' in r.stderr and 'piece:P2' in r.stderr
    import hashlib
    rel = json.load(open(env.dir / 'publish' / 'release.json'))
    assert rel['pieces'] == ['piece:P1', 'piece:P2'] and rel['held'] == ['piece:P0']
    assert rel['plan_sha'] == hashlib.sha1((env.dir / 'publish' / 'plan.json').read_bytes()).hexdigest()
    seq = [(c['tool'], c['argv']) for c in calls(env)]
    i = max(k for k, (t, a) in enumerate(seq) if t == 'carve_measure')
    gates = [(t, a[0]) for t, a in seq[i + 1:]]
    assert gates == [('carve_prep', 'publish-prep'), ('carve_prep', 'prose-template'), ('carve_prep', 'check-text'),
                     ('split_run', 'publish/run.json')]
    assert seq[i + 1][1][-1] == '--sync' and seq[i + 3][1][-2:] == ['--kinds', 'piece']
    # publish_early's, the streamed release's (none ran), and the one sending the release after the stop
    assert sum(1 for l in _raw(env) if l.startswith('systemd-run')) == 3
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['steps']['calibrate_pieces']['status'] == 'failed' and 'pieces_prep' not in st['steps']


def test_slow_pieces_release_nothing_without_publish(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 150), 'P1': (40, 30)}, stimes={'P0': 80})
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--publish', '--stop-after', 'publish_early').returncode == 0
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 1 and "step 'calibrate_pieces'" in r.stderr, r.stdout + r.stderr
    assert not (env.dir / 'publish' / 'release.json').exists()
    assert not any(l.startswith('systemd-run') for l in _raw(env))


def test_the_pieces_a_bundle_waits_for_include_its_statements_proof_closure(env, monkeypatch):
    # q153 (2026-11-06): a bundle imports a statement only once it is Proved, which needs every piece its
    # piece imports too; taking only the bundles' own statements found 2 gate pieces of 694
    plan = _overlap_carve(env, monkeypatch, pieces={'P0': (10, 30), 'P1': (40, 20), 'P2': (5, 5)})
    plan['bundles'][1]['statements'] = ['P1']
    plan['pieces']['P1']['imports'] = ['P0']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish', '--stop-after', 'measure_pieces')
    assert r.returncode == 0, r.stdout + r.stderr
    first = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure' and '--only' in c['argv']][0]
    assert sorted(first[first.index('--only') + 1].split(',')) == ['piece:P0', 'piece:P1']


def test_pieces_that_bundles_wait_for_are_measured_and_released_first(env, monkeypatch):
    # q153 (2026-11-04): 114 of 241 bundles imported (directly or through others) 25 statements, which a
    # bundle may import only once Proved; their pieces were held until all 2,936 pieces were measured,
    # so bundle publishing stopped for ~10 h after an hour. Those pieces go first, released at once.
    plan = _overlap_carve(env, monkeypatch, pieces={'P0': (10, 30), 'P1': (40, 20)})
    plan['bundles'][1]['statements'] = ['P1']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure_pieces')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = [(c['tool'], c['argv']) for c in calls(env)]
    first = seq.index(('carve_measure', ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'piece', '--only', 'piece:P1']))
    full = seq.index(('carve_measure', ['config.json', '--keep-going', '--jobs', str(CP.MEASURE_JOBS), '--kinds', 'piece']))
    assert first < full
    # P1 went in the first batch (released then); the streamed release grew with P0 after
    assert json.load(open(env.dir / 'publish' / 'release.json'))['pieces'] == ['piece:P0', 'piece:P1']


def test_without_publish_the_waited_for_pieces_are_not_measured_apart(env, monkeypatch):
    plan = _overlap_carve(env, monkeypatch, pieces={'P0': (10, 30), 'P1': (40, 20)})
    plan['bundles'][1]['statements'] = ['P1']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    assert run(env, *ARGS_NEW, '--stop-after', 'measure_pieces').returncode == 0
    assert not any('--only' in c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure')


# ---------------------------------------------------------------- re-plans of a published carve (q160)
# Kadison similarity (2026-11-03): the automatic frozen re-plan for one slow piece also re-shaped four
# accepted live pieces, wanting six new statements only they would import; split_run never resends a live
# piece without a comparison note, so those six would have gone live as Open orphans. And in overlap mode
# the new statements of a re-plan were posted before measure_pieces ran the CoeT check: 3 of 14 failed it
# after they were live.

def _run_state(env, states):
    (env.dir / 'publish').mkdir(parents=True, exist_ok=True)
    (env.dir / 'publish' / 'run_state.json').write_text(json.dumps(
        {k: dict({'state': v}, **({'id': 'x'} if v == 'live' else {})) for k, v in states.items()}))


def test_live_pieces_are_those_sent_and_not_waiting_for_a_person(env):
    _run_state(env, {'piece:A': 'live', 'piece:B': 'inflight', 'piece:C': 'stop', 'piece:D': 'todo',
                     'statement:E': 'live', 'bundle:F': 'live'})
    assert CP.live_pieces(str(env.dir)) == {'A', 'B'}
    assert CP.live_pieces(str(env.tmp / 'nowhere')) == set()


def test_no_promote_of_a_frozen_replan_is_the_live_pieces_lemmas_less_the_slow_pieces():
    plan = {'pieces': {'P0': {'keep': ['P0', 'shared', 'b']}, 'P1': {'keep': ['P1', 'a', 'shared']},
                       'P2': {'keep': ['P2', 'c']}}}
    older = {'pieces': {'P1': {'keep': ['P1', 'a', 'a_old']}}}
    # statements (P1) are statements already; what the slow piece keeps may be promoted; P2 is not live
    assert CP.protected_keeps([plan, older, None], {'P1'}, ['P0']) == {'a', 'a_old'}
    assert CP.protected_keeps([plan], set(), ['P0']) == set()


def _reshaped_plans():
    ref = {'bundles': [], 'external': [],
           'pieces': {'P0': {'keep': ['P0', 'x', 's'], 'imports': []}, 'P1': {'keep': ['P1', 'y', 'z'], 'imports': []},
                      'P2': {'keep': ['P2', 'w'], 'imports': []}}}
    new = {'bundles': [], 'external': [], 'folded': ['P2'],
           'pieces': {'P0': {'keep': ['P0', 'x'], 'imports': ['N2']}, 'N2': {'keep': ['N2', 's'], 'imports': ['N3']},
                      'N3': {'keep': ['N3'], 'imports': []},
                      'P1': {'keep': ['P1', 'y'], 'imports': ['N1']}, 'N1': {'keep': ['N1', 'z'], 'imports': []}}}
    return ref, new


def test_a_replan_that_reshapes_a_live_piece_is_reported_with_its_orphan_statements():
    ref, new = _reshaped_plans()
    reshaped, orphans = CP.live_piece_changes(ref, new, {'P1', 'P2'})
    # P2 was folded on purpose; P1 lost z to N1, which nothing that will be sent imports
    assert sorted(reshaped) == ['P1'] and 'z' in reshaped['P1'] and 'N1' in reshaped['P1']
    assert orphans == {'N1': ['P1']}                    # N2 and N3 hang off P0, which is not live
    # a live piece whose comparison note exists is sent again, and so imports its new statements
    assert CP.live_piece_changes(ref, new, {'P1'}, resent={'P1'})[1] == {}
    # a new statement imported by a live piece and by one still to be sent is no orphan
    new['pieces']['P0']['imports'].append('N1')
    reshaped, orphans = CP.live_piece_changes(ref, new, {'P1'})
    assert sorted(reshaped) == ['P1'] and orphans == {}


def test_a_split_leaves_live_pieces_and_their_lemmas_alone(env, monkeypatch):
    # q160: a frozen re-plan re-shaped accepted pieces; a split of the slow piece alone touches nothing else
    plan = _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30), 'P2': (40, 30)},
                          seq=[{}] * 6 + [{'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    _run_state(env, {'piece:P1': 'live', 'piece:P2': 'stop'})
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    new = json.load(open(env.dir / 'carve_work' / 'plan.json'))
    assert new['pieces']['P1'] == plan['pieces']['P1'] and new['pieces']['P2'] == plan['pieces']['P2']
    assert 'no_promote' not in json.load(open(env.dir / 'config.json'))


PLAN_HOOK = textwrap.dedent('''
    if os.environ.get('STUB_PLAN_JSON') and open(os.environ['STUB_LOG']).read().count('"argv": ["plan"') > int(os.environ.get('STUB_PLAN_AFTER', '0')):
        open(os.path.join(os.getcwd(), 'carve_work', 'plan.json'), 'w').write(os.environ['STUB_PLAN_JSON'])
''')


def _reshape_live_p1(plan, also_p0=False):
    """P1 (live) gives its lemma to a new statement N1; with also_p0, P0 (not live) imports N1 too."""
    import copy
    new = copy.deepcopy(plan)
    new['pieces']['P1'] = dict(new['pieces']['P1'], keep=['P1'], imports=['N1'])
    new['pieces']['N1'] = {'cost': 5, 'keep': ['N1', 'lemma_P1'], 'bundles': ['B0'], 'imports': []}
    new['stubs']['N1'] = {'bundles': ['B0']}
    if also_p0:
        new['pieces']['P0'] = dict(new['pieces']['P0'], imports=['N1'])
    return new


def test_a_replan_that_leaves_a_new_statement_only_live_pieces_import_stops_before_publishing(env, monkeypatch):
    plan = _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--publish', '--stop-after', 'publish_early').returncode == 0
    _run_state(env, {'piece:P1': 'live'})
    monkeypatch.setenv('STUB_HOOK_carve_plan', PLAN_HOOK)
    monkeypatch.setenv('STUB_PLAN_JSON', json.dumps(_reshape_live_p1(plan)))
    r = run(env, '--redo', 'plan', '--publish')
    assert r.returncode == 1 and "step 'plan'" in r.stderr, r.stdout + r.stderr
    assert 'piece:P1' in r.stderr and 'N1' in r.stderr and 'no_promote' in r.stderr and 'comparisons' in r.stderr
    assert sum(1 for l in _raw(env) if l.startswith('systemd-run')) == 1       # nothing more went out
    seq = tools_called(env)
    assert seq[-1] == ('carve', 'plan') and seq.count(('carve', 'plan')) == 2      # stopped at the plan, no gen
    # a comparison note for P1 answers it: split_run sends P1 again, and P1 then imports N1
    (env.dir / 'publish' / 'comparisons').mkdir()
    (env.dir / 'publish' / 'comparisons' / 'P1.md').write_text('Different from x: ...\n')
    r = run(env, '--redo', 'plan', '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr


def test_a_replan_that_reshapes_a_live_piece_without_orphans_goes_on_with_a_note(env, monkeypatch):
    plan = _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--publish', '--stop-after', 'publish_early').returncode == 0
    _run_state(env, {'piece:P1': 'live'})
    monkeypatch.setenv('STUB_HOOK_carve_plan', PLAN_HOOK)
    monkeypatch.setenv('STUB_PLAN_JSON', json.dumps(_reshape_live_p1(plan, also_p0=True)))
    r = run(env, '--redo', 'plan', '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'live piece' in r.stdout and 'piece:P1' in r.stdout


def _replan_adds_n1(env, monkeypatch, plan):
    """The automatic frozen re-plan of slow P0 promotes its lemma to a new statement N1."""
    import copy
    new = copy.deepcopy(plan)
    new['pieces']['P0'] = dict(new['pieces']['P0'], keep=['P0'], imports=['N1'])
    new['pieces']['N1'] = {'cost': 5, 'keep': ['N1', 'lemma_P0'], 'bundles': ['B0'], 'imports': []}
    new['stubs']['N1'] = {'bundles': ['B0']}
    monkeypatch.setenv('STUB_HOOK_carve_plan', PLAN_HOOK)
    monkeypatch.setenv('STUB_PLAN_JSON', json.dumps(new))
    monkeypatch.setenv('STUB_PLAN_AFTER', '1')


def test_new_statements_of_a_split_wait_until_their_pieces_are_measured(env, monkeypatch):
    # q160: new statements go only once their pieces passed the CoeT check; streaming measures those
    # pieces first, so they go after one batch instead of after every piece
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)}, seq=[{}] * 6 + [{'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    lines = _raw(env)
    split = _index(lines, lambda l: '"split-piece"' in l)
    pieces = [i for i, l in enumerate(lines) if '"carve_measure"' in l and '"--kinds", "piece"' in l and i > split]
    first = json.loads(lines[pieces[0]])['argv']
    assert first[first.index('--only') + 1] == 'piece:lemma_P0'      # the new statement's piece first
    bg = [i for i, l in enumerate(lines) if l.startswith('systemd-run') and i > split]
    assert bg and pieces[0] < bg[0] < pieces[-1]                       # published after that one batch
    assert 'lemma_P0' in r.stdout
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'publish_held' not in st
    assert 'lemma_P0' in json.load(open(env.dir / 'published' / 'plan.json'))['stubs']


def test_new_statements_of_a_split_whose_pieces_fail_are_never_posted(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 192), 'P1': (40, 30)}, seq=[{}] * 6 + [{'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    monkeypatch.setenv('STUB_HOOK_carve_measure_config_json', textwrap.dedent('''
        if '--kinds' in sys.argv and sys.argv[sys.argv.index('--kinds') + 1] == 'piece' and \\
                '"split-piece"' in open(os.environ['STUB_LOG']).read() and \\
                ('--only' not in sys.argv or 'piece:lemma_P0' in sys.argv[sys.argv.index('--only') + 1]):
            print('piece:lemma_P0 FAIL: the verifier rejects this universe-polymorphic statement: its CoeT fallback')
            sys.exit(1)
    ''') + MEASURE_HOOK)
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 1 and "step 'measure_pieces'" in r.stderr, r.stdout + r.stderr
    lines = _raw(env)
    split = _index(lines, lambda l: '"split-piece"' in l)
    assert not [l for l in lines[split:] if l.startswith('systemd-run')]    # no publisher after the split
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['publish_held']['statements'] == ['lemma_P0'] and st['steps']['publish_early']['status'] == 'skipped'
    assert 'lemma_P0' not in json.load(open(env.dir / 'published' / 'plan.json'))['stubs']




# ---- the verifier's memory (q153, 2026-11-08) ------------------------------------------------------
# 106 pieces stopped after four tries, all killed for memory (verdicts hidden / dependency_oom). Local peak RSS of
# the verifier-form file separated them: accepted pieces peaked at <= 7,099 MiB (one at 7,135), failing ones at
# 7,113-7,250 MiB (one at 6,822); import Mathlib alone takes 6,551. Time only correlated (all >= 45 s failed, 30-45 s
# ~half), closure size not at all (82 pieces importing >= 90 MB under 20 s all passed first try).

def _tm(secs, rss, ok=True):
    return {'secs': secs, 'ok': ok, 'rss_mib': rss}


def test_calibration_holds_a_piece_over_the_memory_limit_apart_from_the_time_scale():
    plan = _plan({'B0': 55}, {'P': 50, 'Q': 50, 'L': 50, 'Old': 50})
    times = {'bundle:B0': _t(20), 'piece:P': _tm(40, CP.PIECE_RSS_LIMIT + 100), 'piece:Q': _tm(40, CP.PIECE_RSS_LIMIT - 50),
             'piece:L': _tm(40, CP.PIECE_RSS_LIMIT + 300), 'piece:Old': _t(40)}
    r = CP.calibration(plan, times, 1.2, 55, frozen=['L'])
    assert r['over'] == [] and r['new_scale'] == 1.2              # memory says nothing of the cost model
    assert r['memory_over'] == [('piece:P', CP.PIECE_RSS_LIMIT + 100, 40)]   # L is live; Old has no peak recorded
    assert CP.fits_memory(times['piece:Q']) and not CP.fits_memory(times['piece:P']) and CP.fits_memory(times['piece:Old'])


def test_a_piece_over_memory_is_cut_into_enough_parts_for_its_proof_to_fit():
    lim = CP.PIECE_RSS_TARGET                                   # parts aim below the target
    # the statement alone (its imports) peaks at base; the proof adds the rest, shared out among the parts
    assert CP.memory_parts(lim + 100, lim - 200) == 2           # 300 over base, 200 of room: 2 parts
    assert CP.memory_parts(lim + 100, lim - 50) == 3           # 150 over base, 50 of room
    assert CP.memory_parts(lim + 100, None) == 2                # no statement peak recorded: halve
    assert CP.memory_parts(lim + 2000, lim - 10) == CP.MAX_MEMORY_PARTS
    assert CP.memory_parts(lim + 100, lim + 5) is None          # the imports alone are over: no split helps


def test_a_piece_over_the_verifiers_memory_is_split_alone_at_once(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)},
                   seq=[{}] * 6 + [{'piece:P0': _tm(15, 6950), 'piece:lemma_P0': _tm(5, 6900)}])
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(40, CP.PIECE_RSS_TARGET + 120)
        t['statement:P0'] = _tm(5, CP.PIECE_RSS_TARGET - 80)
        (work / f).write_text(json.dumps(t))
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [['split-piece', 'config.json', 'P0=3', '--skip-unsplittable']]   # 200 MiB of proof, 80 of room
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert not st.get('remeasured')                               # a peak is not a thrashing artefact
    assert st['auto_split']['P0']['rss_mib'] == CP.PIECE_RSS_TARGET + 120
    assert 'memory' in (env.dir / 'logs' / 'calibrate.log').read_text()


def test_a_piece_just_over_the_learned_memory_limit_is_sent_as_a_probe(env, monkeypatch):
    # verifierlimits (2026-11-29): instead of splitting it, the first pieces within two bands over the limit go as
    # they are, a few an hour; the verifier's answer moves the limit (a memory kill still splits the piece)
    monkeypatch.setenv('P2M_PROBES_PER_HOUR', '3')
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)},
                   seq=[{}] * 6 + [{'piece:P0': _tm(15, 6950), 'piece:lemma_P0': _tm(5, 6900)}])
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(40, CP.PIECE_RSS_LIMIT + 20)
        t['statement:P0'] = _tm(5, CP.PIECE_RSS_TARGET - 80)
        (work / f).write_text(json.dumps(t))
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == []                                             # past the reach is split (test_verifierlimits)
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['memory_probes']['P0']['rss_mib'] == CP.PIECE_RSS_LIMIT + 20
    rel = json.load(open(env.dir / 'publish' / 'release.json'))['pieces']
    assert rel == 'all' or 'piece:P0' in rel
    probes = [json.loads(l) for l in open(os.environ['P2M_VERIFIER_PROBES'])]
    assert [(x['limit'], x['item']) for x in probes] == [('piece_rss', 'P0')]


def test_a_piece_just_over_the_learned_time_limit_is_sent_as_a_probe(env, monkeypatch):
    # dbenbenn 2026-11-29: PIECE_CAP rests on October timeouts with no logged try above it; a piece within two 10 s
    # bands over it goes as it is, a few an hour, instead of being split (own timeouts still split it)
    monkeypatch.setenv('P2M_PROBES_PER_HOUR', '3')
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, CP.PIECE_CAP + 18), 'P1': (40, 30)},
                   seq=[{}] * 6 + [{'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == []
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['time_probes']['P0']['secs'] == CP.PIECE_CAP + 18
    probes = [json.loads(l) for l in open(os.environ['P2M_VERIFIER_PROBES'])]
    assert [(x['limit'], x['item']) for x in probes] == [('piece_secs', 'P0')]


def test_a_piece_far_over_the_time_limit_is_still_split(env, monkeypatch):
    monkeypatch.setenv('P2M_PROBES_PER_HOUR', '3')
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, CP.PIECE_CAP + 60), 'P1': (40, 30)},
                   seq=[{}] * 6 + [{'piece:P0': _t(40), 'piece:lemma_P0': _t(5)}])
    r = run(env, *ARGS_NEW, '--no-stream-bundles', '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert len(split) == 1 and not json.load(open(env.dir / 'pipeline_state.json')).get('time_probes')


def test_a_person_s_memory_limit_turns_the_probes_off(env, monkeypatch):
    monkeypatch.setenv('P2M_PROBES_PER_HOUR', '3')
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)},
                   seq=[{}] * 6 + [{'piece:P0': _tm(15, 6950), 'piece:lemma_P0': _tm(5, 6900)}])
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(40, CP.PIECE_RSS_TARGET + 120)
        t['statement:P0'] = _tm(5, CP.PIECE_RSS_TARGET - 80)
        (work / f).write_text(json.dumps(t))
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--stop-after', 'order').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, piece_rss_limit=CP.PIECE_RSS_LIMIT)))
    r = run(env, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [['split-piece', 'config.json', 'P0=3', '--skip-unsplittable']]


def test_learned_limits_reach_calibrate(env, monkeypatch):
    # an outcome log where 1.5 GB closures publish lifts the 160 MB import stop
    from p2mlib import verifierlimits as VL
    for i in range(20):
        VL.record('other', 'bundle:B%d' % i, 'ok', {'closure_bytes': 1.5e9, 'closure_secs': 5000})
    assert CP.import_limit() > 1.5e9
    assert CP.heavy_imports({'bundles': [{'name': 'H'}]}, {'bundle:H': {'closure_bytes': 1.0e9}}) == []
    assert CP.heavy_imports({'bundles': [{'name': 'H'}]}, {'bundle:H': {'closure_bytes': 1.0e9}}, limit=160e6) \
        == [('bundle:H', 1000.0)]


def test_unmeasured_pieces_are_rederived_against_the_statements_once_per_plan(env, monkeypatch):
    # q259 2026-11-17: pieces built before a lemma became a statement kept proving their own copy of it (7,710 of
    # 8,767 unsent pieces); before measuring, carve.py rekeep re-derives every piece not live and not measured
    # within the limits, and the run goes on from names when anything changed
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30), 'P2': (40, 30)})
    for f in ('times.json', 'times.orig.json'):           # P1, P2 not measured yet; P0 measured within the limits
        t = json.load(open(env.dir / 'carve_work' / f))
        t.pop('piece:P1')
        t.pop('piece:P2')
        (env.dir / 'carve_work' / f).write_text(json.dumps(t))
    t = json.load(open(env.dir / 'carve_work' / 'times.json'))     # P1 measured over memory before: a stale peak
    t['piece:P1'] = _tm(40, CP.PIECE_RSS_LIMIT + 2000)
    (env.dir / 'carve_work' / 'times.json').write_text(json.dumps(t))
    # P2 is released already: the background publisher may send it at any moment (q259: three were, mid-rekeep)
    (env.dir / 'publish').mkdir(exist_ok=True)
    (env.dir / 'publish' / 'release.json').write_text(json.dumps({'plan_sha': 'x', 'pieces': ['piece:P2'], 'open': True}))
    monkeypatch.setenv('STUB_REKEPT', '["P0", "P1", "P2"]')       # P0 and P2 are never asked about
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    rk = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'rekeep']
    assert rk and all(a[1] == 'config.json' and a[2].startswith('@') for a in rk)
    assert 're-derived 1 of' in r.stdout
    pl = json.load(open(env.dir / 'carve_work' / 'plan.json'))['pieces']
    assert pl['P1'].get('rekept') and not pl['P0'].get('rekept') and not pl['P2'].get('rekept')
    # its old peak was dropped with the old text: no split acted on it (q259: 55 pieces split on stale peaks)
    assert not [c for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st.get('rekeep_plan') and sum(st['rekept'].values()) == 1
    # what added patch rows are compared with stands for the new plan too: else the next row meant a full gen (q904:
    # 20 pieces re-derived, and one patch row would have cost hours)
    gb = json.load(open(env.dir / 'work' / 'gen_base.json'))
    assert gb['inputs']['plan'] == st['steps']['gen']['in']['plan']
    # the plan it left is not asked about again: later steps of the same plan skip the call
    n = len(rk)
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert len([c for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'rekeep']) == n


def test_pieces_are_measured_with_parallel_jobs(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    ms = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure']
    piece_runs = [a for a in ms if 'piece' in ' '.join(a)]
    assert piece_runs and all(a[a.index('--jobs') + 1] == str(CP.MEASURE_JOBS) for a in piece_runs)


def test_pieces_over_memory_are_split_while_the_measure_still_streams(env, monkeypatch):
    # dbenbenn 2026-11-08: "is it not possible to start splitting heavy pieces in parallel? ... earlier feedback
    # about whether the strategy is working". A streaming batch that finds pieces over the memory limit splits
    # them at once (the first time; later rounds at most every STREAM_SPLIT_MINUTES), and the run resumes
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)},
                   seq=[{}] + [{'piece:P0': _tm(15, 6950), 'piece:lemma_P0': _tm(5, 6900)}] * 8)
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(40, CP.PIECE_RSS_TARGET + 120)
        t['statement:P0'] = _tm(5, CP.PIECE_RSS_TARGET - 80)
        (work / f).write_text(json.dumps(t))
    r = run(env, *ARGS_NEW, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    seq = tools_called(env)
    i = seq.index(('carve', 'split-piece'))
    assert ('carve_prep', 'publish-prep') in seq[:i]                   # mid-measure, after a streamed batch
    assert not any(t == ('carve', 'split-piece') for t in seq[i + 1:])  # once
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert st['piece_splits']['P0'][0]['why'].startswith('measure:')
    assert st['auto_split']['P0']['rss_mib'] == CP.PIECE_RSS_TARGET + 120
    assert 'splitting 1 piece(s) alone while measuring' in r.stdout


def test_generated_files_importing_all_of_mathlib_are_flagged(env, monkeypatch):
    # dbenbenn 2026-11-08: "If some carve mission needs to 'import Mathlib' that's a red flag that we have to be really
    # careful about memory" (6,551 MiB of the verifier's ~7 GiB before the file's own work)
    _overlap_carve(env, monkeypatch)
    _gen_writes(monkeypatch, lib__Def_B0='import Mathlib\ndef b := 1\n', lib__Def_B1='import Mathlib.Data.Int.Basic\n',
                solutions__Sol_P0='import Mathlib\n')
    r = run(env, *ARGS_NEW, '--stop-after', 'gen')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'WARNING 2 generated file(s) import all of Mathlib' in r.stdout and 'Def_B0' in r.stdout
    assert json.load(open(env.dir / 'pipeline_state.json'))['whole_mathlib'] == ['lib/Def_B0.lean', 'solutions/Sol_P0.lean']


def test_a_piece_still_over_memory_after_its_split_gets_one_more_round_then_a_person():
    # q153 (2026-11-08, first streaming round): 70 pieces halved; 23 of the first 32 measured fit, 9 stayed just over
    # (7,053-7,095 MiB against 7,150-7,250 before): the proof's share does not halve exactly
    p = object.__new__(CP.Pipeline)
    plan = {'pieces': {'P': {'keep': ['P', 'l']}}}
    times = {'statement:P': _tm(3, CP.PIECE_RSS_LIMIT - 450)}
    over = [('piece:P', CP.PIECE_RSS_LIMIT + 40, 30)]
    tried = {'P': {'secs': 60, 'rss_mib': CP.PIECE_RSS_LIMIT + 150, 'parts': 2}}
    auto, manual = p.memory_triage(plan, times, over, tried)
    assert [a[0] for a in auto] == ['P'] and not manual
    tried['P']['memory_rounds'] = CP.MAX_MEMORY_ROUNDS
    auto, manual = p.memory_triage(plan, times, over, tried)
    assert not auto and 'still over the' in manual[0]


def test_a_piece_in_flight_is_never_split_for_memory(env, monkeypatch):
    # q153 (2026-11-08): the publisher was stopped with 32 pieces in flight; the streaming splitter took only `live`
    # pieces as off limits and split 25 of them, 6 of which the verifier had in fact accepted: their new statements
    # were then imported by live pieces only (the q160 orphan gate), and nothing was released for 3 h
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)})
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(40, CP.PIECE_RSS_LIMIT + 120)
        (work / f).write_text(json.dumps(t))
    _run_state(env, {'piece:P0': 'inflight'})
    r = run(env, *ARGS_NEW, '--publish')
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [], r.stdout + r.stderr


def test_no_promote_overrides_what_a_piece_split_forced_unless_it_is_frozen(tmp_path, capsys):
    # q240 (2026-11-11): the automatic split of a slow piece promoted a `CompleteSpace` instance and polymorphic
    # `inst*` lemmas; they went into auto_config `forced`, which apply_auto unions into config.json every time, so
    # listing them in `no_promote` changed nothing and pipeline_state.json was edited by hand twice. A person's
    # `no_promote` now wins over the pipeline's own `forced`, except for a statement already frozen (published
    # or released: its stub is locked) and one the person forced in pipeline.json
    p = object.__new__(CP.Pipeline)
    p.d = str(tmp_path)
    p.p = {'forced': ['Mine'], 'config_set': {'no_promote': ['S1', 'Live', 'Mine', 'Lemma']}}
    pub = tmp_path / 'published'
    pub.mkdir()
    (pub / 'plan.json').write_text(json.dumps({'stubs': {'Live': {}, 'Old': {}}}))
    auto = {'frozen': {'plan': str(pub / 'plan.json'), 'bundles': []},
            'forced': ['Live', 'Mine', 'Old', 'S1', 'S2', 'Streamed'],
            'template_forced': ['Live', 'Old', 'S1', 'S2', 'Streamed']}
    p.state = {'auto_config': json.loads(json.dumps(auto)), 'steps': {}, 'streamed_stubs': ['Streamed']}
    cfg = {'forced': ['Mine'], 'no_promote': ['S1', 'Live', 'Mine', 'Lemma', 'Streamed']}
    out = p.apply_auto(cfg)
    assert out['forced'] == ['Live', 'Mine', 'Old', 'S2', 'Streamed']
    assert out['template_forced'] == ['Live', 'Old', 'S2', 'Streamed']
    assert set(out['no_promote']) == {'S1', 'Live', 'Mine', 'Lemma', 'Streamed'}
    # the state forgets it too, so a later split or freeze does not bring it back
    assert 'S1' not in p.state['auto_config']['forced'] and 'S1' not in p.state['auto_config']['template_forced']
    err = capsys.readouterr().out
    assert 'S1' in err and 'no_promote' in err
    # frozen ones it cannot drop are named
    assert 'Live' in err and 'Streamed' in err
    # nothing to drop: quiet, unchanged
    p.state = {'auto_config': json.loads(json.dumps(auto)), 'steps': {}}
    out = p.apply_auto({'forced': []})
    assert out['forced'] == auto['forced'] and capsys.readouterr().out == ''


def test_a_streaming_release_of_pieces_starts_a_gated_publisher_even_with_statements_held(tmp_path):
    # q153 (2026-11-08): with the publisher stopped by hand, three batches released 174-206 pieces and each said
    # "no publisher yet (publish_early has not started one)": held statements kept it from starting. A gated
    # publisher sends only what release.json lists, so the held statements stay held either way
    p = object.__new__(CP.Pipeline)
    p.d, p.p, p.state = str(tmp_path), {'go': True}, {'auto_config': {'frozen': {'x': 1}}, 'steps': {}}
    (tmp_path / 'publish').mkdir()
    (tmp_path / 'publish' / 'plan.json').write_text('{}')
    (tmp_path / 'work').mkdir()
    (tmp_path / 'work' / 'plan.json').write_text('{}')
    plan = {'pieces': {'P': {}}, 'stubs': {'P': {}}}
    p.calibrate_inputs = lambda: ({'budget': 55}, plan, {'piece:P': _tm(5, 6900)}, None, None)
    p.work_paths = lambda cfg: (str(tmp_path / 'work'), str(tmp_path / 'work' / 'plan.json'))
    p.gen_out = lambda: str(tmp_path / 'out')
    p.publisher_running = lambda: False
    p.held_statements = lambda: ['S']
    started = []
    p.start_publisher = lambda gated=False: started.append(gated)
    p.write_release = lambda sha, **kw: None
    out = p.release_measured(['piece:P'], gated=True)
    assert started == [True] and 'started' in out
    started.clear()
    out = p.release_measured(['piece:P'], gated=False)            # an ungated publisher would send the held ones
    assert started == [] and 'no publisher yet' in out


def test_a_streaming_release_withholds_pieces_with_a_false_theorem_import(tmp_path):
    # q876 (2026-12): a piece whose edge check found a false theorem import failed its batch, yet was released at
    # once; four went live with 33 false edges. A false definitions import is no graph edge and does not hold one
    p = object.__new__(CP.Pipeline)
    p.d, p.p, p.state = str(tmp_path), {'go': True}, {'auto_config': {'frozen': {'x': 1}}, 'steps': {}}
    (tmp_path / 'publish').mkdir()
    (tmp_path / 'publish' / 'plan.json').write_text('{}')
    (tmp_path / 'work').mkdir()
    (tmp_path / 'work' / 'plan.json').write_text('{}')
    (tmp_path / 'work' / 'edges.json').write_text(json.dumps({
        'piece:P': {'imports': {'Theorems.Thm_A': 'unused'}, 'false': ['Theorems.Thm_A']},
        'piece:Q': {'imports': {'Defs.B': 'unused', 'Theorems.Thm_A': 'used'}, 'false': ['Defs.B']}}))
    names = ['P', 'Q', 'R']
    plan = {'pieces': {n: {} for n in names}, 'stubs': {n: {} for n in names}}
    p.calibrate_inputs = lambda: ({'budget': 55}, plan, {'piece:' + n: _tm(5, 6900) for n in names}, None, None)
    p.work_paths = lambda cfg: (str(tmp_path / 'work'), str(tmp_path / 'work' / 'plan.json'))
    p.gen_out = lambda: str(tmp_path / 'out')
    p.publisher_running = lambda: True
    wrote = []
    p.write_release = lambda sha, **kw: wrote.append(kw['pieces'])
    out = p.release_measured(['piece:P', 'piece:Q', 'piece:R'], gated=True)
    assert wrote == [['piece:Q', 'piece:R']]
    assert 'released 2 piece(s)' in out and '1 withheld' in out and 'piece:P' in out and '--drop-false-edges' in out
    wrote.clear()
    assert 'withheld' in p.release_measured(['piece:P'], gated=True) and wrote == []    # nothing else to send: still said
    p.p['measure_flags'] = ['--allow-false-edges']
    p.release_measured(['piece:P'], gated=True)
    assert wrote == [['piece:P']]


def test_orphan_statements_a_person_accepted_go_on_when_each_has_its_own_piece(env, monkeypatch):
    # q153 (2026-11-08): 3 accepted pieces re-shaped by a split left 6 new statements only they import; each has its
    # own piece, so it would go live proved, just unused. dbenbenn: "6 unused lemmas is no problem, and we can
    # deprecate them later". pipeline.json `accept_orphans` lets exactly those through
    plan = _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--publish', '--stop-after', 'publish_early').returncode == 0
    _run_state(env, {'piece:P1': 'live'})
    monkeypatch.setenv('STUB_HOOK_carve_plan', PLAN_HOOK)
    monkeypatch.setenv('STUB_PLAN_JSON', json.dumps(_reshape_live_p1(plan)))
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, accept_orphans=['N1'])))
    r = run(env, '--redo', 'plan', '--stop-after', 'plan')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'accepted orphan' in r.stdout and 'N1' in r.stdout
    # an orphan nobody listed still stops the run
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, accept_orphans=['Other'])))
    r = run(env, '--redo', 'plan', '--stop-after', 'plan')
    assert r.returncode == 1 and 'Open orphans' in r.stderr and 'N1' in r.stderr


def test_a_new_statement_of_a_streaming_split_is_released_once_its_own_piece_is_measured(env, monkeypatch):
    # q153 (2026-11-08): statements made by mid-measure splits were held to the end of the measure (stream_base_stubs),
    # so 1,251 released pieces that import them could not be verified. A statement's own piece measured ok is the CoeT
    # check publish_early's hold waits for (q160); with it, the statement goes with the stream
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)},
                   seq=[{}] + [{'piece:P0': _tm(15, 6950), 'piece:lemma_P0': _tm(5, 6900),
                                 'statement:lemma_P0': _tm(3, 6600)}] * 8)
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(40, CP.PIECE_RSS_TARGET + 120)
        t['statement:P0'] = _tm(5, CP.PIECE_RSS_TARGET - 80)
        (work / f).write_text(json.dumps(t))
    # as on q153, the stream recorded the statements it began with before the split
    assert run(env, *ARGS_NEW, '--stop-after', 'order').returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['streamed_stubs'] = ['P0', 'P1']
    (env.dir / 'pipeline_state.json').write_text(json.dumps(st))
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'statement:lemma_P0' in json.load(open(env.dir / 'publish' / 'release.json')).get('items', [])


def test_a_borderline_piece_is_tried_once_and_splits_aim_below_it():
    # dbenbenn 2026-11-09: "if a piece is borderline (memory <7100MiB say) try submitting it once before splitting".
    # q153: 97 of 210 held pieces peaked at 7,051-7,100 MiB, where accepted pieces were seen (up to 7,099)
    # 2026-11-09: 87 of 89 sent at 7,051-7,100 accepted first try, none lost; dbenbenn: nudge it up
    assert CP.PIECE_RSS_LIMIT == 7150 and CP.PIECE_RSS_TARGET < CP.PIECE_RSS_LIMIT
    assert CP.fits_memory(_tm(16, 7133)) and not CP.fits_memory(_tm(16, 7151))
    r = CP.calibration(_plan({'B0': 55}, {'P': 10, 'Q': 10}), {'bundle:B0': _t(5), 'piece:P': _tm(16, 7133),
                                                              'piece:Q': _tm(16, 7180)}, 1.2, 55)
    assert [x[0] for x in r['memory_over']] == ['piece:Q']
    # parts are sized to land under the target, not just under the limit
    base = CP.PIECE_RSS_TARGET - 100
    assert CP.memory_parts(CP.PIECE_RSS_TARGET + 100, base) == 2
    assert CP.memory_parts(CP.PIECE_RSS_TARGET + 250, base) == 4      # 350 of proof, 100 of room


def test_a_piece_the_verifier_killed_for_memory_is_split_in_the_next_streaming_round(env, monkeypatch):
    # verdicts.decide puts it in state `split` at its first memory kill; the streaming rounds split it, rather than
    # leaving it to calibrate_pieces at the end of the measure
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 20), 'P1': (40, 30)},
                   seq=[{}] + [{'piece:P0': _tm(10, 6900), 'piece:lemma_P0': _tm(5, 6800),
                                'statement:lemma_P0': _tm(3, 6600)}] * 8)
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(20, 7080)
        (work / f).write_text(json.dumps(t))
    _run_state(env, {'piece:P0': 'split'})
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    split = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert split == [['split-piece', 'config.json', 'P0=2', '--skip-unsplittable']]


def test_a_streaming_round_that_could_split_nothing_goes_on_measuring(env, monkeypatch):
    # q895 (2026-12-26): the only piece to split was unsplittable, so no split restarted the run, yet the streaming
    # measure ended at batch 33 of 112 as if one had: 2,480 statements were never compiled and 1,221 pieces failed on them
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)})
    monkeypatch.setenv('STUB_UNSPLITTABLE', json.dumps(['P0']))
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(25, 8049)
        (work / f).write_text(json.dumps(t))
    assert run(env, *ARGS_NEW, '--stop-after', 'config').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, stream_batch=1)))
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'unsplittable, sent once as they are: P0' in r.stdout
    assert 'batch 6/6 measured' in r.stdout, r.stdout
    measure = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure']
    assert '--only' not in measure[-1]          # the closing run


def test_live_statements_without_an_olean_are_compiled_first(env, monkeypatch):
    # q895: a live statement is in no batch, so when its .olean is missing every piece importing it fails
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 20), 'P1': (10, 20)})
    _run_state(env, {'bundle:B0': 'live', 'statement:P0': 'live', 'statement:P1': 'live', 'piece:P1': 'live'})
    d = env.dir / 'olean' / 'Definitions'
    d.mkdir(parents=True)
    (d / 'Def_B0.olean').write_bytes(b'olean' + b'\0' * 83 + (96).to_bytes(8, 'little') + b'\0' * 64)
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    first = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure'][0]
    assert first[first.index('--only') + 1] == 'statement:P0'       # P1's piece is live: nothing needs it


def test_pieces_a_person_lists_to_try_over_memory_are_released_and_not_split_until_answered(env, monkeypatch):
    # dbenbenn 2026-11-09: "If you have available some largish unsplit proof, let's try submitting it to see if it
    # goes through". pipeline.json `try_over_memory` releases those pieces whatever their peak; a split waits for
    # the verifier's answer (a memory kill puts them in state `split`)
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)})
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(88, 7370)
        t['statement:P0'] = _tm(5, 6900)
        (work / f).write_text(json.dumps(t))
    assert run(env, *ARGS_NEW, '--stop-after', 'order').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, try_over_memory=['P0'])))
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'piece:P0' in json.load(open(env.dir / 'publish' / 'release.json'))['pieces']
    assert not [c for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']


def test_calibrate_pieces_lets_a_trial_piece_through_without_stopping(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)})
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(88, 7370)
        (work / f).write_text(json.dumps(t))
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--stop-after', 'order').returncode == 0
    p = json.load(open(env.dir / 'pipeline.json'))
    (env.dir / 'pipeline.json').write_text(json.dumps(dict(p, try_over_memory=['P0'])))
    r = run(env, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not [c for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']


def test_a_piece_a_little_over_memory_that_splits_stopped_shrinking_is_tried_as_it_is():
    # q334 (2026-11-12): frozenTaylorRowBox_mem, 22 s, 18 imports, 7,461 MiB before its second split and 7,409 after
    # (limit 7,150): calibrate_pieces stopped the run; listed in try_over_memory, the verifier accepted it
    p = object.__new__(CP.Pipeline)
    p.p, p.state = {}, {}
    lim = CP.PIECE_RSS_LIMIT
    plan = {'pieces': {n: {'keep': [n, 'l'], 'imports': ['a'] * 18} for n in ('Q', 'R', 'S', 'T', 'U', 'V')}}
    plan['pieces']['V']['imports'] = ['e%d' % i for i in range(709)]
    times = {'statement:Q': _tm(4, 6566), 'statement:U': _tm(4, CP.PIECE_RSS_TARGET + 10)}
    over = [('piece:Q', 7409, 22.1), ('piece:R', 7409, 22), ('piece:S', int(lim * 1.06), 22), ('piece:T', 7300, 22),
            ('piece:U', 7300, 22), ('piece:V', 7300, 22)]
    tried = {'Q': {'secs': 33.9, 'rss_mib': 7461, 'parts': 2, 'memory_rounds': 2},      # q334: 52 MiB a round
             'R': {'secs': 30, 'rss_mib': 7900, 'parts': 2, 'memory_rounds': 1},        # shrinking: split again
             'S': {'secs': 30, 'rss_mib': int(lim * 1.07), 'parts': 2, 'memory_rounds': 2},   # over 5%
             'V': {'secs': 30, 'rss_mib': 7310, 'parts': 2, 'memory_rounds': 2}}        # 709 imports: group them
    # T: never split, its imports leave room; U: its imports alone are over the split target, no split helps
    assert p.near_memory_tries(plan, times, over, tried) == {'Q', 'U'}
    rest = p.take_near_memory(plan, times, over, tried)
    assert [m[0] for m in rest] == ['piece:R', 'piece:S', 'piece:T', 'piece:V']
    assert sorted(p.state['near_memory']) == ['Q', 'U'] and p.state['near_memory']['Q']['rss_mib'] == 7409
    assert {'Q', 'U'} <= p.trying_pieces()
    p.p = {'try_near_memory': 0}
    assert p.near_memory_tries(plan, times, over, tried) == set()


def test_calibrate_pieces_tries_a_piece_splits_stopped_shrinking_instead_of_stopping(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)})
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(22.1, 7409)
        t['statement:P0'] = _tm(4, 6566)
        (work / f).write_text(json.dumps(t))
    assert run(env, *ARGS_NEW, '--no-stream-bundles', '--stop-after', 'order').returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['auto_split'] = {'P0': {'secs': 33.9, 'rss_mib': 7461, 'parts': 2, 'memory_rounds': CP.MAX_MEMORY_ROUNDS}}
    (env.dir / 'pipeline_state.json').write_text(json.dumps(st))
    r = run(env, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert not [c for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'P0' in st['near_memory']
    assert 'sent as it is' in (env.dir / 'logs' / 'calibrate.log').read_text()


def test_an_unsplittable_piece_over_memory_is_sent_once_and_the_round_goes_on(env, monkeypatch):
    # q153 (2026-11-09): density0_r0_10_eq, one declaration peaking at 8,049 MiB (its statement alone 6,939), was asked
    # into 8 parts; split-piece refused ("nothing in its piece can be a statement") and the driver stopped. Such a piece
    # is recorded unsplittable, sent once as it is (a person looks if the verifier rejects it), and the others split
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30), 'P2': (40, 30)},
                   seq=[{}] + [{'piece:P1': _tm(10, 6900), 'piece:lemma_P1': _tm(5, 6800),
                                'statement:lemma_P1': _tm(3, 6600)}] * 8)
    monkeypatch.setenv('STUB_UNSPLITTABLE', json.dumps(['P0']))
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(25, 8049)       # (it took 17 s; over TRY_UNSPLIT_SECS here so the split is asked)
        t['piece:P1'] = _tm(40, CP.PIECE_RSS_TARGET + 120)
        t['statement:P1'] = _tm(3, CP.PIECE_RSS_TARGET - 80)
        (work / f).write_text(json.dumps(t))
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    st = json.load(open(env.dir / 'pipeline_state.json'))
    assert 'P0' in st['unsplittable'] and 'P1' in st['piece_splits']
    assert 'piece:P0' in json.load(open(env.dir / 'publish' / 'release.json'))['pieces']
    splits = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']
    assert sum('P0' in a[2] for a in splits) == 1                      # asked once, never again


def test_a_carve_may_set_its_own_memory_limit():
    # q153 (2026-11-09): 39 pieces measured at 7,151-8,579 MiB were all accepted, none rejected since 08:00; the
    # 7,150 limit split pieces the verifier takes. pipeline.json `piece_rss_limit` overrides PIECE_RSS_LIMIT
    assert CP.fits_memory(_tm(10, 8400), limit=8600) and not CP.fits_memory(_tm(10, 8601), limit=8600)
    r = CP.calibration(_plan({'B0': 55}, {'P': 10}), {'bundle:B0': _t(5), 'piece:P': _tm(10, 8400)}, 1.2, 55,
                       rss_limit=8600)
    assert r['memory_over'] == []
    p = object.__new__(CP.Pipeline)
    p.p = {'piece_rss_limit': 8600}
    assert p.rss_limit() == 8600
    p.p = {}
    assert p.rss_limit() == CP.PIECE_RSS_LIMIT


def test_the_streaming_measure_takes_what_unpublished_bundles_need_first(env, monkeypatch):
    # dbenbenn 2026-11-09: "any proof that's blocking a bundle should get prioritized over other proofs ... a bundle
    # problem can have a large impact". Since pieces stream with the measure (2026-11-07), the measure took them in
    # plain publish order and gate_pieces' priority (measure_pieces) no longer applied
    plan = _overlap_carve(env, monkeypatch, pieces={'P2': (5, 5), 'P0': (10, 30), 'P1': (40, 20)})
    plan['bundles'][1]['statements'] = ['P1']
    plan['pieces']['P1']['imports'] = ['P0']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    first = [c['argv'] for c in calls(env) if c.get('tool') == 'carve_measure' and '--only' in c['argv']][0]
    order = first[first.index('--only') + 1].split(',')
    chain = {'piece:P0', 'statement:P0', 'piece:P1', 'statement:P1', 'bundle:B1'}
    assert max(order.index(x) for x in chain) < min(order.index(x) for x in ('statement:P2', 'piece:P2'))
    assert order.index('statement:P0') < order.index('piece:P0') < order.index('piece:P1') < order.index('bundle:B1')


def test_a_split_cut_off_midway_is_undone_when_the_driver_starts(env, monkeypatch):
    # q153 (2026-11-09 21:06): a restart killed carve.py split-piece after it wrote the new plan and before the driver
    # recorded it; the next run stopped at gen ("its input plan changed ... publishing has started") for 11 h. A power
    # cut (carve_resume) would do the same. The driver notes the split before it starts and puts the plan back
    _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure').returncode == 0
    work = env.dir / 'carve_work'
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['split_in_progress'] = {'plan_hash': CP.hash_paths([str(work / 'plan.json')]), 'spec': 'P0=2', 'at': 'x'}
    (env.dir / 'pipeline_state.json').write_text(json.dumps(st))
    (work / 'plan.pre_split_piece.json').write_bytes((work / 'plan.json').read_bytes())
    p = json.load(open(work / 'plan.json'))
    p['pieces']['P0']['keep'] = ['P0']
    (work / 'plan.json').write_text(json.dumps(p))                    # what the cut-off split had written
    env.log.write_text('')
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'split cut off' in r.stdout
    assert json.load(open(work / 'plan.json'))['pieces']['P0']['keep'] != ['P0']
    assert 'split_in_progress' not in json.load(open(env.dir / 'pipeline_state.json'))
    gens = [c['argv'] for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'gen']
    assert ['gen', 'config.json', 'pieces', 'P0'] in gens


def test_a_rekeep_cut_off_midway_is_undone_when_the_driver_starts(env, monkeypatch):
    # q259 (2026-11-17 09:35): the driver was stopped after carve.py rekeep wrote the new plan and before gen and the
    # driver recorded it; the next run stopped at gen ("its input plan changed ... publishing has started")
    _overlap_carve(env, monkeypatch)
    assert run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure').returncode == 0
    work = env.dir / 'carve_work'
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['rekeep_in_progress'] = {'plan_hash': CP.hash_paths([str(work / 'plan.json')]), 'at': 'x'}
    (env.dir / 'pipeline_state.json').write_text(json.dumps(st))
    (work / 'plan.pre_rekeep.json').write_bytes((work / 'plan.json').read_bytes())
    p = json.load(open(work / 'plan.json'))
    p['pieces']['P0']['keep'] = ['P0']
    (work / 'plan.json').write_text(json.dumps(p))                    # what the cut-off rekeep had written
    r = run(env, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'rekeep cut off' in r.stdout
    assert json.load(open(work / 'plan.json'))['pieces']['P0']['keep'] != ['P0']
    assert 'rekeep_in_progress' not in json.load(open(env.dir / 'pipeline_state.json'))
    assert (work / 'plan.json.cut_off_rekeep').exists()


def test_a_split_records_itself_while_it_runs():
    p = object.__new__(CP.Pipeline)
    assert hasattr(p, 'recover_interrupted_split')


def test_a_fast_piece_a_little_over_memory_with_few_imports_is_tried_unsplit_first():
    # q153: all 331 pieces measured over 7,150 MiB (to 8,634) were accepted, importing <= 119 statements; its memory
    # kills were of slow pieces. q154 (2026-11-10): GramData.Block3.gram, 7 s at ~7,450 MiB but importing 709 entry
    # statements, was memory-killed 4 times, and three splits only made it import more
    p = object.__new__(CP.Pipeline)
    p.p, p.state = {}, {}
    times = {'piece:G': _tm(7.3, 7444), 'piece:S': _tm(40, 7300), 'piece:H': _tm(5, CP.TRY_UNSPLIT_RSS + 1),
             'piece:F': _tm(5, 6900), 'piece:Gram': _tm(7.3, 7444), 'statement:G': _tm(3, 7444)}
    plan = {'pieces': {'G': {'imports': ['a'] * 15}, 'S': {}, 'H': {}, 'F': {},
                       'Gram': {'imports': ['e%d' % i for i in range(709)]}}}
    assert p.trying_pieces(times, plan) == {'G'}
    assert p.trying_pieces() == set() and p.trying_pieces(times) == set()
    p.p = {'try_unsplit_rss': 0}
    assert p.trying_pieces(times, plan) == set()
    p.p = {'piece_rss_limit': 7500}
    assert p.trying_pieces(times, plan) == set()


def test_a_piece_still_over_memory_with_many_imports_tells_the_person_to_group_them():
    p = object.__new__(CP.Pipeline)
    plan = {'pieces': {'Gram': {'keep': ['Gram'], 'imports': ['e%d' % i for i in range(709)]}}}
    tried = {'Gram': {'secs': 11.6, 'rss_mib': 7451, 'parts': 2, 'memory_rounds': CP.MAX_MEMORY_ROUNDS}}
    auto, manual = p.memory_triage(plan, {}, [('piece:Gram', 7444, 7.3)], tried)
    assert not auto and 'imports 709 statements' in manual[0] and 'intermediate statements' in manual[0]


def test_calibrate_pieces_sends_a_fast_piece_over_memory_instead_of_splitting_it(env, monkeypatch):
    _overlap_carve(env, monkeypatch, pieces={'P0': (10, 40), 'P1': (40, 30)})
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        t['piece:P0'] = _tm(7, 7444)
        (work / f).write_text(json.dumps(t))
    r = run(env, *ARGS_NEW, '--publish', '--stop-after', 'measure')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'piece:P0' in json.load(open(env.dir / 'publish' / 'release.json'))['pieces']
    assert not [c for c in calls(env) if c.get('tool') == 'carve' and c['argv'][0] == 'split-piece']


def test_wait_timeout_on_an_old_run_prints_a_handoff_command(tmp_path, monkeypatch, capsys):
    # q249 (2026-11-11): re-armed --wait 100 on a 1,900-module rebuild, ~$1.10 a wake, its brief's
    # "Long waits" rule notwithstanding; the nudge goes where the agent reads it every wake
    cp = _cp()
    log = tmp_path / 'logs' / 'driver.log'
    log.parent.mkdir(parents=True)
    log.write_text('== detached 2026-10-28 22:51:00 run r1\n== step build\n')
    monkeypatch.setattr(cp, 'unit_active', lambda unit: True)
    monkeypatch.setenv('HEADLESS_AGENT_NAME', 'q999-test')
    assert cp.wait(_wait_args(tmp_path, 0)) == 4
    out = capsys.readouterr().err
    assert '== HAND OFF THIS WAIT' in out
    assert 'add q999-test --brief RECORDS/WRAPUP.md --until-inactive %s' % cp.unit_name(str(tmp_path)) in out
    assert "--until-log %s '^== driver exit'" % log in out and out.rstrip().endswith('--auto')


def test_handoff_nudge_waits_for_a_run_older_than_one_and_a_half_waits(tmp_path):
    cp = _cp()
    text = '== detached 2026-11-11 06:00:00 run r1\n'
    t0 = cp.time.mktime(cp.time.strptime('2026-11-11 06:00:00', '%Y-%m-%d %H:%M:%S'))
    assert cp.handoff_nudge(str(tmp_path), text, 'build', 100, now=t0 + 149 * 60) is None
    n = cp.handoff_nudge(str(tmp_path), text, 'build', 100, now=t0 + 151 * 60)
    assert n and '2 h 31 min old, on build' in n
    assert cp.handoff_nudge(str(tmp_path), text, 'build', 10, now=t0 + 59 * 60) is None   # floor of an hour
    assert cp.handoff_nudge(str(tmp_path), 'no detached line\n', 'build', 0) is None


# ---- foreign packages reach the fetch step (q244) --------------------------------------------------
# q244 (ClassFieldTheory): `--fetch` stopped on the foreign package; workers ran
# `oai_fetch.py DIR/src ROOT --commit C --foreign <checkout>/Lean4` by hand, then resumed.

def test_foreign_checkouts_reach_oai_fetch(env):
    co = env.tmp / 'cft' / 'Lean4'
    co.mkdir(parents=True)
    r = run(env, *ARGS, '--fetch', '--commit', 'c' * 40, '--foreign', str(co), '--stop-after', 'fetch')
    assert r.returncode == 0, r.stdout + r.stderr
    argv = [c['argv'] for c in calls(env) if c.get('tool') == 'oai_fetch'][0]
    assert argv[argv.index('--foreign') + 1] == str(co) and argv[argv.index('--commit') + 1] == 'c' * 40
    assert json.load(open(env.dir / 'pipeline.json'))['foreign'] == [str(co)]


def test_foreign_key_added_to_pipeline_json_reaches_a_resumed_fetch(env, monkeypatch):
    monkeypatch.setenv('STUB_FAIL', 'oai_fetch ' + str(env.dir / 'src'))
    r = run(env, *ARGS, '--fetch', '--stop-after', 'fetch')
    assert r.returncode == 1
    pj = json.load(open(env.dir / 'pipeline.json'))
    pj['foreign'] = ['~/no-such-checkout-a', str(env.tmp / 'b')]
    json.dump(pj, open(env.dir / 'pipeline.json', 'w'))
    monkeypatch.delenv('STUB_FAIL')
    env.log.write_text('')
    assert run(env, '--stop-after', 'fetch').returncode == 0
    argv = [c['argv'] for c in calls(env) if c.get('tool') == 'oai_fetch'][0]
    got = [argv[i + 1] for i, a in enumerate(argv) if a == '--foreign']
    assert got == [os.path.expanduser('~/no-such-checkout-a'), str(env.tmp / 'b')]


# ---- a patch's `why` text is not an input (q361) ---------------------------------------------------
# q361: only a `why` changed in patches.json; filter_patches went stale, re-ported (dropping --keep-port)
# and all 1025 modules rebuilt (~2.5 h).

P1 = [{'old': 'a', 'new': 'b', 'count': 1, 'route': 'modules', 'why': 'first reason'}]


def test_editing_only_a_patch_why_reruns_nothing(env):
    extra = _patches_setup(env, json.dumps(P1))
    (env.dir / 'port_patches.json').write_text(json.dumps(P1))
    assert run(env, *ARGS, *extra).returncode == 0
    (env.tmp / 'patches.json').write_text(json.dumps([dict(P1[0], why='a better reason')], indent=2))
    (env.dir / 'port_patches.json').write_text(json.dumps([dict(P1[0], why='a better reason')]))
    env.log.write_text('')
    r = run(env)
    assert r.returncode == 0, r.stdout + r.stderr
    assert tools_called(env) == [] and 'stale' not in r.stdout, (tools_called(env), r.stdout)


@pytest.mark.parametrize('key,value', [('new', 'c'), ('count', 2), ('route', 'single'), ('old', 'z'),
                                       ('allow_drop', True)])
def test_editing_what_a_patch_does_still_reruns_filter_patches(env, key, value):
    extra = _patches_setup(env, json.dumps(P1))
    assert run(env, *ARGS, *extra).returncode == 0
    (env.tmp / 'patches.json').write_text(json.dumps([dict(P1[0], **{key: value})]))
    env.log.write_text('')
    r = run(env, '--stop-after', 'filter_patches')
    assert r.returncode == 0, r.stdout + r.stderr
    assert tools_called(env) == [('carve_prep', 'filter-patches')] and 'stale: filter_patches' in r.stdout


def test_a_why_only_change_to_port_patches_leaves_the_port(env):
    extra = _patches_setup(env, json.dumps(P1))
    (env.dir / 'port_patches.json').write_text(json.dumps(P1))
    assert run(env, *ARGS, *extra).returncode == 0
    (env.dir / 'port_patches.json').write_text(json.dumps([dict(P1[0], why='other')]))
    env.log.write_text('')
    assert run(env).returncode == 0 and tools_called(env) == []
    (env.dir / 'port_patches.json').write_text(json.dumps([dict(P1[0], new='c')]))
    r = run(env, '--stop-after', 'port')
    assert r.returncode == 0 and any(c[0] == 'oai_port_modules' for c in tools_called(env)), r.stdout


def test_a_byte_hash_recorded_before_the_rule_is_kept_when_the_file_is_unchanged(env):
    # a carve recorded with the old whole-file hash: an --upgrade must not call it stale, and from then on a
    # `why` edit is free too
    sys.path.insert(0, ROOT)
    from p2mlib import carvepipeline as CP
    extra = _patches_setup(env, json.dumps(P1))
    (env.dir / 'port_patches.json').write_text(json.dumps(P1))
    assert run(env, *ARGS, *extra).returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['steps']['filter_patches']['in']['patches file'] = CP.hash_paths([str(env.tmp / 'patches.json')])
    st['steps']['port']['in']['filter_patches'] = CP.hash_paths([str(env.dir / 'port_patches.json')])
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    env.log.write_text('')
    assert run(env).returncode == 0 and tools_called(env) == []
    (env.tmp / 'patches.json').write_text(json.dumps([dict(P1[0], why='edited')]))
    r = run(env)
    assert r.returncode == 0 and tools_called(env) == [], (tools_called(env), r.stdout)


def test_a_byte_hash_recorded_before_the_rule_still_sees_an_edit(env):
    sys.path.insert(0, ROOT)
    from p2mlib import carvepipeline as CP
    extra = _patches_setup(env, json.dumps(P1))
    assert run(env, *ARGS, *extra).returncode == 0
    st = json.load(open(env.dir / 'pipeline_state.json'))
    st['steps']['filter_patches']['in']['patches file'] = CP.hash_paths([str(env.tmp / 'patches.json')])
    json.dump(st, open(env.dir / 'pipeline_state.json', 'w'))
    (env.tmp / 'patches.json').write_text(json.dumps([dict(P1[0], new='c')]))
    env.log.write_text('')
    r = run(env, '--stop-after', 'filter_patches')
    assert r.returncode == 0 and tools_called(env) == [('carve_prep', 'filter-patches')], r.stdout


def test_patches_hash_ignores_why_and_formatting_only():
    sys.path.insert(0, ROOT)
    from p2mlib import carvepipeline as CP
    h = CP.patches_text_hash
    assert h(json.dumps(P1)) == h(json.dumps([dict(P1[0], why='x')], indent=1, ensure_ascii=False))
    assert h(json.dumps(P1)) != h(json.dumps([dict(P1[0], new='c')]))
    assert h(json.dumps(P1)) != h(json.dumps(P1 + P1))                  # order and number count
    assert h('not json') != h('not json either')                        # unreadable: its bytes


# ---- the import parser's 1 MiB cap on imported sources (q361) -------------------------------------
# q361: every item importing Def_EditApproximation (1,425,670 bytes) failed "Source too large for import
# parser: 1425670 bytes (max 1048576)", after a ~2.5 h build; no carve change helps.

BIG = 1048576 + 1


def test_a_target_importing_a_bundle_over_the_cap_stops_at_inputs(env):
    (env.ws / 'Definitions' / 'Def_A.lean').write_text('-' * BIG)
    r = run(env, *ARGS)
    assert r.returncode == 1 and "step 'inputs'" in r.stderr, r.stderr
    assert 'Definitions.Def_A' in r.stderr and '1048577' in r.stderr and 'import parser' in r.stderr
    assert not any(c[0] in ('oai_port_modules', 'oai_build_modules') for c in tools_called(env))


def test_the_cap_follows_imports_of_bundles_and_statements(env):
    (env.ws / 'Definitions' / 'Def_A.lean').write_text('import Mathlib\nimport Theorems.Thm_Q\n')
    (env.ws / 'Theorems' / 'Thm_Q.lean').write_text('import Definitions.Def_Big\n')
    (env.ws / 'Definitions' / 'Def_Big.lean').write_text('-' * BIG)
    r = run(env, *ARGS, '--stop-after', 'inputs')
    assert r.returncode == 1 and 'Definitions.Def_Big' in r.stderr, r.stderr
    assert 'Definitions.Def_A' in r.stderr          # the chain that reaches it


def test_a_bundle_exactly_at_the_cap_passes(env):
    (env.ws / 'Definitions' / 'Def_A.lean').write_text('-' * 1048576)
    assert run(env, *ARGS, '--stop-after', 'inputs').returncode == 0


def test_an_external_theorem_importing_a_bundle_over_the_cap_stops_before_the_build(env):
    (env.ws / 'Theorems' / 'Thm_E.lean').write_text('import Definitions.Def_Big\n')
    (env.ws / 'Definitions' / 'Def_Big.lean').write_text('-' * BIG)
    r = run(env, *ARGS, '--config-set', json.dumps({'external_theorems': {'E': 'Theorems.Thm_E'}}),
            '--stop-after', 'config')
    assert r.returncode == 1 and 'Definitions.Def_Big' in r.stderr, r.stderr
    assert not any(c[0] == 'oai_build_modules' for c in tools_called(env))


def test_oversized_imports_lists_each_big_file_once_with_its_chain(tmp_path):
    sys.path.insert(0, ROOT)
    from p2mlib import carvepipeline as CP
    (tmp_path / 'Definitions').mkdir()
    (tmp_path / 'Theorems').mkdir()
    (tmp_path / 'Theorems' / 'Thm_T.lean').write_text('import Definitions.Def_A\nimport Definitions.Def_B\n')
    (tmp_path / 'Definitions' / 'Def_A.lean').write_text('import Definitions.Def_B\n')
    (tmp_path / 'Definitions' / 'Def_B.lean').write_text('x' * 60)
    assert CP.oversized_imports(str(tmp_path), ['Theorems.Thm_T'], cap=50) == [
        ('Definitions.Def_B', 60, ['Theorems.Thm_T', 'Definitions.Def_B'])]
    assert CP.oversized_imports(str(tmp_path), ['Theorems.Thm_T', 'Definitions.Missing'], cap=60) == []


def test_whole_mathlib_flag_reads_the_whole_header(tmp_path):
    # GRHLean (2026-11-27): a 438-import header passed the 20,000-byte head mid-line, so
    # `import Mathlib.Topology.LocalAtTarget` read as `import Mathlib`
    f = tmp_path / 'Def_X.lean'
    long = ''.join('import Mathlib.Some.Module%04d\n' % i for i in range(800))
    f.write_text(long + 'import Definitions.Def_Y\n\nnamespace X\nend X\n')
    assert len(long) > 20000
    assert not CP.imports_whole_mathlib(str(f))
    f.write_text(long + 'import Mathlib\n\ndef x := 1\n')
    assert CP.imports_whole_mathlib(str(f))
    f.write_text('import Mathlib.Data.Nat.Basic\n\n-- import Mathlib\ndef x := 1\n')
    assert not CP.imports_whole_mathlib(str(f))


def test_times_path_is_stored_absolute_since_the_detached_driver_runs_in_the_carve_dir(tmp_path, monkeypatch):
    # q807: `--times carve-se/times.jsonl` given from the carve's parent was stored as given; the detached
    # unit runs with WorkingDirectory=the carve dir, so `extdefs` looked for carve-se/carve-se/times.jsonl
    cp = _cp()
    (tmp_path / 'carve-se').mkdir()
    (tmp_path / 'carve-se' / 'times.jsonl').write_text('{"module": "Solutions.F.A", "build_s": 1.0}\n')
    monkeypatch.chdir(tmp_path)
    a = cp.parse(['carve-se', '--native', '--folder', 'F', '--root-module', 'Solutions.F.Main',
                  '--target', 'F.goal', '--bundle-prefix', 'F', '--times', 'carve-se/times.jsonl'])
    a.dir = os.path.abspath(a.dir)
    p = cp.load_params(a)
    want = str(tmp_path / 'carve-se' / 'times.jsonl')
    assert p['times'] == want
    assert json.load(open(tmp_path / 'carve-se' / 'pipeline.json'))['times'] == want


def test_detached_argv_carries_the_absolute_times_path(tmp_path, monkeypatch):
    cp = _cp()
    monkeypatch.chdir(tmp_path)
    argv = ['carve-se', '--native', '--times', 'carve-se/times.jsonl', '--detach']
    a = cp.parse(argv)
    want = str(tmp_path / 'carve-se' / 'times.jsonl')
    assert cp.absolute_args(argv, a) == ['carve-se', '--native', '--times', want, '--detach']
    argv2 = ['carve-se', '--times=carve-se/times.jsonl']
    assert cp.absolute_args(argv2, cp.parse(argv2)) == ['carve-se', '--times=' + want]


def test_module_privacy_is_on_for_a_new_port_and_never_changes_an_existing_one(env):
    # 2026-12-23: a port rule added overnight reached TateDivisors when its agent took a new snapshot: a patch no
    # longer matched, and 3,589 modules were ported and built again (~5 h). A rule that changes a port's text is a
    # parameter, stored when the carve starts
    assert run(env, *ARGS_NEW, '--stop-after', 'config').returncode == 0
    assert json.load(open(env.dir / 'pipeline.json'))['module_privacy'] == 'on'
    assert json.load(open(env.dir / 'pipeline.json'))['aux_proofs'] == 'on'
    port = [c['argv'] for c in calls(env) if c.get('tool') == 'oai_port_modules'][-1]
    assert port[port.index('--module-privacy') + 1] == 'on' and port[port.index('--aux-proofs') + 1] == 'on'
    p = json.load(open(env.dir / 'pipeline.json'))
    del p['module_privacy'], p['aux_proofs']                                              # a carve started before the rule
    (env.dir / 'pipeline.json').write_text(json.dumps(p))
    assert run(env, '--upgrade', '--redo', 'port', '--stop-after', 'config').returncode == 0
    port = [c['argv'] for c in calls(env) if c.get('tool') == 'oai_port_modules'][-1]
    assert '--module-privacy' not in port and '--aux-proofs' not in port and 'module_privacy' not in json.load(open(env.dir / 'pipeline.json'))


# ---- bundle_rss_limit: a bundle over the memory limit, or without a figure, is never published (q685) ----

def _bundle_rss(env, **rss):
    """Give the measured bundles these peaks (None: no figure)."""
    work = env.dir / 'carve_work'
    for f in ('times.json', 'times.orig.json'):
        t = json.load(open(work / f))
        for n, r in rss.items():
            t['bundle:' + n] = dict(_tm(20, r), rss_private_mib=r - 5000) if r else _t(20)
        (work / f).write_text(json.dumps(t))


def _set_params(env, **kw):
    p = env.dir / 'pipeline.json'
    p.write_text(json.dumps(dict(json.load(open(p)), **kw)))


def _publishers(env):
    log = env.log.read_text() if env.log.exists() else ''
    return [l for l in log.splitlines() if l.startswith('systemd-run') or ('"split_run"' in l and '--go' in l)]


def test_bundle_memory_lists_what_is_over_and_what_has_no_figure():
    plan = _plan({'B0': 5, 'B1': 5, 'B2': 5, 'B3': 5, 'Old': 5, 'Ex': 5})
    times = {'bundle:B0': _tm(5, 9000), 'bundle:B1': _tm(5, 9001), 'bundle:B2': _t(5), 'bundle:B3': _tm(5, 100, ok=False),
             'bundle:Old': _tm(5, 13000), 'bundle:Ex': _tm(5, 12000)}
    assert CP.bundle_memory(plan, times, 9000, frozen=['Old'], accepted=['bundle:Ex']) == (
        [('bundle:B1', 9001)], ['bundle:B2', 'bundle:B3'])
    assert CP.bundle_memory(plan, times, 9000)[0][0] == ('bundle:Old', 13000)      # heaviest first


@pytest.mark.parametrize('rss,why', [(13000, 'over: bundle:B1 peaks at 13000 MiB'), (None, 'no memory figure: bundle:B1')])
@pytest.mark.parametrize('mode', ['overlap', 'classic'])
def test_a_bundle_over_the_memory_limit_or_unmeasured_stops_before_anything_is_published(env, monkeypatch, rss, why, mode):
    # q685 (2026-12-28): calibration judges the memory of pieces only; a bundle measured at 13,000 MiB passed silently
    args = ARGS_NEW if mode == 'overlap' else ARGS
    _overlap_carve(env, monkeypatch)
    _bundle_rss(env, B0=7000, B1=rss)
    assert run(env, *args, '--stop-after', 'order').returncode == 0
    _set_params(env, bundle_rss_limit=9000, stream_bundles=False)
    r = run(env, '--publish')
    assert r.returncode == 1 and "step 'calibrate'" in r.stderr and why in r.stderr, r.stdout + r.stderr
    assert 'bundle:B0' not in r.stderr and _publishers(env) == []
    # a person excuses that bundle: the run goes on
    _set_params(env, accept_bundle_rss=['bundle:B1'])
    r = run(env, '--publish')
    assert r.returncode == 0, r.stdout + r.stderr
    assert _publishers(env)


def test_a_bundle_over_the_memory_limit_only_warns_without_the_setting(env, monkeypatch):
    _overlap_carve(env, monkeypatch)
    _bundle_rss(env, B0=7000, B1=13000)
    r = run(env, *ARGS_NEW, '--publish', '--no-stream-bundles')
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'WARNING: 1 unpublished bundle(s) peak over' in r.stderr and 'bundle:B1 13000 MiB' in r.stderr


@pytest.mark.parametrize('rss', [13000, None])
def test_the_streaming_measure_holds_a_bundle_over_the_memory_limit_and_its_importers(env, monkeypatch, rss):
    plan = _overlap_carve(env, monkeypatch, bundles={'B0': (55, 20), 'B1': (55, 20), 'B2': (55, 20)})
    plan['bundles'][2]['imports'] = ['B1']
    (env.dir / 'carve_work' / 'plan.json').write_text(json.dumps(plan))
    _bundle_rss(env, B0=7000, B1=rss, B2=7000)
    assert run(env, *ARGS_NEW, '--stop-after', 'order').returncode == 0
    _set_params(env, bundle_rss_limit=9000)
    r = run(env, '--publish')
    assert r.returncode == 1 and "step 'calibrate'" in r.stderr and 'bundle:B1' in r.stderr, r.stdout + r.stderr
    items = json.load(open(env.dir / 'publish' / 'release.json'))['items']
    assert 'bundle:B0' in items and 'bundle:B1' not in items and 'bundle:B2' not in items
    assert [b['name'] for b in json.load(open(env.dir / 'published' / 'plan.json'))['bundles']] == ['B0']


@pytest.mark.parametrize('step', ['publish_early', 'publish'])
def test_the_publishing_steps_judge_bundle_memory_themselves(tmp_path, monkeypatch, step):
    # calibrate may have passed on an earlier plan or before the limit was set
    p = object.__new__(CP.Pipeline)
    p.d, p.p, p.state = str(tmp_path), {'go': True, 'bundle_rss_limit': 9000}, {'steps': {}}
    (tmp_path / 'publish').mkdir()
    (tmp_path / 'publish' / 'plan.json').write_text('{}')
    (tmp_path / 'publish' / 'run_early.json').write_text('{}')
    marked = []
    p.mark_publishing = marked.append
    p.publisher_running = lambda: False
    call = p.publish_early_now if step == 'publish_early' else p.step_publish
    p.calibrate_inputs = lambda: ({}, _plan({'B': 5}), {'bundle:B': dict(_tm(5, 9500), rss_private_mib=4000)}, [], None)
    with pytest.raises(CP.StepFailed, match="step '%s'.*\n.*bundle:B peaks at 9500" % step):
        call()
    # a record from before the limit was set: its peak may read too low, so it is no figure, even under the limit
    p.calibrate_inputs = lambda: ({}, _plan({'B': 5}), {'bundle:B': _tm(5, 7000)}, [], None)
    with pytest.raises(CP.StepFailed, match='no memory figure: bundle:B'):
        call()
    p.calibrate_inputs = lambda: None                           # nothing measured at all
    with pytest.raises(CP.StepFailed, match='nothing was measured'):
        call()
    assert marked == [] and not (tmp_path / 'published').exists()
