"""carve_measure.py's state files (atomic writes, truncated-file recovery) and its import-closure report.

q149 / oaiq-106 (2026-11): a disk-full crash cut work/times.json mid-entry (888 KB); and every bundle the
platform published had an import closure (the .olean bytes of its transitive Solutions/Definitions/
Theorems imports) of at most 0.74 GB, while D186 at 0.87 GB timed out 30+ times.
"""
import json
import os

import pytest

from conftest import fake_olean


def _obj(tmp_path, plan):
    import carve_measure as M
    m = object.__new__(M.Measure)
    for x in ('lib', 'sol', 'work', 'olean', 'stage', 'chk', 'ws'):
        (tmp_path / x).mkdir(exist_ok=True)
    m.lib, m.sol, m.olean, m.stage, m.chk = (str(tmp_path / x) for x in ('lib', 'sol', 'olean', 'stage', 'chk'))
    m.d, m.ws, m.lean_ws = str(tmp_path), str(tmp_path / 'ws'), str(tmp_path)
    m.cfg = {'work': str(tmp_path / 'work')}
    m.plan, m.ext, m.times, m.repairs, m.edges = plan, set(), {}, {}, {}
    m.times_path = str(tmp_path / 'work' / 'times.json')
    m.rp_path = str(tmp_path / 'work' / 'repairs.json')
    m.edges_path = str(tmp_path / 'work' / 'edges.json')
    m.bundle_names = [b['name'] for b in plan.get('bundles', [])]
    m.allow_false = False
    m.env = lambda: {}
    return M, m


def _olean(root, module, size):
    p = os.path.join(str(root), *module.split('.')) + '.olean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'wb') as f:
        f.write(b'\0' * size)
    return p


# ------------------------------------------------------------- atomic state files

def test_write_json_replaces_the_file_whole_and_leaves_no_temporary(tmp_path):
    import carve_measure as M
    p = tmp_path / 'times.json'
    M.write_json(str(p), {'bundle:B': {'secs': 1.0}}, indent=1)
    assert json.loads(p.read_text()) == {'bundle:B': {'secs': 1.0}}
    assert os.listdir(tmp_path) == ['times.json']


def test_a_write_that_fails_midway_keeps_the_previous_file(tmp_path):
    # q149: a disk-full crash during json.dump left times.json cut mid-entry; writing to a temporary
    # file and renaming it keeps the last complete file whatever happens mid-write
    import carve_measure as M
    p = tmp_path / 'times.json'
    M.write_json(str(p), {'bundle:A': {'secs': 1.0}})
    with pytest.raises(TypeError):
        M.write_json(str(p), {'bundle:A': {'secs': 1.0}, 'bundle:B': object()})
    assert json.loads(p.read_text()) == {'bundle:A': {'secs': 1.0}}
    assert os.listdir(tmp_path) == ['times.json']


def test_a_truncated_state_file_keeps_its_complete_entries_and_the_original(tmp_path, capsys):
    import carve_measure as M
    p = tmp_path / 'times.json'
    full = json.dumps({'bundle:A': {'secs': 1.0, 'ok': True, 'errors': []},
                       'bundle:B': {'secs': 2.0, 'ok': True, 'errors': ['x, y: "z"}']},
                       'bundle:C': {'secs': 3.0, 'ok': False, 'errors': []}}, indent=1)
    cut = full[:full.index('"bundle:C"') + 30]                 # cut mid-entry, as the disk-full crash did
    p.write_text(cut)
    got = M.load_json(str(p), {})
    assert got == {'bundle:A': {'secs': 1.0, 'ok': True, 'errors': []},
                   'bundle:B': {'secs': 2.0, 'ok': True, 'errors': ['x, y: "z"}']}}
    assert (tmp_path / 'times.json.truncated').read_text() == cut      # the original, kept
    assert json.loads(p.read_text()) == got                            # repaired in place
    err = capsys.readouterr().err
    assert 'times.json' in err and 'times.json.truncated' in err and '2 complete entries' in err
    # a second truncation never overwrites the first original
    p.write_text(cut)
    M.load_json(str(p), {})
    assert (tmp_path / 'times.json.truncated.1').read_text() == cut


def test_a_missing_state_file_is_the_default_and_an_unreadable_one_stops_with_the_repair(tmp_path):
    import carve_measure as M
    assert M.load_json(str(tmp_path / 'none.json'), {}) == {}
    bad = tmp_path / 'edges.json'
    bad.write_text('[1, 2')                                    # not an object: nothing to recover
    with pytest.raises(SystemExit) as e:
        M.load_json(str(bad), {})
    assert 'edges.json' in str(e.value) and 'partial entry' in str(e.value)


def test_recover_object_stops_at_the_first_incomplete_entry():
    import carve_measure as M
    assert M.recover_object('{\n "a": [1],\n "b": {"c": "d"},\n "e": ["f", "g') == {'a': [1], 'b': {'c': 'd'}}
    assert M.recover_object('{\n "a": 1,\n "b"') == {'a': 1}
    assert M.recover_object('{') == {}
    assert M.recover_object('[1]') is None


def test_run_all_writes_times_json_atomically(tmp_path, monkeypatch):
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {}, 'pieces': {}, 'external': []}
    M, m = _obj(tmp_path, plan)
    writes = []
    real = M.write_json
    monkeypatch.setattr(M, 'write_json', lambda path, obj, **kw: writes.append(os.path.basename(path)) or real(path, obj, **kw))
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    m.measure = lambda item, env, force, repair: {'secs': 1.0, 'ok': True, 'errors': []}
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    assert m.run_all()
    assert 'times.json' in writes and 'false_edges.json' in writes
    assert json.load(open(m.times_path))['bundle:A']['ok']


# ------------------------------------------------------------- the import closure

def test_import_closure_sums_the_transitive_carve_and_published_oleans_once_each(tmp_path):
    # Mathlib is not counted; a module reached twice (a diamond) counts once; the item's own .olean
    # is not part of its closure; a published module's .olean may sit in the workspace build
    M, m = _obj(tmp_path, {'bundles': []})
    lib = tmp_path / 'lib'
    (lib / 'Def_A.lean').write_text('import Mathlib\n')
    (lib / 'Def_B.lean').write_text('import Mathlib\nimport Definitions.Def_A\nimport Theorems.Thm_P\n')
    (lib / 'Def_C.lean').write_text('import Definitions.Def_A\n')
    (lib / 'Def_D.lean').write_text('import Mathlib\nimport Definitions.Def_B\nimport Definitions.Def_C\n')
    (tmp_path / 'ws' / 'Theorems').mkdir()
    (tmp_path / 'ws' / 'Theorems' / 'Thm_P.lean').write_text('import Mathlib\nimport Solutions.F.Base\n')
    (tmp_path / 'ws' / 'Solutions' / 'F').mkdir(parents=True)
    (tmp_path / 'ws' / 'Solutions' / 'F' / 'Base.lean').write_text('import Mathlib\n')
    for mod, size in (('Definitions.Def_A', 100), ('Definitions.Def_B', 20), ('Definitions.Def_C', 3),
                      ('Definitions.Def_D', 5000)):
        _olean(tmp_path / 'olean', mod, size)
    wb = tmp_path / 'ws' / '.lake' / 'build' / 'lib' / 'lean'
    _olean(wb, 'Theorems.Thm_P', 400)
    _olean(wb, 'Solutions.F.Base', 7000)
    _olean(wb, 'Mathlib', 10 ** 6)
    m.item_files = lambda kind, n: (str(lib / ('Def_%s.lean' % n)), 'Definitions.Def_' + n)
    r = m.import_closure('bundle:D')
    assert r == {'closure_bytes': 100 + 20 + 3 + 400 + 7000, 'closure_modules': 5}
    assert m.import_closure('bundle:A') == {'closure_bytes': 0, 'closure_modules': 0}


def test_import_closure_reports_modules_without_an_olean(tmp_path):
    M, m = _obj(tmp_path, {'bundles': []})
    lib = tmp_path / 'lib'
    (lib / 'Def_A.lean').write_text('import Mathlib\n')
    (lib / 'Def_B.lean').write_text('import Definitions.Def_A\nimport Definitions.Def_Gone\n')
    _olean(tmp_path / 'olean', 'Definitions.Def_A', 10)
    m.item_files = lambda kind, n: (str(lib / ('Def_%s.lean' % n)), 'Definitions.Def_' + n)
    assert m.import_closure('bundle:B') == {'closure_bytes': 10, 'closure_modules': 2, 'closure_missing': 1}


def test_a_pieces_closure_is_its_verifier_form_files(tmp_path):
    # the verifier compiles solution + statement together: the closure is the Chk file's imports
    M, m = _obj(tmp_path, {'bundles': [], 'stubs': {'A.t': {}}, 'statement_suffix': ''})
    (tmp_path / 'chk' / 'Chk_A_t.lean').write_text('import Mathlib\nimport Definitions.Def_S\nimport Theorems.Thm_U\n')
    (tmp_path / 'lib' / 'Def_S.lean').write_text('import Mathlib\n')
    (tmp_path / 'lib' / 'Thm_U.lean').write_text('import Definitions.Def_S\n')
    _olean(tmp_path / 'olean', 'Definitions.Def_S', 30)
    _olean(tmp_path / 'olean', 'Theorems.Thm_U', 4)
    assert m.import_closure('piece:A.t') == {'closure_bytes': 34, 'closure_modules': 2}


def test_measure_records_the_closure_beside_the_time_also_when_cached(tmp_path):
    M, m = _obj(tmp_path, {'bundles': [{'name': 'B', 'imports': ['A'], 'nodes': ['x']}]})
    lib = tmp_path / 'lib'
    (lib / 'Def_A.lean').write_text('import Mathlib\n')
    src = lib / 'Def_B.lean'
    src.write_text('import Mathlib\nimport Definitions.Def_A\n')
    _olean(tmp_path / 'olean', 'Definitions.Def_A', 64)
    m.item_files = lambda kind, n: (str(lib / ('Def_%s.lean' % n)), 'Definitions.Def_' + n)
    m.apply_recorded = lambda s: None
    calls = []

    def run(path, module, env):
        calls.append(module)
        fake_olean(os.path.join(str(tmp_path / 'olean'), *module.split('.')) + '.olean')
        return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
    m.run = run
    m.times['bundle:B'] = r = m.measure('bundle:B', {})
    assert r['closure_bytes'] == 64 and r['closure_modules'] == 1 and r['secs'] == 1.0
    del m.times['bundle:B']['closure_bytes']                  # a record from before the closure report
    r = m.measure('bundle:B', {})
    assert len(calls) == 1 and r['closure_bytes'] == 64      # cached, and its closure filled in


def test_run_all_warns_on_a_closure_over_the_soft_limit_and_never_fails_on_it(tmp_path, monkeypatch, capsys):
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}, {'name': 'B', 'imports': [], 'nodes': ['y']}],
            'stubs': {}, 'pieces': {}, 'external': []}
    M, m = _obj(tmp_path, plan)
    assert M.CLOSURE_WARN_BYTES == 700 * 10 ** 6
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    big = {'A': 10 ** 8, 'B': 87 * 10 ** 7}
    m.measure = lambda item, env, force, repair: {'secs': 1.0, 'ok': True, 'errors': [],
                                                  'closure_bytes': big[item.split(':')[1]], 'closure_modules': 39}
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    assert m.run_all()
    out = capsys.readouterr().out
    warn = [l for l in out.split('\n') if l.lstrip().startswith('WARNING import closure')]
    assert len(warn) == 1 and 'bundle:B' in warn[0] and '0.87 GB' in warn[0] and '0.7 GB' in warn[0]
    summary = [l for l in out.split('\n') if l.startswith('import closure over 0.7 GB')]
    assert len(summary) == 1 and '1 item' in summary[0] and 'bundle:B 0.87 GB' in summary[0]
    assert out.rstrip().split('\n')[-1] != 'FAILED'
    assert json.load(open(m.times_path))['bundle:B']['closure_bytes'] == 87 * 10 ** 7


def test_only_measures_just_the_named_items(tmp_path, monkeypatch):
    # carve_pipeline measures the pieces bundles wait for first (q153)
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {'P': {'bundles': ['A']}, 'Q': {'bundles': ['A']}},
            'pieces': {'P': {'bundles': ['A'], 'imports': []}, 'Q': {'bundles': ['A'], 'imports': []}}, 'external': []}
    M, m = _obj(tmp_path, plan)
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    for n in plan['pieces']:
        open(m.item_files('piece', n)[0], 'w').write('-- %s\n' % n)
    seen = []
    m.measure = lambda item, env, force, repair: seen.append(item) or {'secs': 1.0, 'ok': True, 'errors': []}
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    assert m.scope(['piece'], {'piece:Q'}) == {'piece:Q'}
    assert m.run_all(kinds=['piece'], only={'piece:Q'})
    assert seen == ['piece:Q']
    assert json.load(open(os.path.join(m.cfg['work'], 'false_edges.json')))['orphaned_statements'] == []


# ------------------------------------------------------------- peak memory and parallel pieces

def test_run_lean_reports_this_process_own_peak_memory(tmp_path):
    # q153 (2026-11-08): pieces the verifier killed for memory peaked at 7,113-7,250 MiB locally, accepted ones at
    # <= 7,099; RUSAGE_CHILDREN's ru_maxrss is the largest child so far, so each run reads its own (os.wait4)
    import sys as _sys
    import carve_measure as M
    big = [_sys.executable, '-c', 'b = bytearray(300 * 2**20); print("big")']
    small = [_sys.executable, '-c', 'print("small")']
    rc, out, cpu, rss = M.run_lean(big, str(tmp_path), dict(os.environ))
    assert rc == 0 and 'big' in out and rss >= 300
    rc, out, cpu, rss2 = M.run_lean(small, str(tmp_path), dict(os.environ))
    # Linux counts the parent's own size in a spawned child's peak, so compare with the big run: a fixed limit
    # failed once pytest itself had grown past it (2026-12-23)
    assert rc == 0 and 'small' in out and rss2 < rss
    rc, out, _, _ = M.run_lean([_sys.executable, '-c', 'import sys; sys.stderr.write("e\\n"); sys.exit(3)'],
                               str(tmp_path), dict(os.environ))
    assert rc == 3 and 'e' in out


# maps 400 MiB of a file, drops the pages, then allocates 400 MiB: what a Lean run looks like when the machine is short of memory
DROPPED = '''import mmap, sys, time
f = open(sys.argv[1], "r+b"); m = mmap.mmap(f.fileno(), 0, prot=mmap.PROT_READ, flags=mmap.MAP_PRIVATE)
n = sum(m[i] for i in range(0, len(m), 4096)); time.sleep(1); m.madvise(mmap.MADV_DONTNEED)
b = bytearray(400 * 2**20); time.sleep(1); print("done")'''


def test_run_lean_with_peaks_counts_mapped_pages_the_kernel_dropped(tmp_path):
    # q685 (2026-12-28): 62 of 5,890 modules peaked 200 to 2,760 MiB too low by ru_maxrss
    import sys as _sys
    import carve_measure as M
    big = tmp_path / 'big.olean'
    big.write_bytes(b'x' * (400 * 2**20))
    args = [_sys.executable, '-c', DROPPED, str(big)]
    rc, out, _, plain = M.run_lean(args, str(tmp_path), dict(os.environ))
    peaks = {}
    rc2, out2, _, full = M.run_lean(args, str(tmp_path), dict(os.environ), peaks=peaks)
    assert (rc, rc2, out, out2) == (0, 0, 'done\n', 'done\n')
    assert peaks['private'] >= 400 and peaks['mapped'] >= 400
    assert full == peaks['private'] + peaks['mapped'] >= 800 and full >= peaks['maxrss'] + 150
    assert plain < full - 150                                    # without `peaks` nothing changes
    # below a wrapper that stays the parent (`lake env lean`): the child is the one measured
    peaks = {}
    M.run_lean([_sys.executable, '-c', 'import subprocess, sys; subprocess.run(sys.argv[1:])', *args], str(tmp_path),
               dict(os.environ), peaks=peaks)
    assert peaks['private'] >= 400 and peaks['mapped'] >= 400


def test_the_memory_parts_are_recorded_only_with_a_bundle_limit(tmp_path, monkeypatch):
    M, m = _obj(tmp_path, {'bundles': [], 'pieces': {'P': {}}, 'stubs': {}})
    (tmp_path / 'P.lean').write_text('')

    def lean(args, cwd, env=None, **kw):
        if kw:
            kw['peaks'].update(private=5615, mapped=8091, maxrss=11778)
        return 0, '', 177.0, 13706 if kw else 11778
    monkeypatch.setattr(M, 'run_lean', lean)
    r = m.run(str(tmp_path / 'P.lean'), None, {})[0]
    assert r['rss_mib'] == 11778 and not [k for k in r if k.startswith('rss_') and k != 'rss_mib']
    old = dict(r, key='k')
    assert not m.needs_rss('bundle:B', old) and not m.needs_rss('piece:P', old)
    m.full_peaks = True
    r = m.run(str(tmp_path / 'P.lean'), None, {})[0]
    assert (r['rss_mib'], r['rss_private_mib'], r['rss_mapped_mib'], r['rss_maxrss_mib']) == (13706, 5615, 8091, 11778)
    # records from before the limit was set are measured again, unless the verifier accepted the item
    assert not m.needs_rss('bundle:B', r)
    assert m.needs_rss('bundle:B', old) and m.needs_rss('statement:S', old) and m.needs_rss('piece:P', dict(old, secs=1))
    (tmp_path / 'publish').mkdir()
    (tmp_path / 'publish' / 'run_state.json').write_text(json.dumps({'bundle:B': {'state': 'live'}}))
    m.__dict__.pop('_live', None)
    assert not m.needs_rss('bundle:B', old) and m.needs_rss('statement:S', old)


def test_a_slow_piece_measured_before_peak_memory_was_recorded_is_measured_again(tmp_path):
    M, m = _obj(tmp_path, {'bundles': [], 'pieces': {'P': {}, 'Q': {}}, 'stubs': {}})
    old = {'secs': M.RSS_REMEASURE_SECS + 1, 'ok': True, 'key': 'k'}
    assert m.needs_rss('piece:P', old)
    assert not m.needs_rss('piece:P', dict(old, secs=M.RSS_REMEASURE_SECS - 1))     # fast pieces fit anyway
    assert not m.needs_rss('piece:P', dict(old, rss_mib=7000))
    assert not m.needs_rss('bundle:B', old)                                          # frozen at publish
    (tmp_path / 'publish').mkdir()
    (tmp_path / 'publish' / 'run_state.json').write_text(json.dumps({'piece:P': {'state': 'live'},
                                                                     'piece:Q': {'state': 'stop'}}))
    m.__dict__.pop('_live', None)
    assert not m.needs_rss('piece:P', old) and m.needs_rss('piece:Q', old)        # accepted: no peak needed


def test_pieces_of_a_wave_are_measured_in_parallel_and_the_rest_in_order(tmp_path, monkeypatch):
    import threading
    import time
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {n: {'bundles': ['A']} for n in 'PQRS'},
            'pieces': {n: {'bundles': ['A'], 'imports': []} for n in 'PQRS'}, 'external': []}
    M, m = _obj(tmp_path, plan)
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    for n in plan['pieces']:
        open(m.item_files('piece', n)[0], 'w').write('-- %s\n' % n)
    m.jobs = 3
    live, peak, order = [0], [0], []
    gate = threading.Lock()

    def measure(item, env, force, repair):
        order.append(item)
        with m.unlocked():                      # what run() does around Lean
            with gate:
                live[0] += 1
                peak[0] = max(peak[0], live[0])
            time.sleep(0.2)
            with gate:
                live[0] -= 1
        return {'secs': 1.0, 'ok': True, 'errors': []}
    m.measure = measure
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    assert m.run_all(kinds=['bundle', 'piece'])
    assert order[0] == 'bundle:A' and sorted(order[1:]) == ['piece:%s' % n for n in 'PQRS']
    assert peak[0] == 3
    assert set(json.load(open(m.times_path))) == {'bundle:A'} | {'piece:%s' % n for n in 'PQRS'}


def test_the_bundles_and_statements_of_a_wave_compile_side_by_side(tmp_path, monkeypatch):
    # q900 (2026-12-26): only pieces ran in parallel, so a batch of 300 ended with 100 statements one after the other
    import threading
    import time
    names = 'BCDE'
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['a']}] +
            [{'name': n, 'imports': ['A'], 'nodes': [n.lower()]} for n in names],
            'stubs': {}, 'pieces': {}, 'external': []}
    M, m = _obj(tmp_path, plan)
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    monkeypatch.setattr(M.leaninfo, 'olean_ok', os.path.exists)
    for n in 'A' + names:
        open(m.item_files('bundle', n)[0], 'w').write(('' if n == 'A' else 'import Definitions.Def_A\n') + 'def %s := 1\n' % n.lower())
    live, peak, order, gate = [0], [0], [], threading.Lock()

    def lean(args, cwd, env):
        with gate:
            live[0] += 1
            peak[0] = max(peak[0], live[0])
            order.append(os.path.basename(args[-1])[4:-5])
        time.sleep(0.2)
        with gate:
            live[0] -= 1
        open(args[args.index('-o') + 1], 'w').write('x')
        return 0, '', 1.0, 100
    monkeypatch.setattr(M, 'run_lean', lean)
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    m.jobs = 3
    assert m.run_all(kinds=['bundle'])
    assert order[0] == 'A' and sorted(order[1:]) == list(names) and peak[0] == 3


def _chain(tmp_path, monkeypatch):
    """Bundles A <- B <- C <- D with sources, and .olean files compiled elsewhere from the same sources."""
    names = 'ABCD'
    plan = {'bundles': [{'name': n, 'imports': [names[i - 1]] if i else [], 'nodes': [n.lower()]} for i, n in enumerate(names)],
            'stubs': {}, 'pieces': {}, 'external': []}
    M, m = _obj(tmp_path, plan)
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    monkeypatch.setattr(M.leaninfo, 'olean_ok', os.path.exists)
    far = tmp_path / 'far'
    for d in ('ol', 'src'):
        (far / d / 'Definitions').mkdir(parents=True)
    for i, n in enumerate(names):
        txt = ('import Definitions.Def_%s\n' % names[i - 1] if i else '') + 'def %s := 1\n' % n.lower()
        open(m.item_files('bundle', n)[0], 'w').write(txt)
        (far / 'src' / 'Definitions' / ('Def_%s.lean' % n)).write_text(txt)
        (far / 'ol' / 'Definitions' / ('Def_%s.olean' % n)).write_text('far ' + n)
    m.jobs = 3
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    return M, m, str(far / 'ol'), str(far / 'src')


def test_a_chain_of_bundles_is_measured_side_by_side_on_oleans_taken_from_another_machine(tmp_path, monkeypatch):
    # q888 (2026-12-24): 70 bundles in one import chain, each waiting ~10 minutes in the Lean queue: six an hour,
    # while an error sweep on the other machine had already compiled them all
    import threading
    import time
    M, m, ol, src = _chain(tmp_path, monkeypatch)
    live, peak, seen, gate = [0], [0], [], threading.Lock()

    def lean(args, cwd, env):
        out, name = args[args.index('-o') + 1], os.path.basename(args[-1])[4:-5]
        for x in M.EC.imports(open(args[-1]).read()):
            assert os.path.exists(m.olean_path(x)), (name, x)         # never missing while an importer compiles
        with gate:
            live[0] += 1
            peak[0] = max(peak[0], live[0])
            seen.append(name)
        time.sleep(0.2)
        with gate:
            live[0] -= 1
        open(out, 'w').write('here ' + name)
        return 0, '', 1.0, 100
    monkeypatch.setattr(M, 'run_lean', lean)
    assert sorted(m.take_oleans(ol, src)) == ['Definitions.Def_%s' % n for n in 'ABCD']
    from p2mlib import remotelean                      # an importer can be sent to the second machine as well
    assert remotelean._direct_imports(m.olean_path('Definitions.Def_B')) == ['Definitions.Def_A']
    assert m.run_all(kinds=['bundle'])
    assert sorted(seen) == list('ABCD') and peak[0] == 3               # each timed here once, three at a time
    for n in 'ABCD':
        assert open(m.olean_path('Definitions.Def_' + n)).read() == 'here ' + n
        assert m.times['bundle:' + n]['ok']
    seen.clear()
    assert m.run_all(kinds=['bundle']) and seen == []                  # all cached


def test_taken_oleans_of_another_text_are_not_used(tmp_path, monkeypatch):
    M, m, ol, src = _chain(tmp_path, monkeypatch)
    open(os.path.join(src, 'Definitions', 'Def_B.lean'), 'a').write('-- another text\n')
    assert m.take_oleans(ol, src) == ['Definitions.Def_A']             # C and D rest on B
    assert not os.path.exists(m.olean_path('Definitions.Def_C'))
    waves = M.C.publish_order(m.plan, m.ext)['waves']
    scope = m.scope(['bundle'])
    assert m.early(waves, scope) == ['bundle:A', 'bundle:B']
    open(m.item_files('bundle', 'A')[0], 'a').write('-- generated again\n')
    assert m.early(waves, scope) == ['bundle:A']                       # A's taken .olean is out of date


def test_taking_oleans_again_hashes_each_file_a_few_times_not_its_whole_chain(tmp_path, monkeypatch):
    # q900 (2026-12-26): 3,053 files in chains of 125, half of them measured: over 10 minutes, now 1
    M, m, ol, src = _chain(tmp_path, monkeypatch)
    monkeypatch.setattr(M, 'run_lean', lambda args, cwd, env: (open(args[args.index('-o') + 1], 'w').write('here'), (0, '', 1.0, 100))[1])
    assert m.run_all(kinds=['bundle'])
    calls, real = [], m.text_key
    monkeypatch.setattr(m, 'text_key', lambda p, seen=None: calls.append(seen is None) or real(p, seen))
    assert len(m.take_oleans(ol, src)) == 4 and not any(calls)         # always with the memo
    assert open(m.olean_path('Definitions.Def_A')).read() == 'here'    # measured here: kept


def test_a_cache_key_reads_each_file_once_while_it_is_unchanged(tmp_path, monkeypatch):
    # q900 (2026-12-26): each compile first read its closure again, up to 1,000 files, so one Lean ran at a time, not 14
    M, m, ol, src = _chain(tmp_path, monkeypatch)
    path = {n: m.item_files('bundle', n)[0] for n in 'ABCD'}
    keys = {n: m.cache_key(p) for n, p in path.items()}
    read, real = [], M.read_text_deps
    monkeypatch.setattr(M, 'read_text_deps', lambda p: read.append(os.path.basename(p)) or real(p))
    assert {n: m.cache_key(p) for n, p in path.items()} == keys and read == []
    open(path['B'], 'a').write('-- more\n')
    now = {n: m.cache_key(p) for n, p in path.items()}
    assert read == ['Def_B.lean'] and [n for n in 'ABCD' if now[n] != keys[n]] == ['B', 'C', 'D']


def test_a_failed_compile_removes_the_taken_olean(tmp_path, monkeypatch):
    M, m, ol, src = _chain(tmp_path, monkeypatch)
    m.take_oleans(ol, src)
    monkeypatch.setattr(M, 'run_lean', lambda *a: (1, 'x.lean:1:1: error: no', 1.0, 100))
    assert not m.run_all(kinds=['bundle'], repair=False, keep_going=True)
    assert not any(os.path.exists(m.olean_path('Definitions.Def_' + n)) for n in 'ABCD')


def test_a_piece_that_was_not_generated_is_skipped_not_a_crash(tmp_path, monkeypatch, capsys):
    # GRHLean level 2b (2026-11-27): `gen pieces TARGET` writes the target's piece only; the forced
    # statements' pieces have no file, and apply_recorded crashed on the first of them
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {'P': {'bundles': ['A']}, 'Q': {'bundles': ['A']}},
            'pieces': {'P': {'bundles': ['A'], 'imports': []}, 'Q': {'bundles': ['A'], 'imports': []}}, 'external': []}
    M, m = _obj(tmp_path, plan)
    monkeypatch.setattr(M, 'copy_published', lambda *a: None)
    open(m.item_files('piece', 'Q')[0], 'w').write('-- Q\n')
    seen = []
    m.measure = lambda item, env, force, repair: seen.append(item) or {'secs': 1.0, 'ok': True, 'errors': []}
    m.edge_check = lambda item, env, force: {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    assert m.run_all(kinds=['piece'])
    assert seen == ['piece:Q']
    assert 'not generated, skipped: P' in capsys.readouterr().out


# ------------------------------------------------------------- module-format published bundles

def test_copy_published_copies_the_module_system_server_and_private_oleans(tmp_path):
    # q500 (2026-11-29): a published bundle in Lean's module format (`module`, `public import`) has
    # `.olean.server` and `.olean.private` beside its `.olean`; an importer compiled against the carve's
    # olean dir failed "failed to open file …/Def_X.olean.server" because only .olean/.ilean were copied
    import carve_measure as M
    ws = tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Definitions' / 'Def_X.lean').write_text('module\npublic import Mathlib\n')
    wb = ws / '.lake' / 'build' / 'lib' / 'lean' / 'Definitions'
    wb.mkdir(parents=True)
    for ext in ('.olean', '.ilean', '.olean.server', '.olean.private'):
        (wb / ('Def_X' + ext)).write_bytes(b'x' + ext.encode())
    (ws / 'Definitions' / 'Def_Y.lean').write_text('import Mathlib\n')
    for ext in ('.olean', '.ilean'):
        (wb / ('Def_Y' + ext)).write_bytes(b'y')
    olean = tmp_path / 'olean'
    M.copy_published(str(ws), str(olean), ['Definitions.Def_X', 'Definitions.Def_Y'])
    for ext in ('.olean', '.ilean', '.olean.server', '.olean.private'):
        assert (olean / 'Definitions' / ('Def_X' + ext)).read_bytes() == b'x' + ext.encode()
    assert (olean / 'Definitions' / 'Def_Y.olean').exists()
    assert not (olean / 'Definitions' / 'Def_Y.olean.server').exists()


def test_published_closure_follows_public_imports(tmp_path):
    # q500: the same walk in carve_measure (copy_published), for `public import` lines
    import carve_measure as M
    (tmp_path / 'Definitions').mkdir()
    (tmp_path / 'Definitions' / 'Def_A.lean').write_text('module\npublic import Definitions.Def_B\n')
    (tmp_path / 'Definitions' / 'Def_B.lean').write_text('module\npublic import Mathlib\n')
    assert M.published_closure(str(tmp_path), ['Definitions.Def_A']) == ['Definitions.Def_A', 'Definitions.Def_B']


def test_a_published_bundle_only_a_frozen_bundle_imports_is_copied(tmp_path):
    # q904 (2026-12-28): the parent carve's bundle OAIQ855SC186 imports Def_SchanuelDiscrepancy, which this carve's
    # config does not name; its .olean was not copied, and everything importing the bundle failed
    import carve_measure as M
    (tmp_path / 'lib').mkdir()
    (tmp_path / 'lib' / 'Def_OLD1.lean').write_text(
        'import Mathlib.Logic.Basic\nimport Definitions.Def_Published\nimport Definitions.Def_OLD0\n\ndef a := 1\n')
    (tmp_path / 'lib' / 'Def_NEW1.lean').write_text('import Definitions.Def_NotFrozen\n')
    plan = {'bundles': [{'name': 'OLD0'}, {'name': 'OLD1'}, {'name': 'NEW1'}]}
    cfg = {'out': str(tmp_path), 'frozen': {'bundles': ['OLD0', 'OLD1']}}
    assert M.imported_modules(cfg, plan) == ['Definitions.Def_Published']
    assert M.imported_modules({'out': str(tmp_path)}, plan) == []


@pytest.mark.parametrize('params,want', [(None, False), ({'go': True}, False), ({'bundle_rss_limit': 10000}, True)])
def test_the_bundle_limit_turns_the_sampling_on(tmp_path, monkeypatch, params, want):
    import carve_measure as M
    if params is not None:
        (tmp_path / 'pipeline.json').write_text(json.dumps(params))
    (tmp_path / 'plan.json').write_text('{}')
    monkeypatch.setattr(M.CLI, 'load_config', lambda p: {'src': str(tmp_path), 'out': str(tmp_path / 'out'), 'work': str(tmp_path)})
    monkeypatch.setattr(M.CLI, 'plan_path', lambda cfg: str(tmp_path / 'plan.json'))
    (tmp_path / 'lean-toolchain').write_text('x')
    assert M.Measure(str(tmp_path / 'config.json')).full_peaks is want
