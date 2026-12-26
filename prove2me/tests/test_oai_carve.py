"""The module route of porting an openai/math result (oai_port_modules, oai_build_modules,
carve_prep, carve_measure): each behaviour here differed between the per-carve copies these scripts
replace (2026-10-18). Small fixtures, no Lean, no network, no workspace writes."""
import json
import os

import pytest

import carve_prep as CP
import oai_build_modules as BM
import oai_port_modules as PM
from p2mlib import oaiport as O
from conftest import fake_olean

FIX = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'oaiport_fixtures')
LEAN = os.path.join(FIX, 'lean')
COMPAT = 'theorem ite_eq_left : True := trivial\nalias Finset.prod_le_prod₀ := Finset.prod_le_prod\n'


def port(patches=(), ns='OAI', header=''):
    return O.module_files(O.module_sources(LEAN, ['OAI.Fam']), 'Solutions.F', patches, COMPAT, ns, header)


def test_nested_modules_flatten_and_imports_point_at_the_copies():
    files = port()
    assert sorted(files) == ['A.lean', 'Compat.lean', 'Main.lean', 'Sub_B.lean']
    assert files['Main.lean'].startswith('import Solutions.F.Sub_B\n')
    assert 'import Solutions.F.A\nimport Mathlib.Data.Nat.Basic\n' in files['Sub_B.lean']
    # only a module importing none of the copies imports Compat (the rest get it through them)
    assert files['A.lean'].startswith('import Mathlib\nimport Solutions.F.Compat\n')
    assert files['Sub_B.lean'].count('import Mathlib') == 1
    assert 'Compat' not in files['Sub_B.lean'] and 'Compat' not in files['Main.lean']


def test_linter_and_header_lines_go_after_the_imports():
    files = port(header='set_option maxHeartbeats 400000\n')
    ls = files['Sub_B.lean'].split('\n')
    k = max(i for i, l in enumerate(ls) if l.startswith('import '))
    assert ls[k + 2] == 'set_option linter.all false'
    assert 'set_option maxHeartbeats 400000' in ls[k + 2:k + 8]


def test_compat_module_is_namespaced_and_aliases_become_rewrites():
    files = port()
    assert files['Compat.lean'].startswith('import Mathlib\n\nnamespace OAI\n')
    assert 'alias' not in files['Compat.lean']
    assert 'Finset.prod_le_prod = Finset.prod_le_prod' in files['A.lean']
    root = port(ns=None)
    assert root['Compat.lean'] == 'import Mathlib\n\n' + COMPAT
    assert 'prod_le_prod₀' in root['A.lean']


def test_patches_count_over_all_modules():
    out = port([{'old': ':= trivial', 'new': ':= True.intro'}])
    assert 'True.intro' in out['Sub_B.lean']
    with pytest.raises(O.PortError, match='applies 0 times'):
        port([{'old': 'nowhere', 'new': 'x'}])
    with pytest.raises(O.PortError, match='applies 3 times, want 1'):
        port([{'old': 'namespace OAI.Fam', 'new': 'x'}])


def test_an_unported_openai_import_is_an_error():
    src = O.module_sources(LEAN, ['OAI.Fam'])
    short, t = src['OAI.Fam.Main']
    src['OAI.Fam.Main'] = (short, 'import OAI.Other.Thing\n' + t)
    with pytest.raises(O.PortError, match='OAI.Other.Thing'):
        O.module_files(src, 'Solutions.F', (), COMPAT)


def test_only_changed_files_are_rewritten(tmp_path):
    files = port()
    assert len(PM.write_changed(str(tmp_path), files)) == 4
    assert PM.write_changed(str(tmp_path), files) == []
    files['A.lean'] += '\n'
    assert PM.write_changed(str(tmp_path), files) == ['A.lean']


def test_build_order_and_elab_log(tmp_path):
    files = port()
    PM.write_changed(str(tmp_path), files)
    assert BM.module_order(str(tmp_path), 'Solutions.F', 'Main') == ['Compat', 'A', 'Sub_B', 'Main']
    log = '✔ [1/3] Built Solutions.F.A (12.5s)\n✔ [2/3] Replayed Solutions.F.B\n✔ [3/3] Built Solutions.F.C (2.0s)\n'
    assert BM.elab_lines(log, 3.0) == '✔ Built Solutions.F.A (9.50s)\n✔ Built Solutions.F.C (0.10s)\n'


def test_config_keeps_hand_set_keys_and_merges_build_logs(tmp_path):
    d = tmp_path
    (d / 'build_elab.log').write_text('✔ Built Solutions.F.A (10.0s)\n✔ Built Solutions.F.B (1.0s)\n')
    (d / 'build_elab_2.log').write_text('✔ Built Solutions.F.A (20.0s)\n')
    ws = tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Definitions' / 'Def_X.lean').write_text(open(os.path.join(FIX, 'bundle.lean')).read())
    old = {'patches': [{'old': 'a', 'new': 'b'}], 'pinned': ['P'], 'budget': 99}
    cfg = CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', ['Definitions.Def_X'], 'FAM',
                         ['OAI.Fam.b_thm'], 40, 0.0, str(ws), old)
    assert cfg['patches'] == old['patches'] and cfg['pinned'] == ['P'] and cfg['budget'] == 40
    assert cfg['external_defs']['OAI.Glob.Hom.id'] == 'Definitions.Def_X'
    assert cfg['roots'] == ['Solutions.F.Main'] and cfg['external'] == ['OAI.Fam.main']
    adj = (d / 'build_adj.log').read_text()
    # HenonLaneEmden (2026-10-19): oai_build_modules --elab-log has already taken the import
    # overhead off; subtracting it again floored nearly every module and the cost model
    # underestimated pieces 5-7x. By default the times pass through unchanged
    assert 'Solutions.F.A (20.0s)' in adj and 'Solutions.F.B (1.0s)' in adj
    CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 2.8, str(ws), None)
    adj = (d / 'build_adj.log').read_text()
    assert 'Solutions.F.A (17.2s)' in adj and 'Solutions.F.B (0.1s)' in adj


def test_external_defs_map_children_to_graph_owners():
    names = {'OAI.G.Hom': 'D', 'OAI.G.Hom.mk': 'D', 'OAI.G.absent': 'D'}
    owner = {'OAI.G.Hom.mk': 'OAI.G.Hom'}
    assert CP.graph_external_defs(names, owner, {'OAI.G.Hom': 1}) == {'OAI.G.Hom': 'D'}


def test_external_defs_map_private_nodes_to_published_names():
    # a `private def delta` is the graph node `_private.<module>.0.<name>`; the published bundle
    # (the carver drops `private`) declares plain `<name>`; without this the carve redeclared it
    # (oaiq-067: OAI.DilutedSpinGlass.FiniteLaw.delta)
    names = {'OAI.G.delta': 'D', 'OAI.G.other': 'D'}
    nodes = {'_private.Solutions.F.M.0.OAI.G.delta': 1, '_private.Solutions.F.M.0.OAI.G.mine': 1}
    assert CP.graph_external_defs(names, {}, nodes) == {'_private.Solutions.F.M.0.OAI.G.delta': 'D'}


def test_filter_patches_keeps_exact_counts():
    keep, drop = CP.filter_patches([{'old': 'x', 'new': 'y', 'count': 2}, {'old': 'z', 'new': 'w'}],
                                   ['x\n', 'x z z\n'])
    assert keep == [{'old': 'x', 'new': 'y', 'count': 2}]
    assert drop == [(2, {'old': 'z', 'new': 'w'})]
    # a chained patch (its `old` is an earlier patch's `new`) counts after the earlier ones
    chain = [{'old': 'a b', 'new': 'a c'}, {'old': 'a c', 'new': 'a d'}]
    keep, drop = CP.filter_patches(chain, ['a b\n'])
    assert keep == chain and drop == []


def test_filter_patches_refuses_a_patch_that_cuts_an_identifier():
    # oaiq-040: `... T 3 hpos` also matched the start of `hpositive`; with the count raised to fit, the
    # port wrote `hpos 3itive`, a parse error found after a 13 min rebuild
    p = {'old': 'pow_nonneg T 3 hpos', 'new': 'pow_nonneg T 3 hpos.le', 'count': 2}
    keep, drop = CP.filter_patches([p], ['pow_nonneg T 3 hpos)\n', 'pow_nonneg T 3 hpositive\n'])
    assert keep == [] and len(drop) == 1 and drop[0][0].startswith('cuts an identifier')
    assert 'hpositive' in drop[0][0]
    # a match at an identifier's start is caught too; delimiters on both sides are fine
    keep, drop = CP.filter_patches([{'old': 'pos_of', 'new': 'q'}], ['lt_pos_of x\n'])
    assert keep == [] and drop[0][0].startswith('cuts an identifier')
    keep, drop = CP.filter_patches([{'old': 'hpos)', 'new': 'hpos.le)'}], ['f (hpos)\n'])
    assert drop == []
    keep, drop = CP.filter_patches([{'old': '(hpos', 'new': '(hpos.le'}], ['f (hpos)\n'])
    assert drop == []


def test_text_check_names_and_stub_comments():
    md = '---\nsource: `a/b`\n---\nUses `Foo.bar_baz` and `qux_lemma h` and `Mathlib_thing`.\n'
    lib = {'Mathlib_thing'}
    bad = CP.missing_names(md, 'theorem bar_baz : True', lambda n: n in lib)
    assert bad == ['qux_lemma']
    assert CP.stub_comments({'Thm_A.lean': 'theorem a : True', 'Thm_B.lean': '-- note\ntheorem b'}) == ['Thm_B.lean']


def test_bundle_prose_fills_the_template(tmp_path):
    (tmp_path / 'Def_FAM000.lean').write_text('-- module Solutions.F.A\n-- module Solutions.F.Compat\n')
    (tmp_path / 'extra_FAM000.md').write_text('More.')
    plan = {'bundles': [{'name': 'FAM000', 'imports': ['FAM001']}]}
    out = CP.bundle_prose(plan, str(tmp_path), '{NAME}: {MODULES}. {IMPORTS} {EXTRA}', str(tmp_path))
    assert out == {'FAM000': 'FAM000: `A`. It also imports the bundle `FAM001` of this split. More.'}


def test_measure_copies_every_imported_published_module(tmp_path):
    import carve_measure as M
    cfg = {'external_defs': {'a': 'Definitions.Def_X'}, 'external_theorems': {'t': 'Theorems.Thm_T'},
           'extra_olean_modules': ['Definitions.Def_Y']}
    plan = {'external': ['OAI.F.main']}
    assert M.imported_modules(cfg, plan) == ['Definitions.Def_X', 'Definitions.Def_Y',
                                             'Theorems.Thm_OAI_F_main', 'Theorems.Thm_T']
    # a module missing from the workspace build but already in the private dir (a core split) is kept
    ws, ol = tmp_path / 'ws', tmp_path / 'olean'
    (ol / 'Definitions').mkdir(parents=True)
    (ol / 'Definitions' / 'Def_Core.olean').write_text('x')
    (ol / 'Definitions' / 'Def_Core.ilean').write_text('x')
    M.copy_published(str(ws), str(ol), ['Definitions.Def_Core'])
    with pytest.raises(SystemExit):
        M.copy_published(str(ws), str(ol), ['Definitions.Def_Missing'])


def test_measure_copies_the_published_modules_an_imported_one_imports(tmp_path):
    # q227 (2026-11): the carve imported Def_CKSBondiPenrose_002, which imports Def_CKSBondiPenrose; only the first
    # was copied into D/olean, and measure failed on the missing Def_CKSBondiPenrose.olean
    import carve_measure as M
    ws, ol = tmp_path / 'ws', tmp_path / 'olean'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Theorems').mkdir()
    (ws / 'Definitions' / 'Def_P_002.lean').write_text('import Mathlib\nimport Definitions.Def_P\n')
    (ws / 'Definitions' / 'Def_P.lean').write_text('import Mathlib\nimport Definitions.Def_Q\n')
    (ws / 'Definitions' / 'Def_Q.lean').write_text('import Mathlib\n')
    (ws / 'Theorems' / 'Thm_T.lean').write_text('import Definitions.Def_P_002\nimport Theorems.Thm_U\n')
    (ws / 'Theorems' / 'Thm_U.lean').write_text('import Mathlib\n')
    assert M.published_closure(str(ws), ['Theorems.Thm_T']) == [
        'Definitions.Def_P', 'Definitions.Def_P_002', 'Definitions.Def_Q', 'Theorems.Thm_T', 'Theorems.Thm_U']
    wb = ws / '.lake' / 'build' / 'lib' / 'lean'
    for m in ('Definitions.Def_P_002', 'Definitions.Def_P', 'Definitions.Def_Q'):
        for ext in ('.olean', '.ilean'):
            fake_olean(os.path.join(str(wb), *m.split('.')) + ext)
    M.copy_published(str(ws), str(ol), ['Definitions.Def_P_002'])
    assert sorted(os.listdir(ol / 'Definitions')) == ['Def_P.ilean', 'Def_P.olean', 'Def_P_002.ilean',
                                                       'Def_P_002.olean', 'Def_Q.ilean', 'Def_Q.olean']


def test_publish_prep_writes_run_files_and_manifest(tmp_path, monkeypatch):
    for x in ('out/lib', 'out/solutions', 'work'):
        (tmp_path / x).mkdir(parents=True)
    (tmp_path / 'out/lib/Def_A.lean').write_text('a')
    (tmp_path / 'out/solutions/Sol_B.lean').write_text('b')
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {},
            'pieces': {'B': {'bundles': ['A'], 'imports': []}}, 'external': ['B']}
    (tmp_path / 'work' / 'plan.json').write_text(json.dumps(plan))
    (tmp_path / 'work' / 'times.json').write_text('{}')
    # HenonLaneEmden (2026-10-19): no work/order.json yet (carve.py order not run): computed here
    monkeypatch.chdir(str(tmp_path))
    P, man = CP.publish_prep('.', 'src', ['t1', 't2'])
    # the run files name absolute paths: split_run runs from anywhere
    assert os.path.isabs(json.load(open(os.path.join(P, 'run.json')))['plan'])
    assert json.load(open(os.path.join(P, 'run_2_statements.json')))['kinds'] == ['statement']
    assert json.load(open(os.path.join(P, 'run.json')))['tags'] == ['t1', 't2']
    assert man.splitlines()[0].endswith('  out/lib/Def_A.lean') and len(man.splitlines()) == 2
    assert json.load(open(os.path.join(P, 'order.json')))['waves'] == [['bundle:A'], ['piece:B']]
    # an unmeasured carve is refused with the step to run
    os.remove(str(tmp_path / 'work' / 'times.json'))
    with pytest.raises(SystemExit, match='carve_measure'):
        CP.publish_prep('.', 'src', ['t1'])


def test_ext_defs_ask_lean_for_a_bundle_with_anonymous_instances(tmp_path, monkeypatch):
    # DiamondDistortion (2026-10-19): Def_DiamondDistortion's anonymous instances have
    # Lean-generated names (SegmentSystem.instNonemptyFamily) that the source parse cannot see;
    # missing from external_defs, the port's copies were carved into our bundle and clashed
    ws = tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Definitions' / 'Def_A.lean').write_text('namespace X\ndef f : Nat := 1\nend X\n')
    (ws / 'Definitions' / 'Def_B.lean').write_text('namespace X\ninstance : Nonempty Nat := ⟨0⟩\nend X\n')
    asked = []

    def fake(ws_, m):
        asked.append(m)
        return ['X.instNonemptyNat']
    monkeypatch.setattr(CP, 'lean_constants', fake)
    names = CP.bundle_constants(str(ws), ['Definitions.Def_A', 'Definitions.Def_B'])
    assert asked == ['Definitions.Def_B']
    assert names == {'X.f': 'Definitions.Def_A', 'X.instNonemptyNat': 'Definitions.Def_B'}



def test_ext_defs_ask_lean_for_a_bundle_with_deriving(tmp_path, monkeypatch):
    # q361 (2026-11-13): Def_EditApproximation's `deriving instance DecidableEq for TargetInterval`
    # generates instDecidableEqTargetInterval, which the source parse cannot see; missing from
    # external_defs, the port's copy was re-derived in our bundle, and simp lemmas stopped matching
    ws = tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Definitions' / 'Def_A.lean').write_text('namespace X\ndef f : Nat := 1\nend X\n')
    (ws / 'Definitions' / 'Def_B.lean').write_text(
        'namespace X\nstructure T where\n  a : Nat\n\nderiving instance DecidableEq for X.T\nend X\n')
    (ws / 'Definitions' / 'Def_C.lean').write_text(
        'namespace X\ninductive U | a | b\n  deriving DecidableEq\nend X\n')
    asked = []

    def fake(ws_, m):
        asked.append(m)
        return {'Definitions.Def_B': ['X.T', 'X.instDecidableEqT'],
                'Definitions.Def_C': ['X.U', 'X.instDecidableEqU']}[m]
    monkeypatch.setattr(CP, 'lean_constants', fake)
    names = CP.bundle_constants(str(ws), ['Definitions.Def_A', 'Definitions.Def_B', 'Definitions.Def_C'])
    assert asked == ['Definitions.Def_B', 'Definitions.Def_C']
    assert names['X.instDecidableEqT'] == 'Definitions.Def_B'
    assert names['X.instDecidableEqU'] == 'Definitions.Def_C'
    assert names['X.f'] == 'Definitions.Def_A'


# ---------------------------------------------------------------- patches, counted as the port sees them

TENSOR = ('import Mathlib\n\nnamespace OAI.Fam\n\ntheorem t (x : M ⊗[R] N) : f x = 0 := by\n'
          '  induction x using TensorProduct.inductionOn with\n  | tmul a b => simp\n'
          '  | add a b ha hb => simp [ha, hb]\n\nend OAI.Fam\n')
UNIV = ('import Mathlib\n\nuniverse uA uB\n\nnamespace OAI.Fam\n\n'
        'def useSys : Sys.{uA, uB} := sorry\n\nend OAI.Fam\n')


def _sources():
    src = O.module_sources(LEAN, ['OAI.Fam'])
    src['OAI.Fam.T'] = ('T', TENSOR)
    src['OAI.Fam.U'] = ('U', UNIV)
    return src


def test_filter_patches_counts_against_the_text_the_module_port_patches():
    # ComparatorModel (2026-10-24): filter-patches counted against OpenAI's raw source, where the
    # `| zero => simp only [map_zero]` the port's core rewrite then inserted did not occur yet:
    # dropped (0 occurrences), the build failed (the rewrite now names `OAI.tensorInductionOn`).
    # CubeShuffle: `Finset.prod_le_one₀` is rewritten by the compat aliases before the patches
    # run, so its patch no longer applies: kept, the port failed.
    pz = {'old': 'using OAI.tensorInductionOn with', 'new': 'using OAI.tensorInductionOn with'}
    pa = {'old': 'Finset.prod_le_prod₀ = Finset.prod_le_prod₀', 'new': 'x'}
    keep, drop = CP.port_filter_patches([pz, pa], _sources(), COMPAT, 'OAI')
    assert keep == [pz]
    assert drop == [(0, pa)]
    # what is kept applies cleanly on the module route
    O.module_files(_sources(), 'Solutions.F', keep, COMPAT)


def test_filter_patches_counts_with_the_real_folder_name():
    # oaiq-116 (Tachikawa): mkpatches diffs the port's output, so a hunk inserting a line after the
    # linter-off header is anchored on `import Solutions.<FOLDER>.<Module>`. filter-patches built its
    # texts under the placeholder folder `Solutions.FilterPatches`, counted 0 and dropped all five.
    hdr = {'old': 'import Solutions.Real.Compat\n', 'new': 'import Solutions.Real.Compat\n-- x\n',
           'count': 3}
    keep, drop = CP.port_filter_patches([hdr], _sources(), COMPAT, 'OAI', folder='Real')
    assert keep == [hdr] and drop == []
    out = O.module_files(_sources(), 'Solutions.Real', keep, COMPAT)
    assert sum(t.count('-- x') for t in out.values()) == 3


def test_filter_patches_drops_single_file_only_patches():
    # WLTime (2026-10-23): merge.py's single `universe` line orders a declaration's universe
    # parameters, so the single-file port needed `Sys.{uA, uB}` -> `Sys.{uB, uA}`; in a module the
    # module's own `universe` line rules, the patch still matched once, and the build failed.
    pu = {'old': 'Sys.{uA, uB}', 'new': 'Sys.{uB, uA}'}
    ps = {'old': 'theorem b_thm', 'new': 'theorem b_thm', 'route': 'single'}
    pm = {'old': 'theorem b_thm', 'new': 'theorem b_thm\'', 'route': 'modules'}
    keep, drop = CP.port_filter_patches([pu, ps, pm], _sources(), COMPAT, 'OAI')
    assert keep == [pm]
    assert drop == [('single-file only', pu), ('single-file only', ps)]
    # the module port itself never applies them, and the single-file route skips module-only ones
    out = O.module_files(_sources(), 'Solutions.F', [pu, ps, pm], COMPAT)
    assert 'Sys.{uA, uB}' in out['U.lean'] and "b_thm'" in out['Sub_B.lean']
    assert O.apply_patches('theorem b_thm', [pm], route='single') == 'theorem b_thm'


def test_filter_patches_accepts_compat_imports_option(tmp_path):
    # carve_pipeline passes the port's `--compat-imports narrow` to filter-patches too (oaiq-092): its
    # value is not a module prefix
    p = tmp_path / 'p.json'
    p.write_text(json.dumps([{'old': 'theorem b_thm', 'new': 'theorem b_thm'}]))
    c = tmp_path / 'compat.lean'
    c.write_text(COMPAT)
    out = tmp_path / 'out.json'
    CP.main(['filter-patches', str(p), LEAN, str(out), 'OAI.Fam', '--compat', str(c),
             '--compat-imports', 'narrow'])
    assert len(json.load(open(str(out)))) == 1


def test_filter_patches_command_line(tmp_path):
    p = tmp_path / 'p.json'
    p.write_text(json.dumps([{'old': 'Finset.prod_le_prod₀ = Finset.prod_le_prod₀', 'new': 'x', 'allow_drop': True},
                             {'old': 'theorem b_thm', 'new': 'theorem b_thm'}]))
    c = tmp_path / 'compat.lean'
    c.write_text(COMPAT)
    out = tmp_path / 'out.json'
    CP.main(['filter-patches', str(p), LEAN, str(out), 'OAI.Fam', '--compat', str(c)])
    assert json.load(open(str(out))) == [{'old': 'theorem b_thm', 'new': 'theorem b_thm'}]
    # with the root-level compat block the alias is not rewritten, so the first patch applies
    CP.main(['filter-patches', str(p), LEAN, str(out), 'OAI.Fam', '--compat', str(c), '--root-compat'])
    assert len(json.load(open(str(out)))) == 2


def test_filter_patches_command_fails_on_a_dropped_patch_unless_it_may_drop(tmp_path, capsys):
    # six batches missed the one-line `dropped (N occurrences)` and ran an unpatched port
    c = tmp_path / 'compat.lean'
    c.write_text(COMPAT)
    out = tmp_path / 'out.json'
    p = tmp_path / 'p.json'
    bad = {'old': 'theorem b_thm', 'new': 'theorem b_thm\'', 'count': 3}
    p.write_text(json.dumps([{'old': 'theorem b_thm', 'new': 'theorem b_thm'}, bad]))
    with pytest.raises(SystemExit) as e:
        CP.main(['filter-patches', str(p), LEAN, str(out), 'OAI.Fam', '--compat', str(c)])
    assert 'dropped' in str(e.value) and not out.exists()
    err = capsys.readouterr().err
    assert 'expected count 3' in err and 'found 1' in err and 'B' in err and 'theorem b_thm' in err
    # a patch matching nowhere is reported as such
    p.write_text(json.dumps([{'old': 'no such text', 'new': 'x'}]))
    with pytest.raises(SystemExit):
        CP.main(['filter-patches', str(p), LEAN, str(out), 'OAI.Fam', '--compat', str(c)])
    assert 'none in any module' in capsys.readouterr().err
    # allowed to drop, or deliberately single-file-only: kept going
    p.write_text(json.dumps([dict(bad, allow_drop=True), {'old': 'Sys.{uA, uB}', 'new': 'x', 'route': 'single'}]))
    CP.main(['filter-patches', str(p), LEAN, str(out), 'OAI.Fam', '--compat', str(c)])
    assert json.load(open(str(out))) == []


MACRO_DEF = ('import Mathlib\n\nnamespace OAI.Fam\n\n/-- Closes word goals.  Each leaf is\nproved. -/\n'
             'macro "word_poly" : tactic => `(tactic|\n  repeat\' first\n  | rfl\n  | simp)\n\n'
             'theorem m1 : 1 = 1 := by word_poly\n\nend OAI.Fam\n')
MACRO_USE = ('import OAI.Fam.M\n\nnamespace OAI.Fam\n\ntheorem m2 : 2 = 2 := by\n  word_poly\n\n'
             'theorem m3 (word_poly\' : Nat) : True := trivial\n\nend OAI.Fam\n')


def test_module_port_inlines_tactic_macros_across_modules():
    # WLIdentification (2026-10-23): the module route kept OpenAI's `macro "word_poly"`, which
    # carve.py gen refuses (the verifier rejects any macro), while oai_port.py inlines macros. A
    # macro is inlined in its own module and in every module importing it, and its doc comment goes
    # with it (left behind, it dangled before the next command)
    src = O.module_sources(LEAN, ['OAI.Fam'])
    src['OAI.Fam.M'] = ('M', MACRO_DEF)
    src['OAI.Fam.N'] = ('N', MACRO_USE)
    src['OAI.Fam.P'] = ('P', 'import Mathlib\n\nnamespace OAI.Fam.P\ntheorem word_poly : True := trivial\nend OAI.Fam.P\n')
    files = O.module_files(src, 'Solutions.F', (), COMPAT)
    body = "(repeat' first | rfl | simp)"
    assert 'macro' not in files['M.lean'] and 'Closes word goals' not in files['M.lean']
    assert 'theorem m1 : 1 = 1 := by %s\n' % body in files['M.lean']
    assert 'theorem m2 : 2 = 2 := by\n  %s\n' % body in files['N.lean']
    assert "(word_poly' : Nat)" in files['N.lean']
    # a module that does not import the macro's module keeps its own meaning of the name
    assert 'theorem word_poly : True' in files['P.lean']


def _fake_lean(monkeypatch, built):
    import subprocess
    # the plain `lean -o` path: no compiled LeanInfo (leaninfo.build_module then returns None)
    monkeypatch.setenv('P2M_LEANINFO_INTERPRETED', '1')

    def run(args, **kw):
        out = args[args.index('-o') + 1]
        open(out, 'w').write('olean')
        open(args[args.index('-i') + 1], 'w').write('ilean')
        built.append(os.path.basename(out)[:-6])
        return subprocess.CompletedProcess(args, 0, '', '')
    monkeypatch.setattr(BM.subprocess, 'run', run)


def test_build_rebuilds_the_dependents_of_a_changed_module(tmp_path, monkeypatch):
    # Problem340 (2026-10-24): a module was rebuilt only when its own source was newer than its
    # .olean, so after a fix to a module its importers kept stale .oleans (a --force rebuild was
    # needed). A module is stale when its source or any imported module's .olean is newer.
    ws = tmp_path
    d = ws / 'Solutions' / 'F'
    d.mkdir(parents=True)
    (d / 'A.lean').write_text('import Mathlib\n')
    (d / 'B.lean').write_text('import Solutions.F.A\n')
    (d / 'C.lean').write_text('import Mathlib\n')
    (d / 'Main.lean').write_text('import Solutions.F.B\nimport Solutions.F.C\n')
    built = []
    _fake_lean(monkeypatch, built)
    assert BM.build(str(ws), 'F', 'Main')[0] and built == ['A', 'B', 'C', 'Main']
    out = ws / '.lake' / 'build' / 'lib' / 'lean' / 'Solutions' / 'F'
    t0 = os.path.getmtime(str(out / 'Main.olean'))
    for m in ('A', 'B', 'C', 'Main'):
        os.utime(str(out / (m + '.olean')), (t0 - 100, t0 - 100))
        os.utime(str(d / (m + '.lean')), (t0 - 200, t0 - 200))
    del built[:]
    assert BM.build(str(ws), 'F', 'Main')[0] and built == []
    os.utime(str(d / 'A.lean'), (t0, t0))            # A edited: B and Main import it, C does not
    del built[:]
    assert BM.build(str(ws), 'F', 'Main')[0] and built == ['A', 'B', 'Main']
    # an import rebuilt in an earlier run (its importer's build failed, or ran elsewhere)
    for m in ('A', 'B', 'C', 'Main'):
        os.utime(str(out / (m + '.olean')), (t0 - 100, t0 - 100))
    os.utime(str(d / 'A.lean'), (t0 - 200, t0 - 200))
    os.utime(str(out / 'C.olean'), (t0, t0))
    del built[:]
    assert BM.build(str(ws), 'F', 'Main')[0] and built == ['Main']


# ---------------------------------------------------------------- the StdSimplex shim, module route

def simplex_sources():
    src = O.module_sources(LEAN, ['OAI.Fam'])
    short, t = src['OAI.Fam.A']
    src['OAI.Fam.A'] = (short, t.replace('import Mathlib\n', 'import Mathlib\nimport Mathlib.Geometry.Convex.ConvexSpace.Barycenter\n')
                        + 'theorem s (n : ℕ) : Nonempty (Convexity.StdSimplex ℝ (Fin (n+1))) := inferInstance\n')
    return src


def test_module_route_adds_the_stdsimplex_shim_module_where_it_is_used():
    files = O.module_files(simplex_sources(), 'Solutions.F', (), COMPAT)
    assert files['StdSimplexCompat.lean'] == O.stdsimplex_shim()
    a = files['A.lean']
    # Compat still imported (the shim import is not a ported OpenAI module), the shim too, the
    # d13f23b-only Mathlib import gone, the names kept (structure mode)
    assert 'import Solutions.F.Compat\n' in a and 'import Solutions.F.StdSimplexCompat\n' in a
    assert 'ConvexSpace.Barycenter' not in a and 'Convexity.StdSimplex ℝ' in a
    assert 'StdSimplexCompat' not in files['Sub_B.lean'] and 'StdSimplexCompat' not in files['Main.lean']
    sub = O.module_files(simplex_sources(), 'Solutions.F', (), COMPAT, stdsimplex='subtype')
    assert 'Nonempty (OAI.SStd ℝ (Fin (n+1)))' in sub['A.lean']
    off = O.module_files(simplex_sources(), 'Solutions.F', (), COMPAT, stdsimplex='off')
    assert 'StdSimplexCompat.lean' not in off and 'ConvexSpace.Barycenter' in off['A.lean']
    # nothing mentions it: no shim
    assert 'StdSimplexCompat.lean' not in port()


def test_filter_patches_sees_the_stdsimplex_rewrite():
    src = simplex_sources()
    p = [{'old': 'Nonempty (OAI.SStd ℝ', 'new': 'Nonempty (OAI.SStd ℝ'}]
    keep, _ = CP.port_filter_patches(p, src, COMPAT, stdsimplex='subtype')
    assert keep == p
    keep, _ = CP.port_filter_patches(p, src, COMPAT)
    assert keep == []


def test_config_imports_the_published_shim_bundle(tmp_path):
    d = tmp_path
    ws = tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Solutions' / 'F').mkdir(parents=True)
    (ws / 'Solutions' / 'F' / 'StdSimplexCompat.lean').write_text(O.stdsimplex_shim())
    cfg = CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws), None)
    assert O.STDSIMPLEX_BUNDLE not in set(cfg['external_defs'].values())   # not published locally
    (ws / 'Definitions' / (O.STDSIMPLEX_BUNDLE.split('.')[-1] + '.lean')).write_text(O.stdsimplex_shim())
    cfg = CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws), None)
    assert cfg['external_defs']['Convexity.StdSimplex.homeomorphI'] == O.STDSIMPLEX_BUNDLE
    assert cfg['external_defs']['OAI.SStd.map'] == O.STDSIMPLEX_BUNDLE


@pytest.mark.lean
def test_stdsimplex_shim_compiles_and_covers_openai_names(tmp_path):
    import subprocess
    from p2mlib.workspace import workspace
    f = tmp_path / 'Shim.lean'
    checks = ''.join('#check @Convexity.%s\n' % n for n in O.OAI_STDSIMPLEX_NAMES)
    checks += 'example : CompactSpace (Convexity.StdSimplex ℝ (Fin 3)) := inferInstance\n'
    checks += 'example : PathConnectedSpace (Convexity.StdSimplex ℝ ℕ) := inferInstance\n'
    checks += '#check @OAI.SStd.isEmbedding_toFun_comp_weights\n'
    f.write_text(O.stdsimplex_shim() + '\n' + checks)
    r = subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', str(f)], cwd=workspace(),
                       capture_output=True, text=True)
    out = r.stdout + r.stderr
    assert r.returncode == 0 and 'error' not in out, out[-3000:]
    assert 'sorry' not in out


def test_text_check_skips_auto_named_instances():
    md = 'Uses `Ns.Specht.instFintypeTabloid` and `Ns.instDecidableEqSwitchIndex`.\n'
    assert CP.missing_names(md, 'noncomputable instance : Fintype (Tabloid m) := x', lambda n: False) == []


def test_measure_never_leaves_an_old_olean_behind_a_failed_compile(tmp_path, monkeypatch):
    # oaiq-065: after a re-plan, Def_OAIQ65Sa010 failed to compile, and the previous plan's .olean of that
    # name stayed in D/olean; with --keep-going later bundles compiled against that different bundle
    # ("Unknown constant", "Unknown identifier"). The outputs go before each compile.
    import carve_measure as M
    m = object.__new__(M.Measure)
    m.olean, m.stage, m.lean_ws = str(tmp_path / 'olean'), str(tmp_path / 'stage'), str(tmp_path)
    old = tmp_path / 'olean' / 'Definitions' / 'Def_B010'
    old.parent.mkdir(parents=True)
    for ext in ('.olean', '.ilean'):
        (old.parent / ('Def_B010' + ext)).write_text('the previous plan')
    src = tmp_path / 'Def_B010.lean'
    src.write_text('broken')

    class R:
        returncode, stdout, stderr = 1, 'Def_B010.lean:1:0: error: oops', ''
    monkeypatch.setattr(M, 'run_lean', lambda args, cwd, env: (R.returncode, R.stdout + R.stderr, 0.0, 0))
    res, _ = m.run(str(src), 'Definitions.Def_B010', {})
    assert not res['ok']
    assert not (old.parent / 'Def_B010.olean').exists() and not (old.parent / 'Def_B010.ilean').exists()


def test_config_stops_when_the_build_log_lacks_most_modules(tmp_path):
    # oaiq-092: 2102 modules repaired and built in place had no times in build_elab.log; the cost model took 2 s
    # for each, three bundles measured 98-266 s against 55 s, and calibrate re-planned twice to the same plan
    d, ws = tmp_path, tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    f = ws / 'Solutions' / 'F'
    (f / 'Sub').mkdir(parents=True)
    for i in range(30):
        (f / 'Sub' / ('M%d.lean' % i)).write_text('-- m\n')
    (f / 'Compat.lean').write_text('-- generated\n')
    (d / 'build_elab.log').write_text(''.join('✔ Built Solutions.F.Sub.M%d (1.0s)\n' % i for i in range(10)))
    with pytest.raises(SystemExit) as e:
        CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws), None)
    assert '10 of 30' in str(e.value) and '--redo build' in str(e.value)
    (d / 'build_elab_2.log').write_text(''.join('✔ Built Solutions.F.Sub.M%d (1.0s)\n' % i for i in range(10, 25)))
    CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws), None)   # 25 of 30


def test_config_fills_missing_times_from_the_leaninfo_cache(tmp_path, monkeypatch):
    # most carves built before 2026-10-29 kept only the last round's modules in build_elab.log (oaiq-047: 37 of
    # 1258); the LeanInfo cache holds a compile time for nearly all of the rest
    import oai_build_modules as BM
    d, ws = tmp_path, tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    (ws / 'Solutions' / 'F').mkdir(parents=True)
    for i in range(30):
        (ws / 'Solutions' / 'F' / ('M%d.lean' % i)).write_text('-- m\n')
    (d / 'build_elab.log').write_text('✔ Built Solutions.F.M0 (1.0s)\n')
    monkeypatch.setattr(BM, 'cached_build_secs', lambda ws, folder: (lambda m: None if m.endswith('M29') else 8.0))
    CP.make_config(str(d), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws), None)
    adj = (d / 'build_adj.log').read_text()
    assert 'Solutions.F.M0 (1.0s)' in adj and 'Solutions.F.M5 (5.0s)' in adj and 'M29' not in adj


def _prep_dir(tmp_path):
    for x in ('out/lib', 'out/solutions', 'work'):
        (tmp_path / x).mkdir(parents=True)
    (tmp_path / 'out/lib/Def_A.lean').write_text('a')
    (tmp_path / 'out/lib/Thm_S.lean').write_text('s')
    (tmp_path / 'out/solutions/Sol_S.lean').write_text('p')
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {'S': {'bundles': ['A']}},
            'pieces': {'S': {'bundles': ['A'], 'imports': []}}, 'external': []}
    (tmp_path / 'work' / 'plan.json').write_text(json.dumps(plan))
    (tmp_path / 'work' / 'times.json').write_text('{}')
    return tmp_path / 'publish'


def test_publish_prep_writes_the_gated_run_and_clears_a_release(tmp_path):
    P = _prep_dir(tmp_path)
    P.mkdir()
    (P / 'release.json').write_text('{"plan_sha": "x", "pieces": "all"}')
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    early = json.load(open(P / 'run_early.json'))
    assert early['release'] == str(P / 'release.json') and early['state'] == str(P / 'run_state.json')
    assert not (P / 'release.json').exists()


def test_publish_prep_hands_the_parents_of_an_extension_to_every_run(tmp_path):
    P = _prep_dir(tmp_path)
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    assert 'parents' not in json.load(open(P / 'run_stream.json'))
    parents = [{'plan': '/x/plan.json', 'state': '/x/run_state.json'}]
    (tmp_path / 'config.json').write_text(json.dumps({'parents': parents}))
    CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    for f in ('run.json', 'run_early.json', 'run_stream.json', 'run_1_bundles.json'):
        assert json.load(open(P / f))['parents'] == parents


def test_publish_prep_sync_updates_pieces_and_adds_items_but_never_changes_a_published_file(tmp_path):
    # overlap mode: a publisher may be reading publish/ while pieces are re-measured or a remedy
    # re-plans; a sync copies new and changed files in place (each atomically) and refuses, writing
    # nothing, when a bundle or statement file already in publish/out/lib would change
    P = _prep_dir(tmp_path)
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    (tmp_path / 'out/solutions/Sol_S.lean').write_text('p2')
    (tmp_path / 'out/lib/Thm_T.lean').write_text('t')
    (P / 'release.json').write_text('{}')
    CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    assert (P / 'out/solutions/Sol_S.lean').read_text() == 'p2'
    assert (P / 'out/lib/Thm_T.lean').read_text() == 't'
    assert not (P / 'release.json').exists()
    assert 'out/lib/Thm_T.lean' in (P / 'MANIFEST.sha1').read_text()
    (P / 'run_state.json').write_text(json.dumps({'bundle:A': {'state': 'live', 'id': 'x'}}))
    (tmp_path / 'out/lib/Def_A.lean').write_text('a changed')
    (tmp_path / 'out/solutions/Sol_S.lean').write_text('p3')
    with pytest.raises(SystemExit, match='Def_A.lean'):
        CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    assert (P / 'out/lib/Def_A.lean').read_text() == 'a'
    assert (P / 'out/solutions/Sol_S.lean').read_text() == 'p2'
    assert CP.published_drift(str(tmp_path / 'out' / 'lib'), str(P / 'out' / 'lib')) == ['Def_A.lean']


def test_publish_prep_writes_the_streaming_run_and_a_sync_that_changes_nothing_keeps_the_release(tmp_path):
    # carve_pipeline's streaming measure syncs publish/ while its publisher sends what was released: a sync
    # that changes no file and not the plan must not take the release away (that publisher would stop)
    P = _prep_dir(tmp_path)
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    stream = json.load(open(P / 'run_stream.json'))
    assert stream['gate_items'] is True and stream['release'] == str(P / 'release.json')
    assert 'gate_items' not in json.load(open(P / 'run_early.json'))
    (P / 'release.json').write_text('{"plan_sha": "x", "items": ["bundle:A"]}')
    CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    assert (P / 'release.json').exists()
    (tmp_path / 'out/solutions/Sol_S.lean').write_text('p2')
    CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    assert not (P / 'release.json').exists()


def test_the_streaming_publisher_locks_only_what_it_was_released(tmp_path):
    import hashlib
    from p2mlib import carvepipeline as CPL
    P = _prep_dir(tmp_path)
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    assert CPL.locked_files(str(tmp_path), running=True) == {'Def_A.lean', 'Thm_S.lean'}   # a plain publisher
    (tmp_path / 'pipeline_state.json').write_text(json.dumps({'steps': {}, 'publisher': {'gated': True}}))
    assert CPL.locked_files(str(tmp_path), running=True) == set()                       # nothing released
    sha = hashlib.sha1((P / 'plan.json').read_bytes()).hexdigest()
    (P / 'release.json').write_text(json.dumps({'plan_sha': sha, 'items': ['bundle:A']}))
    assert CPL.locked_files(str(tmp_path), running=True) == {'Def_A.lean'}
    (P / 'release.json').write_text(json.dumps({'plan_sha': sha, 'items': 'all'}))
    assert CPL.locked_files(str(tmp_path), running=True) == {'Def_A.lean', 'Thm_S.lean'}


def test_publish_prep_sync_lets_files_no_publisher_was_given_change(tmp_path, monkeypatch):
    # oaiq-122 (2026-10-30): publish/out/lib kept 227 statement files of an automatic split's plan the
    # publisher never sent; a later re-plan reusing 9 of their names was refused ("published or being
    # published changed"). Frozen are: what publish_early froze (published/ plan and lib), what the run
    # state shows posted, and while a publisher runs, every item of a plan it may be sending.
    from p2mlib import carvepipeline as CPL
    P = _prep_dir(tmp_path)
    (tmp_path / 'out/lib/Thm_Old.lean').write_text('old')          # an earlier plan's statement
    (tmp_path / 'out/lib/Def_Z.lean').write_text('z')              # posted, in flight
    (tmp_path / 'out/lib/Def_Y.lean').write_text('y')              # posted, stopped (q128: thawed)
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    pub = tmp_path / 'published'
    (pub / 'lib').mkdir(parents=True)
    (pub / 'plan.json').write_text((P / 'plan.json').read_text())
    for f in ('Def_A.lean', 'Thm_S.lean', 'Thm_Old.lean'):         # Thm_Old: frozen before 54e5524
        (pub / 'lib' / f).write_text((P / 'out' / 'lib' / f).read_text())
    (pub / 'lib' / 'Def_Y.lean').write_text('y')
    (P / 'run_state.json').write_text(json.dumps({'bundle:Z': {'state': 'inflight', 'history': {}, 'job': 'j'},
                                                  'bundle:Y': {'state': 'stop', 'history': {'wa': 1}}}))
    assert CPL.locked_files(str(tmp_path)) == {'Def_A.lean', 'Thm_S.lean', 'Def_Z.lean'}
    (tmp_path / 'out/lib/Def_Y.lean').write_text('y fixed')         # the person's answer, resent by split_run
    (tmp_path / 'out/lib/Thm_Old.lean').write_text('reused name, new text')
    CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    assert (P / 'out/lib/Thm_Old.lean').read_text() == 'reused name, new text'
    assert (P / 'out/lib/Def_Y.lean').read_text() == 'y fixed'
    for f in ('Thm_S.lean', 'Def_Z.lean'):
        (tmp_path / 'out/lib' / f).write_text('changed')
        with pytest.raises(SystemExit, match=f):
            CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
        (tmp_path / 'out/lib' / f).write_text((P / 'out' / 'lib' / f).read_text())
    # while a publisher runs, a statement of the plan it may be sending (not yet posted) is frozen too
    (tmp_path / 'work' / 'plan.json').write_text(json.dumps(dict(json.load(open(P / 'plan.json')), stubs={'S': {'bundles': ['A']}, 'T': {'bundles': ['A']}})))
    (tmp_path / 'out/lib/Thm_T.lean').write_text('t')
    CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)
    (tmp_path / 'out/lib/Thm_T.lean').write_text('t2')
    monkeypatch.setattr(CPL, 'publisher_running_at', lambda d, state=None: True)
    with pytest.raises(SystemExit, match='Thm_T.lean'):
        CP.publish_prep(str(tmp_path), 'src', ['t'], sync=True)


def test_pipeline_thaw_unlocks_unsent_frozen_files_only(tmp_path, monkeypatch):
    # q172 (2026-11-05): bundle E011 stopped on own timeouts after publish_early froze the whole plan; split by
    # hand (carve.py split --only), its seven importers had to import the new E196, but they sat unsent in
    # published/lib, so gen kept their old text (only the stopped E011 was thawed). pipeline.json `thaw`
    # names files a person thaws on purpose: honoured for files never posted and while no publisher runs.
    from p2mlib import carvepipeline as CPL
    P = _prep_dir(tmp_path)
    CP.publish_prep(str(tmp_path), 'src', ['t'])
    pub = tmp_path / 'published'
    (pub / 'lib').mkdir(parents=True)
    (pub / 'plan.json').write_text((P / 'plan.json').read_text())
    for f in ('Def_A.lean', 'Thm_S.lean'):
        (pub / 'lib' / f).write_text((P / 'out' / 'lib' / f).read_text())
    (P / 'run_state.json').write_text(json.dumps({'statement:S': {'state': 'live', 'id': 's', 'history': {}}}))
    assert CPL.locked_files(str(tmp_path)) == {'Def_A.lean', 'Thm_S.lean'}
    (tmp_path / 'pipeline.json').write_text(json.dumps({'thaw': ['Def_A.lean', 'Thm_S.lean']}))
    assert CPL.locked_files(str(tmp_path)) == {'Thm_S.lean'}            # S is live: never thawed
    assert CPL.locked_files(str(tmp_path), running=True) >= {'Def_A.lean', 'Thm_S.lean'}


def test_measure_cache_key_covers_the_imported_carve_modules(tmp_path, monkeypatch):
    # oaiq-010/oaiq-120: a statement measured ok against bundle B008, then a re-plan moved `holderShift`
    # out of B008's reach; the statement's text was unchanged, so its cached "ok" was reused, and three
    # statements failed to publish with "Unknown identifier `holderShift`" (and a piece came back SORRY).
    # The key covers the carve's own imported modules, transitively.
    import carve_measure as M
    m = object.__new__(M.Measure)
    lib = tmp_path / 'lib'
    lib.mkdir()
    m.lib, m.ws, m.times, m.repairs = str(lib), str(tmp_path / 'ws'), {}, {}
    m.plan, m.ext, m.olean = {}, set(), str(tmp_path / 'olean')
    (lib / 'Def_B004.lean').write_text('import Mathlib\ndef h := 1\n')
    (lib / 'Def_B008.lean').write_text('import Mathlib\nimport Definitions.Def_B004\n')
    st = lib / 'Thm_S.lean'
    st.write_text('import Mathlib\nimport Definitions.Def_B008\ntheorem s : h = h := sorry\n')
    m.item_files = lambda kind, n: (str(st), 'Theorems.Thm_S')
    m.apply_recorded = lambda src: None
    calls = []

    def run(path, module, env):
        calls.append(module)
        fake_olean(m.olean_path(module))
        return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
    m.run = run
    m.times['statement:S'] = m.measure('statement:S', {})
    m.measure('statement:S', {})
    assert len(calls) == 1                      # unchanged: cached
    (lib / 'Def_B004.lean').write_text('import Mathlib\n')   # a transitive import changes
    m.measure('statement:S', {})
    assert len(calls) == 2


def _measure_obj(tmp_path, plan):
    import carve_measure as M
    m = object.__new__(M.Measure)
    for x in ('lib', 'sol', 'work', 'olean', 'stage', 'chk'):
        (tmp_path / x).mkdir(exist_ok=True)
    m.lib, m.sol, m.olean, m.stage, m.chk = (str(tmp_path / x) for x in ('lib', 'sol', 'olean', 'stage', 'chk'))
    m.d, m.ws, m.lean_ws = str(tmp_path), str(tmp_path / 'ws'), str(tmp_path)
    m.cfg = {'work': str(tmp_path / 'work')}
    m.plan, m.ext, m.times, m.repairs, m.edges = plan, set(), {}, {}, {}
    m.times_path = str(tmp_path / 'work' / 'times.json')
    m.rp_path = str(tmp_path / 'work' / 'repairs.json')
    m.bundle_names = [b['name'] for b in plan.get('bundles', [])]
    m.allow_false = False
    m.env = lambda: {}
    return M, m


def test_a_kinds_limited_measure_ignores_other_kinds_edge_records(tmp_path):
    # oaiq-081: overlap mode's phase-1 `measure --kinds bundle,statement` failed on a piece's false edge
    # recorded by an earlier full measure (work/edges.json): pieces are measured in the next phase
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {'S': {'bundles': ['A']}},
            'pieces': {'S': {'bundles': ['A'], 'imports': []}}, 'external': []}
    M, m = _measure_obj(tmp_path, plan)
    ok = {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}
    m.times = {'piece:S': ok, 'piece:Gone': ok}
    stale = {'imports': {'Theorems.Thm_T': 'unused'}, 'false': ['Theorems.Thm_T'], 'restore': {}, 'file': 'Sol_S.lean'}
    m.edges = {'piece:S': stale, 'piece:Gone': stale}
    clean = {'imports': {}, 'false': [], 'restore': {}, 'file': 'f'}
    measured = []
    m.measure = lambda item, env, force, repair: measured.append(item) or ok
    m.edge_check = lambda item, env, force: clean
    assert m.run_all(kinds=['bundle', 'statement'])
    assert sorted(measured) == ['bundle:A', 'statement:S']
    rep = json.load(open(tmp_path / 'work' / 'false_edges.json'))
    assert rep['false_edges'] == []
    # a full measure still judges the piece's own record (and never one of an item no longer planned)
    m.edge_check = lambda item, env, force: m.edges[item] if item.startswith('piece') else clean
    assert not m.run_all()
    rep = json.load(open(tmp_path / 'work' / 'false_edges.json'))
    assert [f['item'] for f in rep['false_edges']] == ['piece:S']


def test_a_cached_ok_needs_its_olean(tmp_path):
    # oaiq-096: a repair cut a bundle; the next run took it "ok" from times.json although its .olean had
    # been deleted before the repaired compile, and every importer failed "object file ... does not exist"
    M, m = _measure_obj(tmp_path, {'bundles': [{'name': 'B', 'imports': [], 'nodes': ['x']}]})
    src = tmp_path / 'lib' / 'Def_B.lean'
    src.write_text('import Mathlib\ndef b := 1\n')
    m.item_files = lambda kind, n: (str(src), 'Definitions.Def_B')
    m.apply_recorded = lambda s: None
    calls = []

    def run(path, module, env):
        calls.append(module)
        fake_olean(m.olean_path(module))
        return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
    m.run = run
    m.times['bundle:B'] = m.measure('bundle:B', {})
    m.measure('bundle:B', {})
    assert len(calls) == 1                                  # cached, its olean is there
    os.remove(m.olean_path('Definitions.Def_B'))
    m.measure('bundle:B', {})
    assert len(calls) == 2 and os.path.exists(m.olean_path('Definitions.Def_B'))


def test_a_cached_ok_needs_a_whole_olean_not_an_empty_or_cut_file(tmp_path):
    # q172 (2026-11-10): a power cut mid-measure left zero-byte .olean files; the resumed driver took the
    # statements' cached "ok" because the files existed, and three pieces importing them failed in 1.5 s
    # "failed to read file '...rowsSound9_9_e.olean', invalid header"
    M, m = _measure_obj(tmp_path, {'bundles': [{'name': 'B', 'imports': [], 'nodes': ['x']}]})
    src = tmp_path / 'lib' / 'Def_B.lean'
    src.write_text('import Mathlib\ndef b := 1\n')
    m.item_files = lambda kind, n: (str(src), 'Definitions.Def_B')
    m.apply_recorded = lambda s: None
    calls = []

    def run(path, module, env):
        calls.append(module)
        fake_olean(m.olean_path(module), payload=4096)
        return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
    m.run = run
    m.times['bundle:B'] = m.measure('bundle:B', {})
    o = m.olean_path('Definitions.Def_B')
    whole = open(o, 'rb').read()
    open(o, 'wb').close()                                   # the power cut: a zero-byte file
    m.measure('bundle:B', {})
    assert len(calls) == 2
    open(o, 'wb').write(whole[:4096])                       # cut at a block boundary
    m.measure('bundle:B', {})
    assert len(calls) == 3
    m.measure('bundle:B', {})
    assert len(calls) == 3                                  # whole again: the cached ok stands


def test_the_edge_check_recompiles_a_piece_whose_olean_is_not_whole(tmp_path):
    # q172: the power cut also left zero-byte EdgeChk .olean files, which the edge check reads
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {'S': {'bundles': ['A']}},
            'pieces': {'S': {'bundles': ['A'], 'imports': []}}, 'external': []}
    M, m = _measure_obj(tmp_path, plan)
    m.item_files = lambda kind, n: (str(tmp_path / 'sol' / 'Sol_S.lean'), None)
    m.chk_text = lambda n: 'import Mathlib\n'
    compiled = []
    m.run = lambda path, module, env: compiled.append(module) or fake_olean(m.olean_path(module))
    mod = m.chk_module('S')
    os.makedirs(os.path.dirname(m.olean_path(mod)), exist_ok=True)
    open(m.olean_path(mod), 'wb').close()
    assert m.compiled_module('piece:S', {}) == (mod, ['solution'])
    assert compiled == [mod]
    m.compiled_module('piece:S', {})
    assert compiled == [mod]                                # whole now: read as it is


def test_a_repair_whose_cut_text_was_ok_before_compiles_it_again(tmp_path, monkeypatch):
    # the repair loop: the regenerated text fails (its .olean deleted first), the recorded cut gives the
    # text an earlier run measured "ok"; that entry has no .olean now, so the cut text is compiled
    M, m = _measure_obj(tmp_path, {'bundles': [{'name': 'B', 'imports': [], 'nodes': ['x']}]})
    src = tmp_path / 'lib' / 'Def_B.lean'
    good = 'import Mathlib\ndef b := 1\n'
    src.write_text(good)
    m.times['bundle:B'] = {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': [], 'key': m.cache_key(str(src))}
    src.write_text('import Mathlib\nvariable (h : Foo)\ndef b := 1\n')
    m.item_files = lambda kind, n: (str(src), 'Definitions.Def_B')
    m.apply_recorded = lambda s: None
    m.record = lambda s, cut: None
    compiled = []

    def run(path, module, env):
        text = open(path).read()
        compiled.append(text)
        o = m.olean_path(module)
        if os.path.exists(o):
            os.remove(o)
        if 'Foo' in text:
            return {'secs': 1.0, 'ok': False, 'errors': ['error: Foo'], 'axioms': []}, 'error'
        os.makedirs(os.path.dirname(o), exist_ok=True)
        open(o, 'w').close()
        return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
    m.run = run
    monkeypatch.setattr(M.RP, 'repair', lambda text, out, statement=False: (good, ['variable (h : Foo)']))
    r = m.measure('bundle:B', {})
    assert r['ok'] and compiled[-1] == good and os.path.exists(m.olean_path('Definitions.Def_B'))


def test_profile_diagnoses_serialization_kernel_and_elaboration():
    import carve_measure as M
    ser = 'cumulative profiling times:\n\telaboration 102ms\n\t.olean serialization 91.2s\n\ttype checking 0.3s\n'
    p = M.parse_profile(ser)
    assert p['categories']['.olean serialization'] == 91.2 and abs(p['categories']['elaboration'] - 0.102) < 1e-9
    kind, msg = M.diagnose_profile(p, 92.0, ['OAI.KL.bottInterKernelFirst_surjective'])
    assert kind == 'serialization' and 'abbrev' in msg and 'bottInterKernelFirst_surjective' in msg
    kern = ('[Elab.command] [130.5] ✅️ def ratAdd_comp := by exact Procedure.ratAdd.comp\n'
            '  [Kernel] [123.4] ✅️ typechecking declarations [OAI.Procedure.ratAdd_comp]\n'
            '  [Kernel] [2.0] ✅️ typechecking declarations [OAI.Procedure.small]\n'
            'cumulative profiling times:\n\telaboration 4.1s\n\ttype checking 125.6s\n\t.olean serialization 1.2s\n')
    p = M.parse_profile(kern)
    assert p['kernel'][0] == [123.4, 'OAI.Procedure.ratAdd_comp']
    kind, msg = M.diagnose_profile(p, 131.0, ['a', 'b'])
    assert kind == 'kernel' and msg.startswith('kernel-bound declaration OAI.Procedure.ratAdd_comp: 123 s')
    assert 'cost_factors' in msg and 'accept_over' in msg
    el = '[Elab.command] [80.0] ✅️ theorem slow : x := by fun_prop\ncumulative profiling times:\n\telaboration 80s\n'
    kind, msg = M.diagnose_profile(M.parse_profile(el), 85.0, ['slow'])
    assert kind == 'elaboration' and 'theorem slow' in msg


def test_name_check_lookups_run_a_few_at_a_time_with_progress(tmp_path, monkeypatch):
    # oaiq-088: `names` took 30 min for ~110 planned names, one lookup at a time, with no output
    import threading
    import time
    lock, live, peak = threading.Lock(), [0], [0]

    def lookup(kind, name):
        with lock:
            live[0] += 1
            peak[0] = max(peak[0], live[0])
        time.sleep(0.02)
        with lock:
            live[0] -= 1
        if name == 'bad':
            raise RuntimeError('503')
        return {'id': name} if name.startswith('L') else None
    said = []
    keys = [('statement', 'S%d' % i) for i in range(20)] + [('bundle', 'L0'), ('bundle', 'bad')]
    got = CP.prefetch_names(lookup, keys, say=said.append, every=0.0)
    assert peak[0] <= CP.NAME_CHECK_WORKERS and peak[0] > 1
    assert got[('bundle', 'L0')] == {'id': 'L0'} and got[('statement', 'S3')] is None
    assert ('bundle', 'bad') not in got
    assert said[0].startswith('names: looking up 22') and said[-1].startswith('names: 22/22 looked up')
    assert any('bad' in s and 'failed' in s for s in said)


def test_name_check_reconciles_from_the_prefetched_lookups(tmp_path, monkeypatch):
    from p2mlib import splitrun as R
    out, work = tmp_path / 'out', tmp_path / 'work'
    (out / 'lib').mkdir(parents=True)
    work.mkdir()
    (out / 'lib' / 'Def_B0.lean').write_text('def b := 1\n')
    (out / 'lib' / 'Thm_A_t.lean').write_text('theorem A.t : True := trivial\n')
    plan = {'bundles': [{'name': 'B0', 'imports': [], 'nodes': ['b']}], 'stubs': {'A.t': {'bundles': ['B0']}},
            'pieces': {'A.t': {'bundles': ['B0'], 'imports': []}}, 'external': []}
    (work / 'plan.json').write_text(json.dumps(plan))
    asked = []

    class Live:
        def existing(self, kind, name):
            asked.append((kind, name))
            return None
    monkeypatch.setattr(R, 'LiveApi', Live)
    ok, msg = CP.name_check({'out': str(out), 'work': str(work)})
    assert ok, msg
    assert sorted(asked) == [('bundle', 'B0'), ('statement', 'A.t')]          # once each, prefetched
    # q153 (2026-11-08): a split mid-measure re-runs `names`, and 4,591 lookups took 21 min; a lookup younger than
    # NAMES_CACHE_HOURS is reused (the publisher's own reconcile still guards against a name taken since)
    asked.clear()
    (out / 'lib' / 'Thm_A_u.lean').write_text('theorem A.u : True := trivial\n')
    plan['stubs']['A.u'] = {'bundles': ['B0']}
    plan['pieces']['A.u'] = {'bundles': ['B0'], 'imports': []}
    (work / 'plan.json').write_text(json.dumps(plan))
    ok, msg = CP.name_check({'out': str(out), 'work': str(work)})
    assert ok, msg
    assert asked == [('statement', 'A.u')]                                     # only the new name
    cache = json.load(open(work / 'names_cache.json'))
    for v in cache.values():
        v['t'] -= (CP.NAMES_CACHE_HOURS + 1) * 3600
    (work / 'names_cache.json').write_text(json.dumps(cache))
    asked.clear()
    assert CP.name_check({'out': str(out), 'work': str(work)})[0]
    assert len(asked) == 3                                                     # stale: all looked up again


def test_name_check_keeps_live_names_past_the_expiry_and_saves_as_it_goes(tmp_path, monkeypatch):
    # q259 (2026-11-15): the 24 h expiry re-asked all 18,194 names (9.5 h), and a stopped run saved none of them
    from p2mlib import splitrun as R
    out, work = tmp_path / 'out', tmp_path / 'work'
    (out / 'lib').mkdir(parents=True)
    work.mkdir()
    (out / 'lib' / 'Def_B0.lean').write_text('def b := 1\n')
    (out / 'lib' / 'Thm_A_t.lean').write_text('theorem A.t : True := trivial\n')
    plan = {'bundles': [{'name': 'B0', 'imports': [], 'nodes': ['b']}], 'stubs': {'A.t': {'bundles': ['B0']}},
            'pieces': {'A.t': {'bundles': ['B0'], 'imports': []}}, 'external': []}
    (work / 'plan.json').write_text(json.dumps(plan))
    asked = []

    class Live:
        def existing(self, kind, name):
            asked.append((kind, name))
            return {'id': 'x', 'author': 'me', 'definition': 'def b := 1\n'} if kind == 'bundle' else None
    monkeypatch.setattr(R, 'LiveApi', Live)
    assert CP.name_check({'out': str(out), 'work': str(work)})[0]
    cache = json.load(open(work / 'names_cache.json'))
    for v in cache.values():
        v['t'] -= (CP.NAMES_CACHE_HOURS + 1) * 3600
    (work / 'names_cache.json').write_text(json.dumps(cache))
    asked.clear()
    assert CP.name_check({'out': str(out), 'work': str(work)})[0]
    assert asked == [('statement', 'A.t')]                 # the live bundle is not asked again; the free name is
    saves = []
    got = CP.prefetch_names(lambda k, n: n, [('statement', 'a'), ('statement', 'b')], say=lambda m: None,
                            save=lambda g: saves.append(dict(g)), save_every=0.0)
    assert got == {('statement', 'a'): 'a', ('statement', 'b'): 'b'} and len(saves) == 2 and saves[-1] == got


# ---- the verifier elaborates synchronously (q128, 2026-10-30) -----------------------------------
# Bundles OAIQ023F039 and F028 measured clean with plain `lean -j1 -DautoImplicit=false`, and the verifier
# timed out at `«abstract nested proofs»`; with `-DElab.async=false` the same files failed locally as on the
# server. Every local compile of a file the verifier will compile passes the flag.

def test_measure_compiles_with_synchronous_elaboration(tmp_path, monkeypatch):
    import carve_measure as M
    from p2mlib import localcheck as L
    assert '-DElab.async=false' in L.VERIFIER_FLAGS and '-DautoImplicit=false' in L.VERIFIER_FLAGS
    m = object.__new__(M.Measure)
    m.olean, m.stage, m.lean_ws = str(tmp_path / 'olean'), str(tmp_path / 'stage'), str(tmp_path)
    src = tmp_path / 'Def_B.lean'
    src.write_text('def b := 1\n')
    seen = []

    class R:
        returncode, stdout, stderr = 0, '', ''
    monkeypatch.setattr(M, 'run_lean', lambda args, cwd, env: seen.append(args) or (0, '', 0.0, 0))
    m.run(str(src), 'Definitions.Def_B', {})
    m.run(str(src), None, {})
    assert all(a[:2] == ['lean', '-j1'] and '-DElab.async=false' in a and '-DautoImplicit=false' in a
               for a in seen) and len(seen) == 2


def test_profile_compiles_with_synchronous_elaboration(tmp_path, monkeypatch):
    M, m = _measure_obj(tmp_path, {'bundles': [{'name': 'B', 'imports': [], 'nodes': ['x']}]})
    src = tmp_path / 'lib' / 'Def_B.lean'
    src.write_text('def b := 1\n')
    seen = []

    class R:
        returncode, stdout, stderr = 0, 'cumulative profiling times:\n\telaboration 1s\n', ''
    monkeypatch.setattr(M.subprocess, 'run', lambda args, **k: seen.append(args) or R())
    m.profile('bundle:B', {}, secs=1.0)
    assert '-DElab.async=false' in seen[0] and '-Dprofiler=true' in seen[0]


def test_an_ok_measured_with_asynchronous_elaboration_is_measured_again(tmp_path):
    # a times.json entry from before the flag (key: the text's sha1 alone) is no evidence the verifier
    # accepts the file (q128's F028 was such an "ok"); entries keyed with the flags are reused
    import hashlib
    M, m = _measure_obj(tmp_path, {'bundles': [{'name': 'B', 'imports': [], 'nodes': ['x']}]})
    src = tmp_path / 'lib' / 'Def_B.lean'
    src.write_text('import Mathlib\ndef b := 1\n')
    m.item_files = lambda kind, n: (str(src), 'Definitions.Def_B')
    m.apply_recorded = lambda s: None
    o = m.olean_path('Definitions.Def_B')
    fake_olean(o)
    old_key = hashlib.sha1(src.read_bytes()).hexdigest()
    assert m.cache_key(str(src)) != old_key
    m.times['bundle:B'] = {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': [], 'key': old_key}
    calls = []

    def run(path, module, env):
        calls.append(module)
        fake_olean(o)
        return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
    m.run = run
    m.times['bundle:B'] = m.measure('bundle:B', {})
    assert calls == ['Definitions.Def_B'] and m.times['bundle:B']['key'] == m.cache_key(str(src))
    m.measure('bundle:B', {})
    assert len(calls) == 1                                  # keyed with the flags: reused


def test_oai_port_check_compiles_with_synchronous_elaboration(tmp_path, monkeypatch):
    import oai_port as OP
    seen = []

    class R:
        returncode, stdout, stderr = 0, "'solution' depends on axioms: [propext]\n", ''
    monkeypatch.setattr(OP.subprocess, 'run', lambda args, **k: seen.append(args) or R())
    res = OP.check('import Mathlib\n\ntheorem solution : True := trivial\n', ['import Mathlib'], 'N.t',
                   str(tmp_path), ws=str(tmp_path))
    assert res['errors'] == 0 and seen[0][:4] == ['lake', 'env', 'lean', '-j1']
    assert '-DElab.async=false' in seen[0] and '-DautoImplicit=false' in seen[0]


def test_rewire_check_compiles_with_synchronous_elaboration(tmp_path, monkeypatch):
    import rewire as RW
    seen = []

    class R:
        returncode, stdout, stderr = 0, '', ''
    monkeypatch.setattr(RW.subprocess, 'run', lambda args, **k: seen.append(args) or R())
    monkeypatch.setattr(RW, 'workspace', lambda: str(tmp_path))
    f = tmp_path / 'Sol.lean'
    f.write_text('theorem solution : True := trivial\n')
    ok, _ = RW.check(str(f))
    assert ok and seen[1][:3] == ['lake', 'env', 'lean'] and '-DElab.async=false' in seen[1]


def test_prune_check_compiles_with_synchronous_elaboration(tmp_path, monkeypatch):
    import sys
    import prune_solution as PS
    seen = []

    from p2mlib import localcheck
    monkeypatch.setattr(localcheck, 'run_lean', lambda args, cwd, env=None: seen.append(args) or (0, '', 1.0, 100))
    monkeypatch.setattr(PS, 'prune_by_lean', lambda f: 'theorem solution : True := trivial\n')
    monkeypatch.setenv('P2M_WORKSPACE', str(tmp_path))
    f = tmp_path / 'Sol.lean'
    f.write_text('theorem solution : True := trivial\n')
    monkeypatch.setattr(sys, 'argv', ['prune_solution.py', str(f), '--check'])
    PS.main()
    assert seen[0][:3] == ['lake', 'env', 'lean'] and '-DElab.async=false' in seen[0]


def test_a_new_carve_keeps_openais_own_mathlib_imports_and_an_old_one_keeps_its_choice(tmp_path):
    # q153 (2026-11-08): `import Mathlib` alone peaks at 6,551 MiB of the verifier's ~7 GiB, while the narrow imports
    # OpenAI's PlanarPacking files used peak at 1-3 GiB. dbenbenn: "make sure that later carves use specific Mathlib
    # modules when possible". A carve configured before keeps `true`: its published files must not change
    ws = tmp_path / 'ws'
    (ws / 'Definitions').mkdir(parents=True)
    new = CP.make_config(str(tmp_path), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws), None)
    assert new['collapse_mathlib'] is False
    old = CP.make_config(str(tmp_path), 'F', 'Main', 'OAI.Fam.main', [], 'FAM', [], 40, 0.0, str(ws),
                         {'collapse_mathlib': True})
    assert old['collapse_mathlib'] is True


def test_listing_a_bundles_constants_leaves_the_lean_cap_to_the_wrapper(tmp_path, monkeypatch):
    """The `lake` wrapper queues the run for a slot. Waiting here until fewer than three `lean`
    processes existed starved for hours on a box that always runs more (q876, 2026-12-23)."""
    ran = []

    def fake_run(cmd, **kw):
        ran.append(cmd[0])
        return CP.subprocess.CompletedProcess(cmd, 0, stdout='14\n' if cmd[0] == 'pgrep' else 'X.f\n', stderr='')

    def no_wait(secs):
        raise AssertionError('waited for other lean processes')
    monkeypatch.setattr(CP.subprocess, 'run', fake_run)
    monkeypatch.setattr(CP.time, 'sleep', no_wait)
    assert CP.lean_constants(str(tmp_path), 'Definitions.Def_A') == ['X.f']
    assert ran == ['lake']


def test_a_bundles_constants_are_asked_of_lean_once_per_compiled_module(tmp_path, monkeypatch):
    monkeypatch.setenv('HOME', str(tmp_path / 'home'))
    olean = tmp_path / '.lake/build/lib/lean/Definitions/Def_A.olean'
    olean.parent.mkdir(parents=True)
    olean.write_bytes(b'one')
    ran = []

    def fake_run(cmd, **kw):
        ran.append(cmd)
        return CP.subprocess.CompletedProcess(cmd, 0, stdout='X.f%d\n' % len(ran), stderr='')
    monkeypatch.setattr(CP.subprocess, 'run', fake_run)
    ask = lambda: CP.lean_constants(str(tmp_path), 'Definitions.Def_A')
    assert ask() == ask() == ['X.f1'] and len(ran) == 1
    olean.write_bytes(b'two')                                # rebuilt with other content
    assert ask() == ['X.f2']
    olean.unlink()                                           # not compiled where we look: never cached
    assert ask() == ['X.f3'] and ask() == ['X.f4']


def test_a_statement_whose_text_means_something_else_after_the_proofs_imports_is_checked_as_a_module(tmp_path):
    # q903, 2026-12-27 (ShaFiniteness.Jets.Workshop.testO_flow): the statement says `depth` under `open Arch`; the proof
    # also imports a bundle with a nearer `depth`, so the statement's text, elaborated again after the proof, failed and
    # the driver held a proof that the verifier accepts
    plan = {'bundles': [{'name': 'A', 'imports': [], 'nodes': ['x']}], 'stubs': {'S': {'bundles': ['A']}},
            'pieces': {'S': {'bundles': ['A'], 'imports': []}}, 'external': []}
    M, m = _measure_obj(tmp_path, plan)
    sol = 'import Mathlib\nlemma a : True := trivial\n\ntheorem solution : True := a\n'
    (tmp_path / 'sol' / 'Sol_S.lean').write_text(sol)
    (tmp_path / 'lib' / 'Thm_S.lean').write_text('import Mathlib\nlemma S : depth := by\n  sorry\n')
    texts = []

    def run(where):
        def go(path, module, env):
            t = open(path).read()
            texts.append(t)
            bad = [i for i, l in enumerate(t.split('\n'), 1) if where in l]
            if bad:
                return {'secs': 1.0, 'ok': False, 'errors': ['e'], 'axioms': []}, '%s:%d:4: error: no\n' % (path, bad[0])
            fake_olean(m.olean_path(module))
            return {'secs': 1.0, 'ok': True, 'errors': [], 'axioms': []}, ''
        return go
    m.run = run('lemma S : depth')
    assert not m.measure('piece:S', {}, repair=False)['ok']             # no .olean of the statement: no second check
    os.makedirs(os.path.dirname(m.olean_path('Theorems.Thm_S')), exist_ok=True)
    fake_olean(m.olean_path('Theorems.Thm_S'))
    del texts[:]
    r = m.measure('piece:S', {}, repair=False)
    assert r['ok'] and r['check'] == 'module' and len(texts) == 2
    assert 'import Theorems.Thm_S\n' in texts[1] and 'lemma S : depth' not in texts[1] and '@S := @solution' in texts[1]
    m.times['piece:S'] = r
    assert m.measure('piece:S', {}, repair=False) is r and len(texts) == 2      # the cached record stands
    m.times.clear()
    m.run = run('lemma a')                                               # an error of the proof itself: one check
    del texts[:]
    assert not m.measure('piece:S', {}, repair=False)['ok'] and len(texts) == 1
