"""p2mlib.oaiport: porting an openai/math result to one file or to workspace modules.

Each test pins a behaviour that went wrong once on a live port (2026-10-18): a bundle declaration
dropped by its last component took OpenAI's own GlobularSet.Hom.id; an anonymous or local/scoped
instance survived and became a second instance; a named instance with a priority read as
anonymous; a dropped declaration left its `… in` modifier to hit the next command; the target
rename hit structure fields, constructors and `| main` cases; a patch that matched twice was applied
anyway; a root-level compatibility lemma clashed across bundles; a restarted queue lost or repeated
attempts. Small fixture files, no Lean, no network."""
import os
import re

import pytest

from p2mlib import oaiport as O

FIX = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'oaiport_fixtures')
O_COMPAT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean', 'compat_4_34.lean')


def fix(name):
    return open(os.path.join(FIX, name), encoding='utf-8').read()


# ---------------------------------------------------------------- what a bundle declares

def test_bundle_names_are_full_names_with_instances():
    names, anon = O.bundle_decl_names(fix('bundle.lean'))
    assert {'OAI.Glob.Hom', 'OAI.Glob.Hom.id', 'OAI.Glob.Row', 'OAI.Glob.stated'} <= names
    # a named instance with a priority is named, and a scoped instance counts
    assert 'OAI.Glob.rowNonempty' in names and 'OAI.Glob.scopedInst' in names
    # `_root_.` means the root
    assert 'rootLevelThing' in names
    # the anonymous instance by namespace and header
    assert anon == {('OAI.Glob', 'instance : Inhabited (Row d)')}


# ---------------------------------------------------------------- dropping them from the port

def test_drop_by_full_name_never_by_last_component():
    names, anon = O.bundle_decl_names(fix('bundle.lean'))
    out, dropped = O.drop_declarations(fix('merged.lean'), names, anon)
    # the bundle's own declarations go
    assert 'OAI.Glob.Hom.id' in dropped and 'OAI.Glob.Row' in dropped
    assert not re.search(r'^structure Hom where\n  f : Nat', out, re.M)
    # OpenAI's own Hom.comp and Other.Hom / Other.Hom.id stay (same last components)
    assert 'def comp (a b : Hom)' in out
    assert 'def Hom.id : Hom := ⟨0⟩' in out and 'structure Hom where\n  g : Nat' in out


def test_instances_named_local_scoped_and_anonymous_are_dropped():
    names, anon = O.bundle_decl_names(fix('bundle.lean'))
    out, dropped = O.drop_declarations(fix('merged.lean'), names, anon)
    assert 'rowNonempty' not in out                        # named, with a priority
    assert 'scopedInst' not in out                         # scoped in the bundle, local in the port
    assert 'instance : Inhabited (Row d)' not in out       # anonymous, same header
    assert 'instance : Nonempty (Row 0)' in out            # anonymous, different header: kept
    assert 'rootLevelThing' not in out


def test_a_dropped_declaration_takes_its_in_modifiers_along():
    names, anon = O.bundle_decl_names(fix('bundle.lean'))
    out, _ = O.drop_declarations(fix('merged.lean'), names, anon)
    assert 'theorem stated' not in out
    assert 'attribute [-simp] Nat.add_comm in' not in out and 'omit u in' not in out
    # a modifier above a kept declaration stays
    assert 'open Nat in\ntheorem keptAfterModifier' in out


def test_universe_lists_already_declared_at_the_top_are_stripped():
    text = 'universe u v\n\ntheorem a.{u} : True := trivial\ndef b.{u, w} : Nat := 0\n'
    out = O.strip_declared_universes(text)
    assert 'theorem a : True' in out
    assert 'def b.{u, w}' in out                           # w is not declared: kept as is


# ---------------------------------------------------------------- renaming the target

def test_target_rename_spares_fields_constructors_cases_and_other_names():
    out = O.rename_target(fix('rename.lean'), 'OAI.Fold.main')
    assert 'theorem main_oai : True := helper' in out
    assert 'theorem uses_main : True := main_oai' in out
    assert 'Fold.main_oai' in out and 'OAI.Fold.main_oai' in out
    # a structure field, its assignments (with or without binders, inline), a constructor and a case
    assert '  main : Nat' in out and '  main := 1' in out and '{ main := j' in out
    assert '  | main\n' in out and '| .main => 0' in out
    # field access and Mathlib names untouched
    assert 'c.main = c.main' in out and 'Nat.succ 0' in out
    # another namespace's `main` untouched
    assert 'namespace Elsewhere\ntheorem main : True := trivial\ntheorem uses_other : True := main\n' in out


def test_target_rename_needs_exactly_one_declaration():
    with pytest.raises(O.PortError, match='exactly one'):
        O.rename_target(fix('rename.lean'), 'OAI.Fold.absent')


# ---------------------------------------------------------------- patches

def test_patches_apply_their_count_and_report_every_mismatch():
    files = {'A.lean': 'x := 1\nx := 1\n', 'B.lean': 'y := 2\n'}
    out = O.apply_patches(files, [{'old': 'x := 1\n', 'new': 'x := 3\n', 'count': 2},
                                  {'old': 'y := 2\n', 'new': 'y := 4\n'}])
    assert out == {'A.lean': 'x := 3\nx := 3\n', 'B.lean': 'y := 4\n'}
    with pytest.raises(O.PortError) as e:
        O.apply_patches(files, [{'old': 'x := 1\n', 'new': 'z'}, {'old': 'nowhere', 'new': 'z'}])
    msg = str(e.value)
    assert 'applies 2 times, want 1' in msg and 'applies 0 times, want 1' in msg
    # a later patch may rewrite an earlier one's output (posteriorreplicas: `infer_instance`, then
    # its replacement amended): each is counted against the text as the earlier ones left it
    chain = [{'old': 'y := 2', 'new': 'y := f'}, {'old': 'y := f', 'new': 'y := g'}]
    assert O.apply_patches({'B.lean': 'y := 2\n'}, chain) == {'B.lean': 'y := g\n'}
    # one text works too
    assert O.apply_patches('y := 2\n', [{'old': 'y := 2', 'new': 'y := 5'}]) == 'y := 5\n'


# ---------------------------------------------------------------- the compatibility block

COMPAT = """section OAICompat434
theorem ite_eq_left {α : Sort _} {p : Prop} {_ : Decidable p} {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h
alias Finset.prod_le_prod₀ := Finset.prod_le_prod
end OAICompat434
"""


def test_compat_block_in_a_namespace_turns_aliases_into_rewrites():
    block, rewrites = O.compat_block(COMPAT, 'OAI')
    assert block.startswith('namespace OAI\n') and block.rstrip().endswith('end OAI')
    assert 'theorem ite_eq_left' in block
    # an alias inside the namespace would create OAI.Finset and shadow Mathlib's Finset in
    # `open Finset` (CPTSeparation): it becomes a rewrite of the sources instead
    assert 'alias' not in block
    assert rewrites == {'Finset.prod_le_prod₀': 'Finset.prod_le_prod'}
    src = 'exact Finset.prod_le_prod₀ h1 h2\nexact Finset.prod_le_prod₀\' h\n'
    assert O.apply_rewrites(src, rewrites) == "exact Finset.prod_le_prod h1 h2\nexact Finset.prod_le_prod₀' h\n"
    # the old root-level block, on request
    root, rw = O.compat_block(COMPAT, None)
    assert root == COMPAT and rw == {}


def test_the_three_finset_aliases_are_rewritten_in_every_form():
    # ErdosGallai and RepeatedLocalization (2026-10-19) needed hand renames of
    # Finset.prod_le_prod₀ / prod_le_one₀ / one_le_prod₀ (they ran a job copy of port_modules that
    # dropped the aliases without rewriting). Pinned here: qualified uses after `apply`/`exact`, in
    # parentheses, and bare uses under `open Finset`; never a longer name or another namespace's
    block, rw = O.compat_block(open(O_COMPAT, encoding='utf-8').read(), 'OAI')
    assert {'Finset.prod_le_prod₀', 'Finset.prod_le_one₀', 'Finset.one_le_prod₀'} <= set(rw)
    src = ('      apply Finset.prod_le_prod₀\n'
           '    exact le_mul (Finset.one_le_prod₀ (fun l _ => h l))\n'
           '  exact Finset.prod_le_one₀ (fun _ _ => h0 _)\n'
           'open Finset in\n'
           'theorem t : x := prod_le_prod₀ h1 h2\n'
           'theorem u : y := Other.prod_le_prod₀ h\n'
           'theorem v : z := Finset.prod_le_prod₀_aux\n')
    out = O.apply_rewrites(src, rw)
    assert 'apply Finset.prod_le_prod\n' in out and '(Finset.one_le_prod (fun' in out
    assert 'exact Finset.prod_le_one (fun' in out
    assert 'theorem t : x := Finset.prod_le_prod h1 h2' in out
    assert 'Other.prod_le_prod₀ h' in out and 'Finset.prod_le_prod₀_aux' in out
    # without `open Finset` a bare name is someone else's and stays
    assert O.apply_rewrites('theorem t : x := prod_le_prod₀ h\n', rw) == 'theorem t : x := prod_le_prod₀ h\n'


# OpenAI's Mathlib (d13f23b) has `TensorProduct.inductionOn z tmul add`, its zero case taken from
# `tmul 0 0`; ours (0df444a) has only `induction_on z zero tmul add`. The port used to rename and
# insert `| zero => simp only [map_zero]` at the `induction` line's indentation: too weak for most
# goals (ComparatorModel, Boone–Higman: `0 ∈ C`, `Commute _ 0`, a `Module.compHom` smul) and
# misplaced when that line is indented differently from its alternatives (Boone–Higman Corners).

def test_tensor_induction_uses_the_compat_eliminator_and_inserts_no_zero_case():
    src = fix('tensor_induction.lean')
    out = O.core_rewrites(src)
    assert 'TensorProduct.inductionOn' not in out and '| zero' not in out
    assert out.count('induction z using OAI.tensorInductionOn with\n') == 3
    assert '  induction w using OAI.tensorInductionOn with\n' in out
    assert '  induction z using OAI.tensorInductionOn\n  · exact' in out
    assert 'OAI.tensorInductionOn z h fun' in out
    # every alternative and bullet is left exactly as OpenAI wrote it
    assert out.replace('OAI.tensorInductionOn', 'TensorProduct.inductionOn') == src
    # ours is left alone, and a root-level compat block means a root-level name
    assert O.core_rewrites('TensorProduct.induction_on z') == 'TensorProduct.induction_on z'
    assert O.core_rewrites('using TensorProduct.inductionOn with', None) == 'using tensorInductionOn with'


# OpenAI's Mathlib (d13f23b) names `FreeGroup.induction_on`'s first case `one`; ours (0df444a) names
# it `C1`, so `induction w using FreeGroup.induction_on with | one => …` fails ("Invalid alternative
# name `one`: Expected `C1`"; Eilenberg–Ganea UnitaryWords, 2026-10-24, and 24 files of openai/math).
# Every use becomes the compat block's `freeGroupInductionOn`, OpenAI's signature and case names.

def test_freegroup_induction_uses_the_compat_eliminator():
    src = ('  induction w using FreeGroup.induction_on with\n  | one => simp\n  | of i => simp\n'
           '  | inv_of i hi => simp [hi]\n  | mul a b ha hb => simp [ha, hb]\n'
           'theorem t : P w := FreeGroup.induction_on w h1 hof hinv hmul\n')
    out = O.core_rewrites(src)
    assert 'FreeGroup.induction_on' not in out
    assert '  induction w using OAI.freeGroupInductionOn with\n  | one => simp\n' in out
    assert out.replace('OAI.freeGroupInductionOn', 'FreeGroup.induction_on') == src
    # other names are left alone, and a root-level compat block means a root-level name
    assert O.core_rewrites('FreeGroup.induction_on_x FreeAddGroup.induction_on') == \
        'FreeGroup.induction_on_x FreeAddGroup.induction_on'
    assert O.core_rewrites('using FreeGroup.induction_on with', None) == 'using freeGroupInductionOn with'


def test_the_compat_block_declares_the_freegroup_eliminator_with_case_one():
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    m = re.search(r'^@\[elab_as_elim\]\ntheorem freeGroupInductionOn\b(.*?):=', block, re.M | re.S)
    assert m and '(one :' in m.group(1)


def test_the_compat_block_declares_the_eliminator_outside_a_tensorproduct_namespace():
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^@\[elab_as_elim\]\ntheorem tensorInductionOn\b', block, re.M)
    # an OAI.TensorProduct namespace would capture `open TensorProduct` inside `namespace OAI.…`
    assert not re.search(r'^(theorem|lemma|def|namespace) TensorProduct\b', block, re.M)


@pytest.mark.lean
def test_tensor_induction_shapes_compile_against_the_workspace_mathlib(tmp_path):
    from p2mlib import carve as C
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    f = tmp_path / 'TensorFix.lean'
    f.write_text('import Mathlib\n\n' + block + '\n' + O.core_rewrites(fix('tensor_induction.lean')),
                 encoding='utf-8')
    out = C.compile_file(str(f), None, str(tmp_path / 'olean'))
    assert 'Ambiguous namespace' not in out, out


def test_the_compat_block_declares_a_simp_lemma_for_numerals_below_infty():
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^@\[simp\]\ntheorem ofNat_le_infty\b', block, re.M)


@pytest.mark.lean
def test_simp_closes_a_numeral_le_infty_with_the_compat_block(tmp_path):
    from p2mlib import carve as C
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    f = tmp_path / 'OfNatInfty.lean'
    # the scope after the block, as in a port (Compat.lean is imports + block; files open scopes after
    # importing it): before it, ContDiff's `ω` notation broke the block's `fun ω =>` lemmas (q251, q258)
    f.write_text('import Mathlib\n\n' + block + '\nopen scoped ContDiff\n'
                 'example : (2 : WithTop ℕ∞) ≤ ∞ := by simp\n'
                 'example : (3 : WithTop ℕ∞) ≤ ∞ := by simp\n', encoding='utf-8')
    out = C.compile_file(str(f), None, str(tmp_path / 'olean'))
    assert 'error' not in out, out


def test_the_compat_block_declares_unitization_inr_le_inr_iff():
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem _root_\.Unitization\.inr_le_inr_iff\b', block, re.M)


@pytest.mark.lean
def test_unitization_inr_le_inr_iff_compiles_and_is_found_under_open_unitization(tmp_path):
    from p2mlib import carve as C
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    f = tmp_path / 'InrLe.lean'
    f.write_text('import Mathlib\n\n' + block + '\nopen Unitization\n'
                 'example {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b : A}\n'
                 '    (h : a ≤ b) : (a : Unitization ℂ A) ≤ b := inr_le_inr_iff.mpr h\n', encoding='utf-8')
    out = C.compile_file(str(f), None, str(tmp_path / 'olean'))
    assert 'error' not in out, out


# ---------------------------------------------------------------- the submit queue's logs

def test_the_queue_rebuilds_each_goal_from_its_log():
    st = O.state_from_log(fix('sub_log.txt'))
    # three finished attempts (the first made outside the queue); the killed one does not count
    assert st == {'attempts': 3, 'verdict': 'ACCEPTED', 'id': 's3', 'msg': ''}
    assert O.state_from_log('') is None
    assert O.classify_attempt('ALREADY-PROVED by someone')[0] == 'REFUSED'
    assert O.classify_attempt('verdict TIMEOUT s9\nnot accepted: timed out')[:2] == ('TIMEOUT', 's9')
    assert O.classify_attempt('verdict WRONG s9\nnot accepted: wrong answer')[0] == 'REJECTED'
    assert O.classify_attempt('submission queued') is None


def test_the_submit_queue_reconciles_from_logs_and_limits_retries(tmp_path):
    import importlib.util
    import json
    spec = importlib.util.spec_from_file_location(
        'oai_submit', os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                                   'scripts', 'oai_submit.py'))
    S = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(S)
    (tmp_path / 'results').mkdir()
    (tmp_path / 'sub_done.log').write_text(fix('sub_log.txt'))
    (tmp_path / 'sub_slow.log').write_text('=== t\nverdict TIMEOUT s5\nnot accepted: timed out\n')
    (tmp_path / 'results' / 'slow.json').write_text(json.dumps({'target': 'OAI.X.slow', 'secs': 120.0}))
    (tmp_path / 'results' / 'fast.json').write_text(json.dumps({'target': 'OAI.X.fast', 'secs': 30.0}))
    (tmp_path / 'sub_fast.log').write_text('=== t\nverdict TIMEOUT s6\nnot accepted: timed out\n')
    q = S.Queue(str(tmp_path))
    q.reconcile(['done', 'slow', 'fast', 'fresh'])
    st = q.load()
    assert st['done'] == {'attempts': 3, 'verdict': 'ACCEPTED', 'id': 's3', 'msg': ''}
    assert 'fresh' not in st
    # a file over ~90 s gets one attempt; a faster one gets an unchanged retry
    assert q.terminal(st['slow'], 'slow') and not q.terminal(st['fast'], 'fast')
    assert q.terminal(st['done'], 'done')


# ---------------------------------------------------------------- the soundness guard

def test_guard_problems_find_metaprogramming_and_the_prelude_token():
    from p2mlib import leantext as L
    text = ('import Mathlib\n/- prelude in a comment -/\ndef prelude_size : Nat := 1\n'
            'def prelude (n : Nat) : Nat := n\n  local macro "x" : term => `(1)\n'
            'example : X.prelude 1 = 1 := rfl\ndef s : String := "prelude"\n')
    got = [(n, tok) for n, tok, _ in L.guard_problems(text)]
    assert got == [(4, 'prelude'), (5, 'macro'), (6, 'prelude')]


def test_guard_problems_find_metaprogramming_monads():
    # q151 (2026-11-02): a bundle kept the Gromov package's `partial def reifyPoly ... : TermElabM ...`
    # (the `poly_tendsto` elaborator's helpers, its `elab` already removed) and the platform refused it:
    # "`TermElabM` -- metaprogramming monad -- not supported in submissions"
    from p2mlib import leantext as L
    text = ('/- TermElabM in a comment -/\npartial def reifyPoly (e : Expr) : TermElabM Nat := pure 0\n'
            'def core : Lean.Elab.Tactic.TacticM Unit := pure ()\ndef m : MetaM Unit := pure ()\n'
            'def ok (n : Nat) : Nat := n\n')
    got = [(n, tok) for n, tok, _ in L.guard_problems(text)]
    assert got == [(2, 'TermElabM'), (3, 'TacticM'), (4, 'MetaM')]


def test_guard_problems_find_a_name_glued_to_a_string():
    # q888 (2026-12-24): OpenAI's `local notation:3 x" ⇶ "y => ...` was refused at publish as an "interpolated
    # string literal", though the local measure passed; a space before the quote is enough. `s!"…"` is refused too.
    from p2mlib import leantext as L
    text = ('/- x"a" in a comment -/\nlocal notation:3 x" ⇶ "y => f x y\nlocal notation:3 x " ⇶ " y => f x y\n'
            'def a := s!"n = {n}"\ndef b := ("x"++"y")\ndef c := r"raw"\ndef d := "s!\\"q\\""\n')
    assert [(n, tok) for n, tok, _ in L.guard_problems(text)] == [(2, 'x"'), (4, 's!"')]


def test_guard_problems_find_macro_as_a_name_component():
    # q904 (2026-12-29): the platform refused a bundle defining the ordinary function `Region.macro` ("`macro` --
    # custom syntax/elaborator registration"); 755 bundles imported it. `Region.macro_lo` passed.
    from p2mlib import leantext as L
    text = ('-- macro in a comment\ndef Region.macro (r : Nat) : Nat := r\ndef Region.macro_lo : Nat := 0\n'
            'theorem a : Region.macro 1 = 1 := rfl\ndef macroBox : Nat := 0\n')
    got = [(n, tok) for n, tok, _ in L.guard_problems(text)]
    assert got == [(2, 'macro'), (4, 'macro')]


def test_guard_problems_find_run_tac():
    # q227 (2026-11): OpenAI's BoundaryBridge proved four goals `by run_tac do ...`; the platform refused the bundle
    # at publish ("`run_tac` -- arbitrary elaboration-time code execution") after the local measure passed
    from p2mlib import leantext as L
    text = ('-- run_tac in a comment\ntheorem a : True := by\n  run_tac do\n    pure ()\n'
            'theorem b : True := by run_tac pure ()\ndef run_tac_count : Nat := 0\n')
    got = [(n, tok) for n, tok, _ in L.guard_problems(text)]
    assert got == [(3, 'run_tac'), (5, 'run_tac')]


def test_ports_rename_identifiers_the_soundness_guard_refuses():
    # WLTime (2026-10-23): OpenAI's TMConsumer.prelude passed every local check and the published
    # bundle failed on the guard; renamed by hand to preludeCode. Both port routes rename it.
    from p2mlib import leantext as L
    src = {'OAI.G.A': ('A', 'import Mathlib\nnamespace OAI.G\ndef prelude (n : Nat) : Nat := n\n'
                            'theorem prelude_size : prelude 1 = 1 := rfl\nend OAI.G\n'),
           'OAI.G.B': ('B', 'import OAI.G.A\nnamespace OAI.G\ntheorem b : G.prelude 2 = 2 := rfl\nend OAI.G\n')}
    files = O.module_files(src, 'Solutions.G', (), '')
    assert 'def prelude_ (n' in files['A.lean'] and 'prelude_size : prelude_ 1' in files['A.lean']
    assert 'G.prelude_ 2' in files['B.lean']
    assert not any(L.guard_problems(t) for t in files.values())
    assert O.guard_renames('x := prelude 1') == 'x := prelude_ 1'


# ---------------------------------------------------------------- the StdSimplex compatibility shim

# OpenAI's Mathlib (d13f23b) has API on the structure `Convexity.StdSimplex` that ours (0df444a)
# lacks, and takes SimplexCategory.toTop to the structure where ours takes the subtype `stdSimplex`.
# Problem340 (2026-10-24) needed a hand-written shim and 22 hand rewrites; WeakMTW, MatchingEntropy
# and SubpolynomialLp each patched the same two lemmas away by hand.

SIMPLEX_SRC = ('import Mathlib\nimport Mathlib.Geometry.Convex.ConvexSpace.Barycenter\n\n'
               'namespace OAI.S\nopen Convexity\n'
               'theorem r (n : ℕ) : Set.range (fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights) = '
               'Set.range (fun s : StdSimplex ℝ (Fin n) ↦ ⇑s.weights) := '
               'Convexity.StdSimplex.range_toFun_comp_weights.trans rfl\n'
               'def keep : Set (Fin 2 → ℝ) := stdSimplex ℝ (Fin 2)\n'
               'def MyStdSimplex := 1\ndef StdSimplexLike := MyStdSimplex\nend OAI.S\n')


def test_stdsimplex_detection_and_mode():
    assert O.mentions_stdsimplex(SIMPLEX_SRC)
    assert not O.mentions_stdsimplex('def keep : Set (Fin 2 → ℝ) := stdSimplex ℝ (Fin 2)\ndef MyStdSimplex := 1\n')
    # a missing ConvexSpace module alone also needs the shim (it is what the import provided)
    assert O.mentions_stdsimplex('import Mathlib.Geometry.Convex.ConvexSpace.Barycenter\n')
    assert O.stdsimplex_mode([SIMPLEX_SRC]) == 'structure'          # auto
    assert O.stdsimplex_mode([SIMPLEX_SRC], 'subtype') == 'subtype'
    assert O.stdsimplex_mode([SIMPLEX_SRC], 'off') == 'off'
    assert O.stdsimplex_mode(['def x := 1\n'], 'subtype') == 'off'  # nothing to do
    with pytest.raises(O.PortError, match='stdsimplex'):
        O.stdsimplex_mode([SIMPLEX_SRC], 'bogus')


def test_stdsimplex_rewrites_by_mode():
    # structure mode: the names stay (the shim declares them on Convexity.StdSimplex); the imports
    # of d13f23b-only Mathlib files go
    s = O.stdsimplex_rewrite(SIMPLEX_SRC, 'structure')
    assert 'ConvexSpace.Barycenter' not in s and 'import Mathlib\n' in s
    assert 'Convexity.StdSimplex.range_toFun_comp_weights' in s and 'StdSimplex ℝ (Fin n)' in s
    # subtype mode: every qualified or bare StdSimplex becomes OAI.SStd; nothing longer, nothing
    # lowercase
    t = O.stdsimplex_rewrite(SIMPLEX_SRC, 'subtype')
    assert 'Convexity.StdSimplex' not in t and 'ConvexSpace.Barycenter' not in t
    assert 'fun s : OAI.SStd ℝ (Fin n)' in t and 'OAI.SStd.range_toFun_comp_weights' in t
    assert t.count('OAI.SStd ℝ (Fin n)') == 2
    assert 'stdSimplex ℝ (Fin 2)' in t and 'MyStdSimplex' in t and 'def StdSimplexLike' in t
    assert O.stdsimplex_rewrite(SIMPLEX_SRC, 'off') == SIMPLEX_SRC


def test_stdsimplex_shim_text_is_a_closed_section():
    shim = O.stdsimplex_shim()
    assert shim.startswith('import Mathlib\n')
    body = O.stdsimplex_shim(body=True)
    assert not re.search(r'^import ', body, re.M)
    # merge.py declares `universe u v` at the top of a single file: the shim's own universes must
    # live inside its section, never at the top level
    lines = body.split('\n')
    k = next(i for i, l in enumerate(lines) if l.startswith('noncomputable section StdSimplexCompat'))
    assert all(not l.startswith('universe') for l in lines[:k])
    assert body.rstrip().endswith('end StdSimplexCompat')
    # and the names OpenAI's code uses are all declared (by our Mathlib or by the shim)
    for n in ('range_toFun_comp_weights', 'isEmbedding_toFun_comp_weights', 'homeomorphI',
              'subBarycenter', 'continuous_convexCombPair', 'compactSpace', 'total_of_fintype'):
        assert re.search(r'^\s*(?:noncomputable\s+)?(?:lemma|def|instance|abbrev)\s+%s\b' % n, body, re.M), n


def test_stdsimplex_single_file_inlines_or_imports_the_bundle():
    text = O.stdsimplex_rewrite(SIMPLEX_SRC, 'structure')
    t, imports, block = O.stdsimplex_single(SIMPLEX_SRC, 'auto')
    assert imports == [] and 'noncomputable section StdSimplexCompat' in block
    assert 'ConvexSpace.Barycenter' not in t
    t, imports, block = O.stdsimplex_single(SIMPLEX_SRC, 'auto', use_bundle=True)
    assert imports == ['import ' + O.STDSIMPLEX_BUNDLE] and block == ''
    # a declaration a statement bundle already provides is not declared twice
    t, imports, block = O.stdsimplex_single(SIMPLEX_SRC, 'subtype', drop=({'OAI.SStd.weights'}, set()))
    assert 'OAI.SStd ℝ' in t
    assert 'def weights (s : SStd R X)' not in block and 'def map (g : X → Y)' in block
    assert O.stdsimplex_single('def x := 1\n', 'auto') == ('def x := 1\n', [], '')


# ---------------------------------------------------------------- the uniform integrability shim

# OpenAI's Mathlib (d13f23b) redefined `UnifIntegrable` (a Tendsto of a supremum, extended-real ε),
# gave `UniformIntegrable` two components where ours has three (measurability first), and takes
# `UnifTight`'s ε in ℝ≥0∞. The Boltzmann port (oaiq-080, 80 modules, ~260 sites) used d13f23b's
# shapes throughout: `obtain ⟨hu, C, hC⟩ := hf`, `hu.ae_mono`, `hu.sub hv _`, `hf.spec … (ε : ℝ≥0∞)`.
# Opt-in mode `unifint='on'`: the module UnifIntegrableCompat declares OAI.UnifIntegrable,
# OAI.UniformIntegrable and OAI.UnifTight (shadowing Mathlib's inside `namespace OAI`).

UNIF_SRC = ('import Mathlib\n\nnamespace OAI.U\nopen MeasureTheory\n'
            'theorem a (hf : UniformIntegrable f 1 μ) : MeasureTheory.UnifIntegrable f 1 μ := by\n'
            '  obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.mp hf.1 ε hε\n'
            '  obtain ⟨δ, hδ, h⟩ := MeasureTheory.unifIntegrable_iff\'.1 hf.1 ε hε\n'
            '  apply unifIntegrable_iff\'.mpr\n'
            '  refine ⟨unifIntegrable_iff.mpr ?_, C, ?_⟩\n'
            '  exact MeasureTheory.uniformIntegrable_const hp hp\' hg\n'
            'theorem b : UnifTight f 1 μ := MeasureTheory.UnifTight.comp g h\n'
            'theorem uniformIntegrable_mine : True := trivial\nend OAI.U\n')


def test_unifint_detection_and_rewrites():
    assert O.mentions_unifint(UNIF_SRC)
    assert O.mentions_unifint('theorem x (h : UnifTight f 1 μ) : True := trivial\n')
    assert not O.mentions_unifint('def UnifIntegrableLike := 1\ndef myUniformIntegrable := 2\n')
    t = O.unifint_rewrite(UNIF_SRC)
    # the iff directions d13f23b states as one `Iff` become the shim's separate lemmas
    assert 'OAI.UnifIntegrable.enn_spec hf.1 ε hε' in t
    assert "OAI.UnifIntegrable.enn_spec' hf.1 ε hε" in t
    assert "apply OAI.UnifIntegrable.of_enn'\n" in t
    assert 'refine ⟨OAI.UnifIntegrable.of_enn ?_, C, ?_⟩' in t
    # Mathlib-qualified names the shim declares point at the shim; others and local names stay
    assert ': OAI.UnifIntegrable f 1 μ' in t and 'OAI.uniformIntegrable_const hp' in t
    assert 'OAI.UnifTight.comp g h' in t
    assert 'MeasureTheory.' not in t.split('open MeasureTheory\n', 1)[1]
    assert 'theorem uniformIntegrable_mine' in t
    # the WeakHessian core rule drops `apply unifIntegrable_iff'.mpr` (our definition is that
    # form); with the shim the line must survive as the shim's lemma
    assert "apply OAI.UnifIntegrable.of_enn'" in O.core_rewrites(t)


def test_shims_pass_the_soundness_guard():
    # a shim module is carved into a published bundle: no token the platform's guard refuses (q141)
    from p2mlib import leantext as L
    for text in (O.unifint_shim(), O.stdsimplex_shim(), O.stdsimplex_top_shim(),
                 open(O_COMPAT, encoding='utf-8').read()):
        assert L.guard_problems(text) == []


def test_unifint_shim_declares_what_the_rewrites_name():
    shim = O.unifint_shim()
    assert shim.startswith('import Mathlib\n')
    assert shim.rstrip().endswith('end UnifIntegrableCompat')
    names = O.unifint_shim_names()
    for n in ('UnifIntegrable', 'UniformIntegrable', 'UnifTight', 'UnifIntegrable.enn_spec',
              "UnifIntegrable.enn_spec'", 'UnifIntegrable.of_enn', "UnifIntegrable.of_enn'",
              'UnifIntegrable.ae_mono', 'UnifIntegrable.comp', 'UniformIntegrable.spec',
              'UniformIntegrable.memLp_of_tendstoInMeasure', 'uniformIntegrable_const',
              'UnifTight.exists_measurableSet_indicator', 'unifTight_const',
              'tendsto_Lp_finite_of_tendstoInMeasure', 'tendsto_Lp_of_tendsto_ae'):
        assert n in names, n


def test_unifint_members_are_measurability_rules():
    # the ports' inserted measurability tactic ends in `measurability`: with the shim's projections as aesop rules it
    # finds `f n` measurable from `hu : UnifIntegrable f p μ` in context (Boltzmann CollisionSources, q141). Spelled
    # `aesop 50% apply` (unsafe by default): the token `unsafe` is refused by prove2.me's soundness guard. And as a
    # declaration attribute, never a standalone `attribute [aesop …]` command: the carver kept that command in every
    # piece keeping a theorem of the shim, beside the bundle that had registered the rule ("already registered", q141)
    shim = O.unifint_shim()
    assert not re.search(r"^attribute \[aesop", shim, re.M)
    for ns in ('UnifIntegrable', 'UniformIntegrable'):
        assert re.search(r"^@\[aesop 50%% apply \(rule_sets := \[Measurable\]\)\]\nprotected theorem aestronglyMeasurable "
                         r"\(hf : %s f p μ\)" % ns, shim, re.M), ns


def test_unifint_mode_in_module_files():
    src = {'OAI.U.A': ('A', UNIF_SRC),
           'OAI.U.B': ('B', 'import OAI.U.A\nnamespace OAI.U\ntheorem c : True := trivial\nend OAI.U\n')}
    off = O.module_files(src, 'Solutions.G', (), '')
    assert 'UnifIntegrableCompat.lean' not in off and 'unifIntegrable_iff' in off['A.lean']
    on = O.module_files(src, 'Solutions.G', (), '', unifint='on')
    assert on['UnifIntegrableCompat.lean'] == O.unifint_shim()
    assert 'import Solutions.G.UnifIntegrableCompat\n' in on['A.lean']
    assert 'UnifIntegrableCompat' not in on['B.lean']
    assert 'OAI.UnifIntegrable.enn_spec hf.1' in on['A.lean']
    # patches are counted against module_texts, which must apply the same mode
    assert O.module_texts(src, 'Solutions.G', '', unifint='on')['A.lean'] == on['A.lean']
    with pytest.raises(O.PortError, match='unif'):
        O.module_files(src, 'Solutions.G', (), '', unifint='auto')


def test_every_shim_module_is_known_where_the_stdsimplex_one_is():
    # a shim module the port writes is not OpenAI's: mkpatches must not patch it, the prose templates must not link
    # it into openai/math, and a change to its file must make the port stale
    import importlib.util
    from p2mlib import carvepipeline as CP, prosetemplate as PT
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    spec = importlib.util.spec_from_file_location('mkpatches', os.path.join(here, 'scripts', 'mkpatches.py'))
    mk = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mk)
    for mod, path in ((O.STDSIMPLEX_MODULE, O.STDSIMPLEX_SHIM), (O.STDSIMPLEX_TOP_MODULE, O.STDSIMPLEX_TOP),
                      (O.UNIFINT_MODULE, O.UNIFINT_SHIM)):
        assert mod + '.lean' in mk.GENERATED
        assert mod in PT.SHIM_MODULES
        assert os.path.relpath(path, here) in CP._COMPAT


def test_core_rewrites_unsuffixed_prod_le_prod_is_primed():
    # d13f23b's one-hypothesis `Finset.prod_le_prod` is our `Finset.prod_le_prod'`; the `₀` form
    # is left for the compat alias rewrite, and primed or longer names are untouched
    src = ("exact Finset.prod_le_prod fun i _ => h i\nexact prod_le_prod fun e _ => h e\n"
           "exact Finset.prod_le_prod₀ h0 h1\nexact Finset.prod_le_prod' h\n"
           "exact Finset.prod_le_prod_of_subset h\nexact List.prod_le_prod h\n")
    out = O.core_rewrites(src)
    assert out == ("exact Finset.prod_le_prod' fun i _ => h i\nexact prod_le_prod' fun e _ => h e\n"
                   "exact Finset.prod_le_prod₀ h0 h1\nexact Finset.prod_le_prod' h\n"
                   "exact Finset.prod_le_prod_of_subset h\nexact List.prod_le_prod h\n")


def test_compat_dite_lemmas_are_rewritable():
    # `(if hp : p then a hp else b hp)` elaborates to eta-expanded lambdas, a higher-order pattern
    # `rw [dite_eq_left h]` cannot match (DepthThree 2026-10-25); state them on `dite p a b`
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'dite c a b = a h := dif_pos h' in src and 'dite c a b = b h := dif_neg h' in src
    assert 'then a hp else b hp' not in src


def test_mathlib_has_flags_only_missing_mathlib_modules(tmp_path):
    # d13f23b's `Mathlib.Basic.Real.Basic` does not exist here; the module route imports Mathlib
    (tmp_path / 'Mathlib' / 'Data' / 'Real').mkdir(parents=True)
    (tmp_path / 'Mathlib' / 'Data' / 'Real' / 'Basic.lean').write_text('')
    assert O.mathlib_has('Mathlib.Data.Real.Basic', root=str(tmp_path))
    assert not O.mathlib_has('Mathlib.Basic.Real.Basic', root=str(tmp_path))
    assert O.mathlib_has('OAI.Foo', root=str(tmp_path))
    assert O.mathlib_has(O.STDSIMPLEX_MISSING_IMPORTS[0], root=str(tmp_path))


def test_moved_mathlib_basic_module_maps_to_its_data_home(tmp_path):
    # q552 (sunflower): d13f23b's `Mathlib.Basic.Real.Basic` / `.Complex.Basic` are our
    # `Mathlib.Data.Real.Basic` / `.Complex.Basic`; mapping them to `import Mathlib` made four modules
    # and the carved bundle import all of Mathlib (6.6 GB of the verifier's 7150 MiB)
    (tmp_path / 'Mathlib' / 'Data' / 'Real').mkdir(parents=True)
    (tmp_path / 'Mathlib' / 'Data' / 'Real' / 'Basic.lean').write_text('')
    assert O.mathlib_moved('Mathlib.Basic.Real.Basic', root=str(tmp_path)) == 'Mathlib.Data.Real.Basic'
    assert O.mathlib_moved('Mathlib.Basic.Complex.Basic', root=str(tmp_path)) is None
    assert O.mathlib_moved('Mathlib.Data.Real.Basic', root=str(tmp_path)) is None
    # q844: `Mathlib.Basic.Denumerable` is our Mathlib.Logic.Denumerable; q852, q857: a file split into a directory
    for p in ('Logic/Denumerable', 'CategoryTheory/Sites/Sieves', 'Data/Real'):
        f = tmp_path / 'Mathlib' / (p + '.lean')
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text('')
    assert O.mathlib_moved('Mathlib.Basic.Denumerable', root=str(tmp_path)) == 'Mathlib.Logic.Denumerable'
    assert O.mathlib_moved('Mathlib.CategoryTheory.Sites.Sieves.Basic', root=str(tmp_path)) == \
        'Mathlib.CategoryTheory.Sites.Sieves'
    assert O.mathlib_moved('Mathlib.CategoryTheory.Gone.Basic', root=str(tmp_path)) is None
    # q895: the ordered-group limits were cut out of Group.Basic; one module importing them gave 265 generated
    # files all of Mathlib
    (tmp_path / 'Mathlib' / 'Topology' / 'Algebra' / 'Group').mkdir(parents=True)
    (tmp_path / 'Mathlib' / 'Topology' / 'Algebra' / 'Group' / 'Basic.lean').write_text('')
    for m in ('ContinuousDiv', 'Order'):
        assert O.mathlib_moved('Mathlib.Topology.Algebra.Group.' + m, root=str(tmp_path)) == \
            'Mathlib.Topology.Algebra.Group.Basic'


def test_bare_over_is_quoted():
    # seven carves (q841-q857): a merged bundle imports Mathlib.Tactic.Ring.NamePowerVars, whose `over` is a keyword
    src = ("/-- a curve over k -/\nstructure S where\n  over : Nat\n"
           "def f (s : S) : Nat := s.over  -- over\ndef g : S := { over := 1 }\nlemma over_x : True := trivial\n")
    out = O.mathlib_token_idents(src)
    assert out == src.replace('  over : Nat', '  «over» : Nat').replace('{ over :=', '{ «over» :=')
    keep = 'name_power_vars X, Y over R\n'
    assert O.mathlib_token_idents(keep) == keep


def test_demodule_import_all():
    assert O.demodule('module\nimport all Mathlib.X\npublic import all Mathlib.Y\n\ndef a := 1\n') == \
        'import Mathlib.X\nimport Mathlib.Y\n\ndef a := 1\n'


# OpenAI's Mathlib (d13f23b) has `Finsupp.mapDomain_apply_of_injective hf x a`; ours (0df444a) names
# the same statement `Finsupp.mapDomain_apply` (Markov superreflexivity, 2026-10-25).

def test_mapdomain_apply_of_injective_becomes_mapdomain_apply():
    src = 'exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => h) x i\nsimp [mapDomain_apply_of_injective hf]'
    out = O.core_rewrites(src)
    assert 'Finsupp.mapDomain_apply (fun _ _ h => h) x i' in out
    assert 'mapDomain_apply_of_injective' not in out
    assert O.core_rewrites('Finsupp.mapDomain_apply hf x a') == 'Finsupp.mapDomain_apply hf x a'


# d13f23b has `SimpleGraph.Walk.length_le_bypass_length_iff : p.length ≤ p.bypass.length ↔ p.bypass = p`;
# ours has only the one-way `bypass_eq_self_of_length_le_length_bypass` and `length_bypass_le_length`
# (PlanarFPP minimizing_walk_isPath, 2026-10-25). A `_root_` lemma in the compat block keeps `p.…` dot notation.

def test_compat_has_walk_length_le_bypass_length_iff():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.SimpleGraph.Walk.length_le_bypass_length_iff' in src



# d13f23b has `SimpleGraph.ncard_neighborSet G v : (G.neighborSet v).ncard = G.degree v`; ours has only
# `card_neighborSet_eq_degree` (Nat.card / Fintype.card forms). CycleClique (oaiq-107): ten modules use it.

def test_compat_has_simplegraph_ncard_neighborSet():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.SimpleGraph.ncard_neighborSet' in src


def test_compat_has_vecCons_tail_and_fin_mk_simp_lemmas():
    # after simp, `![a, b, c]` lookups are `vecCons a (fun i => ..) 2` and `fin_cases` leaves `⟨2, ⋯⟩`; norm_num
    # (no simprocs here) evaluates neither without these rfl lemmas (oaiq-091, WeylEstimates01: 10 sites)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for n in ('vecConsTail2_2', 'vecConsTail3_3', 'fin3_mk_2', 'fin5_mk_4'):
        assert '@[simp] theorem ' + n + ' ' in src, n


def test_compat_has_fin_literal_disequality_simp_lemmas():
    # `norm_num` (unlike `simp`) cannot decide `(0 : Fin 3) = 2` here (no Fin simprocs), which leaves `if 0 = 2 then ..`
    # in every `fin_cases … <;> norm_num` site; rfl-decided simp lemmas fix them all (oaiq-091, WeylEstimates01)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for n in ('fin3_lit_0_2', 'fin4_lit_3_2', 'fin5_lit_1_3'):
        assert '@[simp] theorem ' + n + ' :' in src, n


def test_compat_has_vector_literal_lookup_simp_lemmas():
    # `norm_num` (not `simp`) leaves `![a, b, c, d] 2` unevaluated here, which d13f23b evaluates; the compat
    # block's rfl simp lemmas fix every `fin_cases … <;> norm_num [tables]` site at once (oaiq-091:
    # ~10 EinsteinFour modules patched by hand before)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for n in ('vecCons3_two', 'vecCons4_one', 'vecCons4_two', 'vecCons4_three'):
        assert '@[simp] theorem ' + n in src, n


def test_compat_has_matrix_posSemidef_is_closed():
    # d13f23b's `Matrix.posSemidef_is_closed` (EinsteinFour JacobiCompressionLimit, Cavity ports; oaiq-091)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.Matrix.posSemidef_is_closed' in src
    # `open … in` must precede the docstring (a docstring before it is a parse error)
    assert 'open scoped Matrix in\n/-- Mathlib d13f23b\'s `Matrix.posSemidef_is_closed`' in src


# Our `Measure.map f μ` is 0 for a non-AEMeasurable `f` (d13f23b: a Dirac mass), so d13f23b's
# unconditional instance `IsProbabilityMeasure (μ.map f)` is false here and cannot be shimmed. For a
# measurable equivalence it holds, and the compat block has it (Problem336, 2026-10-25).

def test_compat_has_probability_measure_map_equiv_instance():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'instance isProbabilityMeasure_map_measurableEquiv' in src
    assert 'isProbabilityMeasure_map_any' not in src


# `import Mathlib` in Compat puts every Mathlib instance in scope of every ported module, which
# OpenAI's own narrow imports never saw. Problem336 IncidenceCirculation (2026-10-25): with
# Mathlib.Analysis.CStarAlgebra.CStarMatrix loaded (our `CStarMatrix` is still a type copy of
# `Matrix`), `ext v e; simp only [Matrix.mul_apply]` on a product of matrices fails. The module
# route can give Compat narrow imports instead (`--compat-imports narrow`).

def test_module_route_compat_can_import_narrowly():
    src = {'OAI.G.A': ('A', 'import Mathlib.Data.Finset.Basic\nnamespace OAI.G\ntheorem a : True := trivial\nend OAI.G\n')}
    wide = O.module_files(src, 'Solutions.G', (), '')
    assert wide['Compat.lean'].startswith('import Mathlib\n\n')
    narrow = O.module_files(src, 'Solutions.G', (), '', compat_imports=O.COMPAT_NARROW_IMPORTS)
    head = narrow['Compat.lean'].split('\n\n')[0]
    assert 'import Mathlib\n' not in narrow['Compat.lean'].split('namespace')[0] + '\n'
    assert all(('import %s' % m) in head for m in O.COMPAT_NARROW_IMPORTS)
    assert O.module_files(src, 'Solutions.G', (), '', compat_imports=['Mathlib.Logic.Basic'])['Compat.lean'].startswith(
        'import Mathlib.Logic.Basic\n\n')


# d13f23b names the nonnegative-factor lemmas `Finset.prod_le_prod_of_subset_of_le_one₀` / `…_of_one_le₀`;
# ours (0df444a) has the same statements without the `₀` (SquareDifference ReflectionLaw, 2026-10-25).

def test_prod_le_prod_of_subset_drops_zero_suffix():
    src = ('  prod_le_prod_of_subset_of_le_one₀ hE (fun _ _ => h)\n'
           'exact Finset.prod_le_prod_of_subset_of_one_le₀ h a b\n'
           'exact Finset.prod_le_prod_of_subset_of_le_one\' h\n')
    out = O.core_rewrites(src)
    assert 'prod_le_prod_of_subset_of_le_one hE' in out
    assert 'Finset.prod_le_prod_of_subset_of_one_le h a b' in out
    assert '₀' not in out
    assert "prod_le_prod_of_subset_of_le_one' h" in out


# d13f23b's `Finset.single_le_prod` (ordered monoid, hypothesis `1 ≤ f i`) is our `Finset.single_le_prod'`
# (SquareDifference PrimaryKernel, 2026-10-25), like prod_le_prod above.

def test_single_le_prod_gets_prime_but_qualified_others_do_not():
    src = ("exact_mod_cast single_le_prod (fun j hj => h j hj) hiT\n"
           "exact Finset.single_le_prod h i\nexact List.single_le_prod h\nexact Multiset.single_le_prod h x\n"
           "exact single_le_prod' h\n")
    out = O.core_rewrites(src)
    assert "cast single_le_prod' (fun" in out
    assert "exact Finset.single_le_prod' h i" in out
    assert "List.single_le_prod h" in out and "Multiset.single_le_prod h x" in out
    assert "single_le_prod'' " not in out and "single_le_prod' h\n" in out


# The unsuffixed `prod_le_prod_of_subset_of_one_le` / `_of_le_one` of d13f23b are the ordered-monoid lemmas
# (hypothesis `1 ≤ f i`), i.e. our primed ones; its `…₀` versions are our unsuffixed ones. The prime must be
# added before the `₀` is dropped (SquareDifference CircleDistance, 2026-10-25).

def test_subset_lemmas_prime_and_zero_suffix_do_not_cross():
    src = ("exact prod_le_prod_of_subset_of_one_le (subset_univ T) h\n"
           "exact Finset.prod_le_prod_of_subset_of_le_one h a b\n"
           "exact prod_le_prod_of_subset_of_le_one₀ hE h\n"
           "exact Finset.prod_le_prod_of_subset_of_one_le₀ hE h\n")
    out = O.core_rewrites(src).split('\n')
    assert out[0] == "exact prod_le_prod_of_subset_of_one_le' (subset_univ T) h"
    assert out[1] == "exact Finset.prod_le_prod_of_subset_of_le_one' h a b"
    assert out[2] == "exact prod_le_prod_of_subset_of_le_one hE h"
    assert out[3] == "exact Finset.prod_le_prod_of_subset_of_one_le hE h"


# d13f23b's `Measure.map_smul c (hf : AEMeasurable f μ)` takes a measurability proof; ours is `map_smul c μ f`
# with none. Dropping the proof argument leaves a bare `Measure.map_smul` for `rw`/`simp`
# (SingleLatticeCovering Isotropy/Desmoothing/GaussianSections, 2026-10-25).

def test_measure_map_smul_drops_measurability_argument():
    src = ("rw [Measure.map_smul _ (by fun_prop),map_add_right_eq_self]\n"
           "rw [Measure.map_smul _ em.measurable.aemeasurable,hrestr]\n"
           "rw [Measure.map_smul _ hf.aemeasurable]\n"
           "simp only [unitSphereLaw,Measure.map_smul _ (sphereIsometryMap_measurable e).aemeasurable]\n"
           "exact Measure.map_smul c μ f\n")
    out = O.core_rewrites(src)
    assert "rw [Measure.map_smul,map_add_right_eq_self]" in out
    assert "rw [Measure.map_smul,hrestr]" in out
    assert "rw [Measure.map_smul]\n" in out
    assert "simp only [unitSphereLaw,Measure.map_smul]" in out
    assert "exact Measure.map_smul c μ f" in out


# `exact Measure.map_smul _ (by fun_prop)` must keep its three explicit arguments (no bare name:
# "typeclass instance problem is stuck"; MemoryPrecision, 2026-10-25).

def test_measure_map_smul_exact_keeps_explicit_arguments():
    out = O.core_rewrites("    exact Measure.map_smul _ (by fun_prop)\n")
    assert "exact Measure.map_smul _ _ _\n" in out


# unifIntegrable_iff' is the definition here (WeakHessian, oaiq-052).

def test_unif_integrable_iff_prime_dropped():
    out = O.core_rewrites("  have hi : UnifIntegrable g 2 m := by\n    rw [unifIntegrable_iff']\n    intro e he\n"
                          "  have h2 : UnifIntegrable g 2 m := by\n    apply unifIntegrable_iff'.mpr\n    intro e he\n")
    assert "unifIntegrable_iff'" not in out and out.count("intro e he") == 2


# A term-mode use after `:=` (same line or next) takes the two other explicit arguments as `_ _` too
# (WeakHessian SpeedApprox/RnDerivSmul, oaiq-052).

def test_measure_map_smul_term_mode_after_assign():
    out = O.core_rewrites("  have he : a = b :=\n    Measure.map_smul _ (continuous_eval_const t).measurable.aemeasurable\n"
                          "  _ = c := Measure.map_smul C hf.aemeasurable\n")
    assert "Measure.map_smul _ _ _\n" in out
    assert "Measure.map_smul C _ _\n" in out


# d13f23b: `AddSubgroup.isClosed_of_discreteTopology (U := L)`; ours: `AddSubgroup.isClosed_of_discrete (H := L)`
# (SingleLatticeCovering GridCounts/CircuitErrors, 2026-10-25).

def test_isclosed_of_discretetopology_renamed():
    src = ("exact AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)\n"
           "    L.module.toAddSubgroup.isClosed_of_discreteTopology\n")
    out = O.core_rewrites(src)
    assert "AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)" in out
    assert "toAddSubgroup.isClosed_of_discrete\n" in out
    assert 'Topology' not in out


# `namespace A.B` closed by `end B` leaves `A` open. The carver's scope mirror counts a dotted namespace as
# one scope, so the declarations after the `end B` lost `A` (Zarankiewicz OrderedExteriorPaths,
# "Unknown identifier FiniteIntersectionDrawing" in a bundle, 2026-10-25). The port opens the components
# as separate namespaces when (and only when) a shorter `end` closes the dotted one.

def test_partially_closed_dotted_namespace_is_split():
    src = ("namespace OAI\nnamespace Zarankiewicz.DrawingPassages\nvariable (x : Nat)\nend DrawingPassages\n"
           "namespace PolygonalExterior\nend PolygonalExterior\nend Zarankiewicz\nend OAI\n")
    out = O.core_rewrites(src)
    assert "namespace Zarankiewicz\nnamespace DrawingPassages\n" in out
    assert "namespace Zarankiewicz.DrawingPassages" not in out
    whole = "namespace A.B\ndef x := 1\nend A.B\nnamespace C.D\nend D\nend C\n"
    out = O.core_rewrites(whole)
    assert out.startswith("namespace A.B\ndef x := 1\nend A.B\n")
    assert "namespace C\nnamespace D\nend D\nend C" in out


# d13f23b has `Set.equivOfEq h : s ≃ t`; ours calls it `Equiv.setCongr h` (QuarticPowerFree Jacobians, 2026-10-25).

def test_set_equiv_of_eq_becomes_setcongr():
    out = O.core_rewrites("(Equiv.ofInjective j hjj).trans (Set.equivOfEq hJr)\nexact Set.equivOfEq_foo\n")
    assert "(Equiv.setCongr hJr)" in out
    assert "Set.equivOfEq_foo" in out


# d13f23b's `ContinuousLinearMap.nonneg_iff_isPositive` has the operator implicit (`.mp hT` works); ours takes it
# explicitly (Kirchberg–Rørdam Representations, 2026-10-25).

def test_nonneg_iff_ispositive_gets_explicit_argument():
    src = ("have ht := ContinuousLinearMap.nonneg_iff_isPositive.mp hT\n"
           "exact LinearMap.nonneg_iff_isPositive.mpr h\n"
           "rw [ContinuousLinearMap.nonneg_iff_isPositive T]\n")
    out = O.core_rewrites(src)
    assert "(ContinuousLinearMap.nonneg_iff_isPositive _).mp hT" in out
    assert "(LinearMap.nonneg_iff_isPositive _).mpr h" in out
    assert "nonneg_iff_isPositive T]" in out


# d13f23b's `ContinuousLinearMap.le_def` / `LinearMap.le_def` have f g implicit (`.mp hgap` works); ours takes
# them explicitly (NuclearUltrapower SOSGap, 2026-10-26).

def test_le_def_gets_explicit_arguments():
    src = ("have hp := (ContinuousLinearMap.le_def.mp hgap).re_inner_nonneg_right y\n"
           "apply ContinuousLinearMap.le_def.mpr\n"
           "rw [LinearMap.le_def]\n"
           "exact ContinuousLinearMap.le_def_foo\n")
    out = O.core_rewrites(src)
    assert "(ContinuousLinearMap.le_def _ _).mp hgap" in out
    assert "apply (ContinuousLinearMap.le_def _ _).mpr" in out
    assert "rw [LinearMap.le_def]" in out
    assert "le_def_foo" in out and "le_def _ _)_foo" not in out


# d13f23b: `CStarAlgebra.norm_le_norm_of_le_of_nonneg (hab) (ha)`; ours: `norm_le_norm_of_nonneg_of_le (ha) (hab)`
# (Kirchberg–Rørdam, 2026-10-25). A compat lemma with d13f23b's argument order.

def test_compat_has_cstar_norm_le_norm_of_le_of_nonneg():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg' in src
    assert 'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order' in O.COMPAT_NARROW_IMPORTS


# d13f23b has `MvPolynomial.monomial_mul_monomial` (ours: `MvPolynomial.monomial_mul`); QuarticPowerFree
# uses it under `open MvPolynomial` (2026-10-25). A compat theorem with the new name.

# d13f23b has `Measure.withDensity_comp` (Probability/Kernel/Composition/WithDensity); ours lacks it (Boltzmann
# PositiveSourceFormula q141; 10 openai/math files use the name).

def test_compat_has_measure_withdensity_comp():
    src = open(O_COMPAT, encoding='utf-8').read()
    assert 'theorem _root_.MeasureTheory.Measure.withDensity_comp' in src
    assert {'Mathlib.Probability.Kernel.WithDensity',
            'Mathlib.Probability.Kernel.Composition.MeasureComp'} <= set(O.COMPAT_NARROW_IMPORTS)


# d13f23b's Mathlib.MeasureTheory.Group.Circle gives `Circle` its subtype MeasurableSpace and BorelSpace; ours has
# neither, so `Measurable fun p => 𝐞 …` has no instance (Boltzmann DampedCollisionHistories, VelocityWeight; q141).
# A data-carrying compat instance is a def turned on locally (oaiq-122), here in modules using the characters.

def test_circle_measurable_space_is_a_local_instance_where_characters_are_used():
    src = open(O_COMPAT, encoding='utf-8').read()
    assert '@[reducible] def circleMeasurableSpace : MeasurableSpace Circle' in src
    assert 'theorem circleBorelSpace : @BorelSpace Circle _ circleMeasurableSpace' in src
    assert {'Mathlib.Analysis.Complex.Circle',
            'Mathlib.MeasureTheory.Constructions.BorelSpace.Complex'} <= set(O.COMPAT_NARROW_IMPORTS)
    line = 'attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace\n'
    assert O.circle_line('theorem t : Measurable (fun x : ℝ => 𝐞 x) := by fun_prop\n') == line
    assert O.circle_line('theorem t : Measurable (fun x : ℝ => Real.fourierChar x) := by fun_prop\n') == line
    assert O.circle_line('def AddCircleish := 1\ntheorem t (x : Circle) : True := trivial\n') == ''
    # a module declaring its own instance keeps it (MultipleMixing Tensors)
    assert O.circle_line('local instance : MeasurableSpace Circle := borel Circle\nexample := 𝐞 0\n') == ''
    src2 = {'OAI.G.A': ('A', 'import Mathlib\nnamespace OAI.G\ntheorem a : Measurable (fun x : ℝ => 𝐞 x) := by fun_prop\nend OAI.G\n')}
    assert line in O.module_files(src2, 'Solutions.G', (), '')['A.lean']


def test_compat_renames_pi_tsum_apply():
    # d13f23b's `Pi.tsum_apply` / `Pi.tprod_apply` are our root `tsum_apply` / `tprod_apply` (Boltzmann
    # SelectedCoreSelection, q141)
    _, rw = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert O.apply_rewrites('  exact Pi.tsum_apply (Pi.summable.mpr h)\n', rw) == '  exact tsum_apply (Pi.summable.mpr h)\n'
    assert O.apply_rewrites('rw [Pi.tprod_apply hf]', rw) == 'rw [tprod_apply hf]'


def test_compat_has_mvpolynomial_monomial_mul_monomial():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.MvPolynomial.monomial_mul_monomial' in src
    assert 'Mathlib.Algebra.MvPolynomial.Basic' in O.COMPAT_NARROW_IMPORTS


# d13f23b: `CStarAlgebra.norm_mem_spectrum_of_nonneg a ha`; ours has `a` implicit (Kirchberg–Rørdam, 2026-10-25).

def test_norm_mem_spectrum_of_nonneg_drops_explicit_element():
    src = ("exact spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg b hb)\n"
           "exact CStarAlgebra.norm_mem_spectrum_of_nonneg hb\n")
    out = O.core_rewrites(src)
    assert "(CStarAlgebra.norm_mem_spectrum_of_nonneg hb)" in out
    assert out.count("norm_mem_spectrum_of_nonneg hb") == 2


# d13f23b: `CStarAlgebra.norm_or_neg_norm_mem_spectrum a ha`; ours has `a` implicit (FactorGeneration, 2026-10-26).

def test_norm_or_neg_norm_mem_spectrum_drops_explicit_element():
    src = ("rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum a ha with h | h\n"
           "exact CStarAlgebra.norm_or_neg_norm_mem_spectrum ha\n")
    out = O.core_rewrites(src)
    assert out.count("norm_or_neg_norm_mem_spectrum ha") == 2


# d13f23b: `CStarAlgebra.star_mul_le_algebraMap_norm_sq a`; ours has `a` implicit (FactorGeneration, 2026-10-26).

def test_star_mul_le_algebraMap_norm_sq_drops_explicit_element():
    src = ("sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq a)\n"
           "(CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := x))\n")
    out = O.core_rewrites(src)
    assert "(CStarAlgebra.star_mul_le_algebraMap_norm_sq)" in out
    assert "star_mul_le_algebraMap_norm_sq (a := x)" in out


# d13f23b has `YoungDiagram.card_transpose`; ours does not (BinarySweep DiagonalDimension, 2026-10-25).

def test_compat_has_youngdiagram_card_transpose():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.YoungDiagram.card_transpose' in src
    assert '@[simp]\ntheorem _root_.YoungDiagram.card_transpose' in src  # d13f23b's is a simp lemma
    assert 'Mathlib.Combinatorics.Young.YoungDiagram' in O.COMPAT_NARROW_IMPORTS


# d13f23b finds `IsProbabilityMeasure (μ.map f)` for every f (its Measure.map is total). The measurable projections
# and the subtype coercion are common enough to shim (SphericalPerceptron Entropy_Quantile, 2026-10-25).

def test_compat_has_probability_map_instances_for_projections():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for name in ('isProbabilityMeasure_map_fst', 'isProbabilityMeasure_map_snd', 'isProbabilityMeasure_map_subtype_val'):
        assert 'instance ' + name in src


# ---------------------------------------------------------------- the batch-3 rewrites, pinned (2026-10-25)
# The rewrites of Kirchberg–Rørdam, SingleLatticeCovering, SquareDifference, QuarticPowerFree and
# SphericalPerceptron went in one at a time; their tests were the one example each. These pin what a rewrite
# must not do: change a neighbour, be applied twice, or miss a spelling of the same call.

BATCH3_SOURCE = (
    "exact Finset.prod_le_prod_of_subset_of_one_le (subset_univ T) h\n"
    "exact Finset.single_le_prod h i\n"
    "exact Finset.prod_le_prod h1 h2\n"
    "rw [Measure.map_smul _ (sphereIsometryMap_measurable e).aemeasurable]\n"
    "rw [MeasureTheory.Measure.map_smul _ (h (f x)).aemeasurable]\n"
    "exact (AddSubgroup.isClosed_of_discreteTopology (U := L))\n"
    "exact (Equiv.ofInjective j hjj).trans (Set.equivOfEq hJr)\n"
    "have ht := ContinuousLinearMap.nonneg_iff_isPositive.mp hT\n"
    "exact CStarAlgebra.norm_mem_spectrum_of_nonneg b hb\n"
    "exact Finsupp.mapDomain_apply_of_injective hf x\n")


def test_core_rewrites_applied_twice_change_nothing_more():
    # (not `prod_le_prod_of_subset_of_le_one₀`: d13f23b's name for our unsuffixed lemma, which a second
    # pass would prime as it does d13f23b's unsuffixed one)
    once = O.core_rewrites(BATCH3_SOURCE)
    assert once != BATCH3_SOURCE
    assert O.core_rewrites(once) == once


def test_the_measurability_argument_may_be_a_parenthesised_application():
    # `(h (f x)).aemeasurable`: one level of nested parentheses (SphericalPerceptron, 2026-10-25)
    out = O.core_rewrites("rw [MeasureTheory.Measure.map_smul _ (h (f x)).aemeasurable]\n"
                          "rw [Measure.map_smul _ (g x).aemeasurable, a]\n")
    assert "rw [MeasureTheory.Measure.map_smul]\n" in out
    assert "rw [Measure.map_smul, a]\n" in out


def test_batch3_rewrites_leave_their_neighbours_alone():
    src = ("exact Measure.map_smul c μ f\n"
           "exact Measure.map_smul_apply c\n"
           "exact Subgroup.isClosed_of_discrete h\n"
           "exact Set.equivOfEq_foo\n"
           "exact Finset.single_le_prod' h i\n"
           "exact prod_le_prod_of_subset_of_le_one' h a b\n"
           "exact CStarAlgebra.norm_mem_spectrum_of_nonneg hb\n"
           "exact Finsupp.mapDomain_apply hf x\n")
    assert O.core_rewrites(src) == src


def test_the_element_argument_of_norm_mem_spectrum_ends_with_its_line():
    # a call with only the positivity proof, followed by the next line, took the proof for the element
    # and the next line's first word for the proof ("norm_mem_spectrum_of_nonneg exact Finsupp…")
    out = O.core_rewrites("exact CStarAlgebra.norm_mem_spectrum_of_nonneg hb\nexact foo x\n"
                          "exact CStarAlgebra.norm_mem_spectrum_of_nonneg b hb\n")
    assert out == "exact CStarAlgebra.norm_mem_spectrum_of_nonneg hb\nexact foo x\n" \
                  "exact CStarAlgebra.norm_mem_spectrum_of_nonneg hb\n"


@pytest.mark.lean
def test_the_batch3_rewrites_and_compat_lemmas_elaborate_against_the_workspace_mathlib(tmp_path):
    # the rewritten forms exist in our Mathlib with the shapes the rewrites assume, and each compat lemma
    # is usable as d13f23b's (simp lemma, instance found by search, argument order)
    from p2mlib import carve as C
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    f = tmp_path / 'Rewrites.lean'
    f.write_text('import Mathlib\n\n' + block + '\n' + O.core_rewrites(fix('rewrite_targets.lean')),
                 encoding='utf-8')
    C.compile_file(str(f), None, str(tmp_path / 'olean'))


# d13f23b's `eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf` takes an AEStronglyMeasurable proof; ours has
# only the two hypotheses (MemoryPrecision FiniteDensity/PointwiseMain/MeasurableTests, 2026-10-25).

def test_elpnorm_rpow_enorm_drops_measurability_argument():
    src = ("    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast (by omega : p \u2260 0))\n"
           "      (by finiteness) hG.ennreal_toReal.aestronglyMeasurable]\n"
           "  erw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp) (by finiteness)\n"
           "      hFc.aestronglyMeasurable,\n"
           "    eLpNorm_eq_lintegral_rpow_enorm_toReal hpE (by finiteness)]\n")
    out = O.core_rewrites(src)
    assert "p \u2260 0))\n      (by finiteness)]" in out
    assert "(by finiteness),\n" in out
    assert "aestronglyMeasurable" not in out
    assert "eLpNorm_eq_lintegral_rpow_enorm_toReal hpE (by finiteness)]" in out


# d13f23b has `spectralRadius_eq_of_unital` (the spectral radius as the supremum over the spectrum); ours has only
# the definition (BrownMeasure, StructuralCrouzeix, NumericalRange, 2026-10-25). A compat theorem with the new name.

def test_compat_has_spectral_radius_eq_of_unital():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem spectralRadius_eq_of_unital' in src


# d13f23b's `eLpNorm_one_eq_lintegral_enorm hf` takes an AEStronglyMeasurable proof; ours has none
# (MemoryPrecision JointL1/LabelTranslations, 2026-10-25). The argument may be a long parenthesised term and may
# follow named arguments such as `(f := ...)`.

def test_elpnorm_one_drops_measurability_argument():
    src = ("rw [memLp_iff, eLpNorm_one_eq_lintegral_enorm hFm.aestronglyMeasurable]\n"
           "rw [\u2190 eLpNorm_one_eq_lintegral_enorm\n"
           "  ((show Measurable (fun p : \u03a9 \u00d7 Y => F (p.1, p.2 + \u03b4 \u2022 u))\n"
           "    from by fun_prop).aestronglyMeasurable)]\n"
           "rw [eLpNorm_one_eq_lintegral_enorm\n"
           "  (f := fun point => a point - F point)\n"
           "  (haverage.aestronglyMeasurable.sub hF.aestronglyMeasurable)]\n"
           "exact (eLpNorm_one_eq_lintegral_enorm (by fun_prop)).symm\n"
           "simp [eLpNorm_one_eq_lintegral_enorm, foo]\n")
    out = O.core_rewrites(src)
    assert "rw [memLp_iff, eLpNorm_one_eq_lintegral_enorm]" in out
    assert "rw [\u2190 eLpNorm_one_eq_lintegral_enorm]" in out
    assert "rw [eLpNorm_one_eq_lintegral_enorm\n  (f := fun point => a point - F point)]" in out
    assert "exact (eLpNorm_one_eq_lintegral_enorm).symm" in out
    assert "simp [eLpNorm_one_eq_lintegral_enorm, foo]" in out


# d13f23b's `Filter.eventuallyEmptyOrUniv_iff'` is our `Filter.eventuallyConst_set'` (same statement,
# `s =ᶠ[l] ∅ ∨ s =ᶠ[l] univ`; FiniteFactor TorusErgodic, 2026-10-25).

def test_eventually_empty_or_univ_renamed():
    out = O.core_rewrites("  rw [Filter.eventuallyEmptyOrUniv_iff']\n  exact foo.eventuallyEmptyOrUniv_iff'.mp h\n")
    assert "rw [Filter.eventuallyConst_set']" in out
    assert "foo.eventuallyConst_set'.mp h" in out


# d13f23b renames (StandardMap, 2026-10-25): `StrictMono.range_inj_of_wellFoundedLT` is our `StrictMono.range_inj`;
# `TopologicalSpace.NonemptyCompacts.dist_eq` is `Metric.NonemptyCompacts.dist_eq`;
# `TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const x` is `Metric.lipschitz_infDist_set x`.

def test_range_inj_and_nonempty_compacts_renames():
    src = ("exact (f.strictMono.range_inj_of_wellFoundedLT g.strictMono).mp hh\n"
           "rw [← TopologicalSpace.NonemptyCompacts.dist_eq] at hh\n"
           "have := TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const x\n")
    out = O.core_rewrites(src)
    assert "f.strictMono.range_inj g.strictMono" in out
    assert "range_inj_of_wellFoundedLT" not in out
    assert "← Metric.NonemptyCompacts.dist_eq" in out
    assert "Metric.lipschitz_infDist_set x" in out


# `convert h using n; ring` (OpenAI) leaves, in ours, instance-diamond / lambda-form goals before the ring goal
# (UnitDistances, Mahler, 2026-10-25): close every goal with `rfl` or `ring`.

def test_convert_using_semicolon_ring_closes_all_goals():
    src = "    convert hBern using 1; ring\n  have x := 1\n    convert h using 2; ring_nf\n    convert h using 1; simp\n"
    out = O.core_rewrites(src)
    assert "convert hBern using 1 <;> first | rfl | ring\n" in out
    # other tactics are no longer left alone: they get the diamond-closing rfl first (oaiq-088)
    assert "convert h using 2 <;> first | (with_reducible_and_instances rfl) | (ring_nf)" in out
    assert "convert h using 1 <;> first | (with_reducible_and_instances rfl) | (simp)" in out


def test_convert_using_chain_continued_on_next_line_stays_one_tactic():
    # WellCapRegularity (oaiq-092): `convert … using 1 <;> (try funext y) <;>` with the last tactic on the
    # next line, and a convert whose term spans lines: wrap the whole chain after the diamond-closing rfl
    one = "  convert h using 1 <;> (try funext y) <;>\n    (dsimp [f]; all_goals ring)\n"
    out = O.core_rewrites(one)
    assert out == ("  convert h using 1 <;> first | (with_reducible_and_instances rfl) | "
                   "((try funext y) <;> (dsimp [f]; all_goals ring))\n")
    two = "  convert (a.add\n    b) using 1 <;> (try funext y) <;>\n    (dsimp; all_goals ring)\n"
    out = O.core_rewrites(two)
    assert out == ("  convert (a.add\n    b) using 1 <;> first | (with_reducible_and_instances rfl) | "
                   "((try funext y) <;> (dsimp; all_goals ring))\n")
    # the continuation joins the wrapped line: inside the parentheses a continuation line left of the
    # opening column ends a term application early (SKRatio SpectralLower, q130: `apply Finset.sum_congr rfl`
    # on the next line read `rfl` as "unexpected identifier; expected ')'")
    four = ("  convert he using 1 <;> simp only [a,b] <;>\n"
            "    apply Finset.sum_congr rfl <;> intro x _ <;> ring\n")
    assert O.core_rewrites(four) == ("  convert he using 1 <;> first | (with_reducible_and_instances rfl) | "
                                     "(simp only [a,b] <;> apply Finset.sum_congr rfl <;> intro x _ <;> ring)\n")
    # an earlier convert without `using` is not swallowed
    three = "  convert foo\n  convert bar using 1; simp\n"
    assert "convert foo\n  convert bar using 1 <;> first" in O.core_rewrites(three)


def test_convert_using_semicolon_parenthesised_first_closes_all_goals():
    # KServer (oaiq-017, 2026-10-26): `convert h using 1; (first | rfl | ring)` runs only on the first goal
    src = "    convert hm using 1; (first | rfl | ring)\n    convert h using 1; (first | rfl | simp)\n"
    out = O.core_rewrites(src)
    assert "convert hm using 1 <;> first | rfl | ring\n" in out
    assert "convert h using 1; (first | rfl | simp)" in out


def test_convert_using_semicolon_unspaced_first_closes_all_goals():
    # GeneralMahler (q133, 2026-10-30): `first|rfl|ring` written without spaces ran only on the first goal,
    # leaving `K = K * 1` and a `Module` instance goal (4 modules)
    src = ("    convert ((hasDerivAt_id' x).const_mul K) using 1; first|rfl|ring\n"
           "    convert (hd _).comp t (hc t) using 1; first|rfl|(unfold l;ring)\n")
    out = O.core_rewrites(src)
    assert "convert ((hasDerivAt_id' x).const_mul K) using 1 <;> first|rfl|ring\n" in out
    assert "convert (hd _).comp t (hc t) using 1 <;> first|rfl|(unfold l;ring)\n" in out


# oaiq-098 (BasisIntervals 1471/1473, NodeIntervals 29-46): our `simp`/`norm_num` closes the goal itself, so the
# `; ring` after it fails "No goals"; `<;> ring` is a no-op on no goals and the same on the one goal simp leaves
def test_simp_semicolon_ring_becomes_diamond():
    src = ("  · simp only [foo, bar] at h ⊢; ring\n"
           "  · norm_num [qBase];ring\n"
           "    field_simp\n"
           "  · have : a = b := by simp (config := {decide := true}) [h₁]; linarith [sq_nonneg a]\n"
           "  · rw [h]; push_cast; ring_nf\n"
           "  · simp_all ;  positivity\n"
           "  | inl h => simp [h]; ring\n"
           "  exact ⟨by norm_num at h; nlinarith, (by simp; ring)⟩\n")
    out = O._simp_semicolon_closer(src)
    assert "  · simp only [foo, bar] at h ⊢ <;> ring\n" in out
    assert "  · norm_num [qBase] <;> ring\n" in out
    assert "by simp (config := {decide := true}) [h₁] <;> linarith [sq_nonneg a]\n" in out
    assert "  · rw [h]; push_cast <;> ring_nf\n" in out
    assert "  · simp_all <;> positivity\n" in out
    assert "  | inl h => simp [h] <;> ring\n" in out
    assert "  exact ⟨by norm_num at h <;> nlinarith, (by simp <;> ring)⟩\n" in out
    assert O._simp_semicolon_closer(out) == out


def test_simp_semicolon_closer_tail_is_chained():
    # NodeIntervals qLarge_contains: `norm_num [..]; ring_nf; simp` was repaired as `<;> (ring_nf; simp)`; each
    # closer leaves at most one goal, so chaining them all also covers a ring_nf that closes the goal
    src = "  · norm_num [qSmall, b]; ring_nf; simp\n  · dsimp [r] at *; norm_num;linarith\n"
    assert O._simp_semicolon_closer(src) == ("  · norm_num [qSmall, b] <;> ring_nf <;> simp\n"
                                             "  · dsimp [r] at * <;> norm_num <;> linarith\n")


def test_simp_semicolon_ring_after_diamond_chain_only_when_terminal():
    # the BasisIntervals/NodeIntervals form: a terminal `convert … <;> norm_num [..]; ring`
    src = ("lemma a : P := by\n"
           "  convert RBox.contains_mul hp hb using 1 <;> norm_num [qSmall,qLarge,b]; ring\n"
           "lemma b : Q := by\n"
           "  constructor <;> simp [f]; ring\n"
           "  exact h\n")
    out = O._simp_semicolon_closer(src)
    assert "  convert RBox.contains_mul hp hb using 1 <;> norm_num [qSmall,qLarge,b] <;> ring\n" in out
    # not terminal: `; ring` ran on the first goal only, and the next line expects the rest
    assert "  constructor <;> simp [f]; ring\n" in out


def test_simp_semicolon_ring_then_convert_rule_matches_hand_repair():
    src = ("lemma a : P := by\n"
           "  convert hh using 1 <;> simp only [waveAmplitudeBox,ite_false]; ring\n")
    out = O.core_rewrites(src)
    assert ("  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | "
            "(simp only [waveAmplitudeBox,ite_false, if_false] <;> ring)\n") in out


def test_simp_semicolon_ring_left_alone():
    src = ("  · simp [h] <;> ring\n"                               # already <;>
           "  · first | simp; ring | linarith\n"                    # first alternatives: semantics would change
           "  · first | (norm_num; ring) | rfl\n"
           "  · (simp; ring) <|> linarith\n"
           "    first\n"
           "    | rw [h]; simp; ring\n"
           "  · simp [show a = b by simp; ring]\n"                  # inside a simp list
           "  · ring_nf; simp; ring_nf at h\n"                      # a closer with a location
           "  · simp; ring; exact h\n"                              # more follows
           "  · simp; ring <;> rfl\n"
           "  -- simp; ring\n"                                      # comments and strings
           "  /- norm_num; ring -/\n"
           "  · exact foo \"simp; ring\"\n"
           "  · all_goals simp; ring\n"                             # not a lead this rule takes
           "  · simpa using h; ring\n")
    assert O._simp_semicolon_closer(src) == src


# d13f23b renames/signatures (UnitDistances, StandardMap 2026-10-25): `finsum_le_finsum` (ordered monoid, finite
# supports) is our `finsum_le_finsum'`; `Filter.eventuallyEqSet_iff` is `Filter.eventuallyEq_set`;
# `posLog_le_posLog` asks `-1 ≤ x` there and `0 ≤ x` here.

def test_finsum_eventuallyeq_set_posLog_renames():
    src = ("apply finsum_le_finsum (hf) (hg)\nexact finsum_le_finsum' h\n"
           "rw [Filter.eventuallyEqSet_iff]\n"
           "have h' := (posLog_le_posLog (neg_one_lt_zero.le.trans (v.nonneg x)) hxy).trans h\n")
    out = O.core_rewrites(src)
    assert "apply finsum_le_finsum' (hf) (hg)" in out and "finsum_le_finsum'' " not in out
    assert "Filter.eventuallyEq_set" in out and "eventuallyEqSet_iff" not in out
    assert "posLog_le_posLog (id (v.nonneg x))" in out


def test_initialize_token_is_refused_and_renamed_even_as_a_field():
    # VariableWL (2026-10-26): OpenAI's `theorem Machine.initialize` and `M.initialize` were rejected by
    # the soundness guard ("`initialize` - arbitrary code execution at module initialization") in
    # every piece, after every local check had passed
    from p2mlib import leantext as L
    text = 'theorem Machine.initialize (M : Nat) : M = M := rfl\nexample := by rw [M.initialize, M.initial_x]\n'
    assert [(n, t) for n, t, _ in L.guard_problems(text)] == [(1, 'initialize'), (2, 'initialize')]
    out = O.guard_renames(text)
    assert 'Machine.initialize_ ' in out and 'M.initialize_,' in out and 'M.initial_x' in out
    assert not L.guard_problems(out)


# d13f23b's `RKHS.posSemidef_tfae` has four items (index 3 = Hermitian and nonneg on `X →₀ V`);
# ours has three, with that form at index 2 (HotSpots Reciprocal, 2026-10-26).

def test_rkhs_posSemidef_tfae_index():
    out = O.core_rewrites("apply (RKHS.posSemidef_tfae.out 1 3).mpr\nexact (RKHS.posSemidef_tfae.out 0 1).mp h\n")
    assert "apply (RKHS.posSemidef_tfae.out 2 0).mp" in out
    assert "RKHS.posSemidef_tfae.out 0 1" in out


# d13f23b's `eLpNorm_restrict_eq_of_support_subset` takes a measurability argument first and
# `eLpNorm_congr_norm_ae` two; ours take none (HotSpots Sobolev, 2026-10-26).

def test_elpnorm_measurability_args_dropped():
    src = ("rw [eLpNorm_restrict_eq_of_support_subset hf.continuous.aestronglyMeasurable hs']\n"
           "apply eLpNorm_congr_norm_ae\n  (hf.continuous_fderiv (by simp)).aestronglyMeasurable\n"
           "  (((a b).symm.continuous.comp\n    (hf.continuous_fderiv (by simp))).aestronglyMeasurable)\n  hh\n")
    out = O.core_rewrites(src)
    assert "eLpNorm_restrict_eq_of_support_subset hs'" in out
    assert "eLpNorm_congr_norm_ae\n  hh" in out.replace("  hh", "  hh") or "eLpNorm_congr_norm_ae hh" in out


def test_elpnorm_le_mul_measurability_arg_dropped():
    out = O.core_rewrites("apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul\n  (measurable_green_left x).aestronglyMeasurable\nfilter_upwards [h] with y hy\n")
    assert "eLpNorm_le_mul_eLpNorm_of_ae_le_mul\nfilter_upwards" in out or "eLpNorm_le_mul_eLpNorm_of_ae_le_mul\n  \nfilter" in out


# Mathlib's `Matroid` file declares the global token `<m` (strict minor). `1<m` (a variable named m)
# lexes as `1 <m` and fails; OpenAI's Mathlib has no such token (CompleteCrossing 2026-10-26).
def test_lt_m_token_is_spaced():
    assert O.core_rewrites('by_cases hm : 1<m\n') == 'by_cases hm : 1 < m\n'
    assert O.core_rewrites('(s w\').card<m := by') == "(s w').card < m := by"
    assert O.core_rewrites('i<m ∧ j≤m') == 'i < m ∧ j ≤ m'
    # the Matroid notation itself, written with spaces, stays
    assert O.core_rewrites('N <m M') == 'N <m M'
    assert O.core_rewrites('a <mem b') == 'a <mem b'


# d13f23b's `birkhoffSum_succ_apply'` / `birkhoffSum_add_right_apply` are our `birkhoffSum_succ'` / `birkhoffSum_add`
# (StandardMap Lyapunov, 2026-10-26).

def test_birkhoff_sum_renames():
    out = O.core_rewrites("rw [birkhoffSum_succ_apply', hb]\nsimpa using birkhoffSum_add_right_apply T g m n x\nrw [birkhoffSum_succ_apply]\n")
    assert "rw [birkhoffSum_succ', hb]" in out
    assert "birkhoffSum_add T g m n x" in out
    assert "rw [birkhoffSum_succ]" in out
    out = O.core_rewrites("simp only [birkhoffSum_zero_apply, x]\nrw [birkhoffSum_succ_apply, ih]\n")
    assert "simp only [birkhoffSum_zero, x]" in out
    assert "rw [birkhoffSum_succ, ih]" in out
    assert O.core_rewrites('(node i<minus i)') == '(node i < minus i)'


def test_measure_map_smul_drops_named_aemeasurable_lemma_application():
    out = O.core_rewrites("rw [potentialMeasure,Measure.map_smul _ (chart_aemeasurable e d),map_chartMeasure e d hd]\n")
    assert "rw [potentialMeasure,Measure.map_smul,map_chartMeasure e d hd]" in out
    assert O.core_rewrites('(hs : 2≤s) (p.val<s-1) a≤c') == '(hs : 2 ≤ s) (p.val < s-1) a ≤ c'


# unqualified `(nonneg_iff_isPositive).mpr` under `open ContinuousLinearMap` (MultipleMixing HilbertCodes, 2026-10-26)

def test_nonneg_iff_ispositive_unqualified_gets_explicit_argument():
    out = O.core_rewrites("exact foo ((nonneg_iff_isPositive).mpr h) (nonneg_iff_isPositive.mp k) (nonneg_iff_isPositive T)\n")
    assert "((nonneg_iff_isPositive _).mpr h)" in out
    assert "(nonneg_iff_isPositive _).mp k" in out
    assert "(nonneg_iff_isPositive T)" in out


# d13f23b's `compProd_map_condDistrib hX hY` has our `compProd_map_condDistrib hY`; and
# `condDistrib_ae_eq_of_measure_eq_compProd` (ae-measurable) is a compat lemma (MultipleMixing Arrays, 2026-10-26).

def test_comp_prod_map_cond_distrib_drops_first_arg_and_compat_lemma():
    out = O.core_rewrites("exact (compProd_map_condDistrib hE.aemeasurable hO.aemeasurable).symm\n"
                          "  (compProd_map_condDistrib (μ := μ i) (X := f i)\n    (Y := id) (hf i).aemeasurable measurable_id.aemeasurable).symm\n"
                          "(compProd_map_condDistrib (by fun_prop) measurable_id.aemeasurable).symm\n")
    assert "(compProd_map_condDistrib hO.aemeasurable).symm" in out
    assert "(Y := id) measurable_id.aemeasurable).symm" in out
    assert "(compProd_map_condDistrib measurable_id.aemeasurable).symm" in out
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean', 'compat_4_34.lean')).read()
    assert 'theorem condDistrib_ae_eq_of_measure_eq_compProd' in src


def test_isometry_lipschitzWith_and_aemeasurable_of_eval():
    import os
    out = O.core_rewrites("exact U.isometry.lipschitzWith\nexact AEMeasurable.of_eval fun n => h n\n")
    assert "U.isometry.lipschitz\n" in out
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean', 'compat_4_34.lean')).read()
    assert 'theorem _root_.AEMeasurable.of_eval' in src


def test_convert_closes_instance_diamond_first():
    src = ("  have h := 1\n  convert (foo x\n      (bar y)) using 1\n  rfl\n"
           "  · convert hh using 2\n    simp\n"
           "  convert h using 1\n  · simp\n  convert h using 1; first | rfl | field_simp\n")
    out = O.core_rewrites(src)
    assert "using 1\n  all_goals try with_reducible_and_instances rfl\n  rfl\n" in out
    assert "convert hh using 2\n    all_goals try with_reducible_and_instances rfl\n    simp" in out
    assert "convert h using 1\n  · simp" in out
    assert "convert h using 1 <;> first | rfl | field_simp" in out
    assert O.core_rewrites(out) == out


def test_logderiv_fun_forms_renamed():
    out = O.core_rewrites("rw [logDeriv_fun_mul (f:=a) z h, logDeriv_fun_prod h2 h3, logDeriv_fun_zpow]")
    assert out == "rw [logDeriv_mul (f:=a) z h, logDeriv_prod h2 h3, logDeriv_fun_zpow]"


# d13f23b's `IsChain.linearOrder` takes an `IsChain (· < ·)`; ours an `IsChain (· ≤ ·)` (Coboundary Windows, 2026-10-26).

def test_ischain_lt_of_le_linearOrder():
    out = O.core_rewrites("let : LinearOrder (s : Set P) := hchain.lt_of_le.linearOrder\n")
    assert "hchain.linearOrder\n" in out


def test_compat_has_finset_equivOfEq():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean', 'compat_4_34.lean')).read()
    assert 'def _root_.Finset.equivOfEq' in src


def test_eLpNorm_le_of_ae_bound_drops_measurability():
    src = "have hh := eLpNorm_le_of_ae_bound (μ := μ) (p := (1 : ℝ≥0∞))\n  (h.integrable x).aestronglyMeasurable\n  (Eventually.of_forall b)\n"
    out = O.core_rewrites(src)
    assert "aestronglyMeasurable" not in out and "(Eventually.of_forall b)" in out and "(μ := μ)" in out


def test_is_local_min_on_renamed_to_localize():
    assert O.core_rewrites("hm.isLocalMinOn.hasFDerivWithinAt_nonneg x; hM.isLocalMaxOn") == \
        "hm.localize.hasFDerivWithinAt_nonneg x; hM.localize"
    assert O.core_rewrites("IsLocalMinOn f s a") == "IsLocalMinOn f s a"


def test_unfold_infer_instance_falls_back_to_map_measurability():
    src = "open MeasureTheory\n  unfold gumbelLaw\n  infer_instance\n  unfold a\n  simp\n"
    out = O.core_rewrites(src)
    assert "  unfold gumbelLaw\n  %s\n" % O._PM_FALLBACK in out
    assert "unfold a\n  simp" in out
    assert O.core_rewrites(out) == out


def test_probability_measure_constructor_instance_falls_back():
    src = "open MeasureTheory\n  ⟨(μ.map f),\n    by infer_instance⟩\n  ⟨x.map g, inferInstance⟩\n"
    out = O.core_rewrites(src)
    assert out.count("(by %s)⟩" % O._PM_FALLBACK) == 2
    assert O.core_rewrites(out) == out


def test_sigma_iota_comp_desc_renamed():
    assert O.core_rewrites("exact Sigma.ι_comp_desc _ _; simp [Sigma.ι_comp_desc_assoc]") == \
        "exact Sigma.ι_desc _ _; simp [Sigma.ι_desc_assoc]"


def test_pi_lift_comp_pi_renamed():
    # q223 (Seshadri): d13f23b's `Pi.lift_comp_π` (with `_assoc`, `_apply`) is our `Pi.lift_π`; d13f23b's own
    # `Pi.lift_π` (`Pi.lift (Pi.π f) = 𝟙 _`) has no counterpart here and is left alone
    src = "rw [Pi.lift_comp_π]; simp [Pi.lift_comp_π_assoc, CategoryTheory.Limits.Pi.lift_comp_π_apply]\nexact Pi.lift_π\n"
    out = O.core_rewrites(src)
    assert out == "rw [Pi.lift_π]; simp [Pi.lift_π_assoc, CategoryTheory.Limits.Pi.lift_π_apply]\nexact Pi.lift_π\n"
    assert O.core_rewrites(out) == out


def test_list_prod_pow_length_lemmas_renamed():
    # q233 (totient): d13f23b's `List.prod_le_pow_length` / `List.pow_length_le_prod` (additive `length_nsmul_le_sum`)
    # are our `…_card` forms (d13f23b keeps `_card` as deprecated aliases), also in dot form on a list
    src = ("    _ ≤ _ := List.prod_le_pow_length _ _ (fun p hp => h hp)\n"
           "    exact (l.prod_le_pow_length _ hmem).trans h\n"
           "      _ ≤ n.primeFactorsList.prod := List.pow_length_le_prod _ 2\n"
           "  simpa using List.length_nsmul_le_sum l 1 h\n"
           "  exact my_prod_le_pow_length x\n")
    out = O.core_rewrites(src)
    assert out == ("    _ ≤ _ := List.prod_le_pow_card _ _ (fun p hp => h hp)\n"
                   "    exact (l.prod_le_pow_card _ hmem).trans h\n"
                   "      _ ≤ n.primeFactorsList.prod := List.pow_card_le_prod _ 2\n"
                   "  simpa using List.card_nsmul_le_sum l 1 h\n"
                   "  exact my_prod_le_pow_length x\n")
    assert O.core_rewrites(out) == out


def test_bare_not_imp_under_open_classical_becomes_classical_not_imp():
    # q233: our Mathlib still has the deprecated root alias `not_imp := Classical.not_imp`, d13f23b no longer does, so
    # under `open Classical` a bare `not_imp` is ambiguous here. `Classical.not_imp` is what d13f23b resolved it to.
    src = ("open Classical in\ntheorem t : True := by\n"
           "  simpa only [SquarefreeAbove,not_forall,not_imp,not_not,exists_prop] using hfail\n"
           "  rw [← not_imp, Decidable.not_imp_symm, not_imp_not]\n")
    out = O.core_rewrites(src)
    assert "simpa only [SquarefreeAbove,not_forall,Classical.not_imp,not_not,exists_prop] using hfail\n" in out
    assert "  rw [← Classical.not_imp, Decidable.not_imp_symm, not_imp_not]\n" in out
    assert O.core_rewrites(out) == out
    # no `open Classical` (only `open scoped`): no ambiguity, nothing to do
    plain = "open scoped Classical\ntheorem t : True := by\n  simp only [not_imp]\n"
    assert O.core_rewrites(plain) == plain
    # a port that declares its own `not_imp` keeps its meaning
    own = "open Classical\ntheorem Foo.not_imp : True := trivial\nexample := not_imp\n"
    assert O.core_rewrites(own, known={'Foo.not_imp'}) == own


def test_elpnorm_smul_measure_of_ne_zero_of_ne_top_becomes_the_public_lemma():
    # q231 (Riesz): d13f23b's `eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hptop c` (f implicit) is private here;
    # ours is `eLpNorm_smul_measure_of_ne_top hptop f c` (no `p ≠ 0`, f explicit)
    src = ("  rw [blowupMeasure, eLpNorm_smul_measure_of_ne_zero_of_ne_top\n"
           "      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),\n"
           "  exact MeasureTheory.eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hpt c\n"
           "  exact eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hpt (f := g) c\n")
    out = O.core_rewrites(src)
    assert out == ("  rw [blowupMeasure, eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),\n"
                   "  exact MeasureTheory.eLpNorm_smul_measure_of_ne_top (f := _) hpt c\n"
                   "  exact eLpNorm_smul_measure_of_ne_top hpt (f := g) c\n")
    assert O.core_rewrites(out) == out


# d13f23b's `eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop hf` has a third, measurability argument;
# ours has two (Elasticity Regularity, 2026-10-26)

def test_elpnorm_lt_top_iff_drops_measurability_argument():
    src = ("rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top\n"
           "    (by norm_num) (by norm_num) growth.1.continuous.aestronglyMeasurable]\n"
           "rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h0 h1 hf.aestronglyMeasurable, foo]\n"
           "rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h0 h1]\n")
    out = O.core_rewrites(src)
    assert "rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top\n    (by norm_num) (by norm_num)]" in out
    assert "rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h0 h1, foo]" in out
    assert "rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h0 h1]" in out


# d13f23b's `eLpNorm_exponent_top hf` takes a measurability argument; ours takes none (Elasticity Parameters, 2026-10-26)

def test_elpnorm_exponent_top_drops_measurability_argument():
    src = ("rw [one_mul, Lp.norm_toLp, eLpNorm_exponent_top g.memLp_top.aestronglyMeasurable]\n"
           "rw [eLpNorm_exponent_top (f := g) hg, eLpNorm_exponent_top]\n")
    out = O.core_rewrites(src)
    assert "rw [one_mul, Lp.norm_toLp, eLpNorm_exponent_top]" in out
    assert "rw [eLpNorm_exponent_top (f := g), eLpNorm_exponent_top]" in out


# d13f23b's `Subgroup.isMulCommutative_closure` wants `∀ x ∈ k, ∀ y ∈ k, x ≠ y → x * y = y * x`;
# ours has no `x ≠ y` binder, so the `rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _` after `apply` has one `_` too
# many ("introN failed"; Boone–Higman SteinbergPresentation, PeriodicGroups MonomialPresentation,
# FiniteType SteinbergWords).

def test_is_mul_commutative_closure_rintro_drops_the_ne_binder():
    src = ('  apply Subgroup.isMulCommutative_closure\n  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _\n  exact h u v\n')
    assert O.core_rewrites(src) == \
        '  apply Subgroup.isMulCommutative_closure\n  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩\n  exact h u v\n'
    src2 = '  apply Subgroup.isMulCommutative_closure\n  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _\n'
    assert O.core_rewrites(src2).splitlines()[1] == '  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩'
    # other rintro lines are untouched
    other = '  apply foo\n  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _\n'
    assert O.core_rewrites(other) == other



# ---------------------------------------------------------------- total Measure.map, the rest of the shapes
# d13f23b's `Measure.map` is total, so `IsProbabilityMeasure (μ.map f)` is an instance for every f; ours
# needs AEMeasurable. Synthetic snippets shaped like the sites oaiq-005 (Brenier, SmoothObstruction,
# CompactFactors) fixed by hand: 2026-10-26.

FALLBACK = ("first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | "
            "exact Measure.isProbabilityMeasure_map (by %s)" % O.AEM_TAC)


def test_aem_chain_tries_the_context_after_fun_prop():
    # the chain names, in order, what fun_prop cannot do: a hypothesis (also under a binder), a
    # Continuous / MeasurePreserving / QuasiMeasurePreserving hypothesis, measurability
    t = O.AEM_TAC
    assert t.startswith('first | fun_prop')
    for need in ('assumption', 'Measurable.aemeasurable', 'solve_by_elim', 'Continuous.aemeasurable',
                 'MeasurePreserving.aemeasurable', 'QuasiMeasurePreserving.aemeasurable', 'measurability',
                 'continuous_eval_const'):
        assert need in t, need
    assert t.index('fun_prop') < t.index('assumption') < t.index('measurability')


def test_have_let_haveI_of_isprobabilitymeasure_by_inferinstance_get_the_fallback():
    # Brenier AffineOptimality, ConditionalLimits, Functions, GridCells ...
    src = ("  let : IsProbabilityMeasure (Measure.map T ρ) := inferInstance\n"
           "  have : IsProbabilityMeasure (Measure.map T ρ) := inferInstance\n"
           "  haveI : IsProbabilityMeasure (μ.map p) := by infer_instance\n"
           "    have : IsProbabilityMeasure ν := inferInstance\n"
           "  letI hν : IsProbabilityMeasure ν := inferInstance\n")
    out = O.core_rewrites(src)
    assert "  let : IsProbabilityMeasure (Measure.map T ρ) := by %s\n" % FALLBACK in out
    assert "  have : IsProbabilityMeasure (Measure.map T ρ) := by %s\n" % FALLBACK in out
    assert "  haveI : IsProbabilityMeasure (μ.map p) := by %s\n" % FALLBACK in out
    assert "    have : IsProbabilityMeasure ν := by %s\n" % FALLBACK in out
    assert "  letI hν : IsProbabilityMeasure ν := by %s\n" % FALLBACK in out
    assert 'inferInstance' not in out.replace('infer_instance', '')
    assert O.core_rewrites(out) == out                                      # idempotent


def test_isprobabilitymeasure_instance_with_binders_gets_the_fallback():
    # q234 (irrational rotation): the binder form `let (i : ι) : IsProbabilityMeasure … := inferInstance` and a
    # `∀ i, IsProbabilityMeasure …` proved by `fun _ => inferInstance` (on the next line) escaped the rule
    src = ("  let (index : ι) : IsProbabilityMeasure ((μ index).map (obs index)) := inferInstance\n"
           "  haveI {j : ι} : IsProbabilityMeasure ((μ j).map g) := by infer_instance\n"
           "  have : ∀ i, IsProbabilityMeasure ((coordinateLaw P i).map (fun z => z.2.1)) :=\n"
           "    fun _ => inferInstance\n"
           "  letI : ∀ i, IsProbabilityMeasure ((ν i).map g) := fun i => inferInstance\n")
    out = O.core_rewrites(src)
    assert "  let (index : ι) : IsProbabilityMeasure ((μ index).map (obs index)) := by %s\n" % FALLBACK in out
    assert "  haveI {j : ι} : IsProbabilityMeasure ((μ j).map g) := by %s\n" % FALLBACK in out
    assert ("  have : ∀ i, IsProbabilityMeasure ((coordinateLaw P i).map (fun z => z.2.1)) :=\n"
            "    fun _ => by %s\n" % FALLBACK) in out
    assert "  letI : ∀ i, IsProbabilityMeasure ((ν i).map g) := fun i => by %s\n" % FALLBACK in out
    assert O.core_rewrites(out) == out


def test_other_instances_by_inferinstance_are_left_alone():
    src = "  have : Fintype X := inferInstance\n  let i : Nonempty X := by infer_instance\n"
    assert O.core_rewrites(src) == src


def test_lone_infer_instance_lines_and_anonymous_constructors_get_the_fallback():
    # Brenier MapDistance/Midpoint/Quantization, PlaneSpectrum SpectralMeasure; MapTransport/Coupling.
    # A constructor element fires where its context (the declaration's statement, the enclosing
    # `have … :` lines, the constructor's own line) mentions a probability measure or a map.
    src = ("open MeasureTheory\n"
           "    infer_instance\n"
           "theorem wasserstein2_map_le_mapL2Dist [IsProbabilityMeasure ρ]\n"
           "    (hT : Measurable T) (hS : Measurable S) :\n"
           "    wasserstein2 (Measure.map T ρ) (Measure.map S ρ) ≤ mapL2Dist ρ T S := by\n"
           "  have hπ : IsCoupling (Measure.map T ρ) (Measure.map S ρ)\n"
           "      (Measure.map (fun x => (T x, S x)) ρ) := by\n"
           "    refine ⟨inferInstance, ?_, ?_⟩\n"
           "theorem exists_finite_target_approximation {d : ℕ} {μ : Measure (E d)} :\n"
           "    ∃ q : SimpleFunc (E d) (E d),\n"
           "      IsProbabilityMeasure (Measure.map q μ) ∧ True := by\n"
           "  obtain ⟨q, hqY, hqerr⟩ := exists_compact_quantizer hY hne hε\n"
           "  refine ⟨q, hqY, inferInstance, ?_,\n"
           "    inferInstance,\n"
           "    inferInstance, ?_, ?_, ?_⟩\n")
    out = O.core_rewrites(src)
    assert "    %s\n" % FALLBACK in out
    assert out.count("(by %s)" % FALLBACK) == 3
    # the coupling's slot names the statement's measurability hypotheses first
    assert ("refine ⟨(by first | exact Measure.isProbabilityMeasure_map (by first | exact hT.aemeasurable | "
            "exact hS.aemeasurable) | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | ") in out
    assert "inferInstance" not in out
    assert O.core_rewrites(out) == out


def test_constructor_inferinstance_in_a_non_measure_statement_is_left_alone():
    # CoordinateSweeps (oaiq-056, SignedTensor Domination): the slots are `Fintype I` / `Nonempty I`; the
    # fallback chain timed out at whnf. The file is a measure-theory file, the statement is not.
    src = ("open MeasureTheory\n"
           "theorem finite_density_domination (s p l : ℕ) (hp : 0 < p) :\n"
           "    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → EvenDensity p),\n"
           "      (((Fintype.card I : ℂ)⁻¹ • ∑ i, densityPower l (r i).val)).PosSemidef := by\n"
           "  by_cases hl : (2*p)*(2*p)<l\n"
           "  · exact ⟨DensityProfile p l,inferInstance,densityProfile_nonempty hp,\n"
           "      profilePoint s p l hp hl,finite_profile_domination s p l hp hps hls hl ρ⟩\n"
           "  · refine ⟨PUnit,inferInstance,inferInstance,fun _ => uniformDensity p hp,?_⟩\n"
           "    simp\n"
           "theorem other : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ True := by\n"
           "  refine ⟨μ,inferInstance,?_⟩\n")
    out = O.core_rewrites(src)
    assert "⟨DensityProfile p l,inferInstance,densityProfile_nonempty hp," in out
    assert "refine ⟨PUnit,inferInstance,inferInstance,fun _" in out
    assert "refine ⟨μ,(by %s),?_⟩" % FALLBACK in out           # the next declaration's slot is a measure's


def test_inferinstance_in_a_file_without_measure_theory_is_left_alone():
    # NuclearUltrapower FullGroupAlgebra: `⟨x, ℂ, inferInstance, 1, rfl⟩` is a CStarAlgebra witness; the fallback
    # chain made its type a metavariable and timed out at whnf (2026-10-26)
    src = "  exact ⟨‖evaluate 1 x‖, ℂ, inferInstance, 1, rfl⟩\n    infer_instance\n"
    assert O.core_rewrites(src) == src


def test_map_smul_drops_a_proof_that_is_a_chain_and_keeps_the_first_argument():
    # Brenier Cube/Midpoint/PrefixSampling; DensityBounds/SymbolCores (`C hr.aemeasurable`, `a hS.measurable.aemeasurable`)
    src = ("    Measure.map_smul _ (PiLp.volume_preserving_ofLp (Fin d)).measurable.aemeasurable,\n"
           "  rw [Measure.map_smul _ (tripleSplit h).continuous.measurable.aemeasurable]\n"
           "    rw [←hcoords,Measure.map_smul C hr.aemeasurable,hrecover] at h\n"
           "  rwa [Measure.map_smul a hS.measurable.aemeasurable,hS.map_eq] at hh\n"
           "  rw [Measure.map_smul ((μ : Measure G) (e.coset z))⁻¹\n"
           "    (f := fun point : ℂ => point + -v) (continuous_id.add_const (-v)).aemeasurable,\n"
           "      foo]\n")
    out = O.core_rewrites(src)
    assert "    Measure.map_smul,\n" in out
    assert "  rw [Measure.map_smul]\n" in out
    assert "rw [←hcoords,Measure.map_smul C,hrecover] at h" in out
    assert "rwa [Measure.map_smul a,hS.map_eq] at hh" in out
    assert "rw [Measure.map_smul ((μ : Measure G) (e.coset z))⁻¹\n    (f := fun point : ℂ => point + -v),\n      foo]" in out
    assert 'aemeasurable' not in out


def test_map_smul_exact_with_a_chain_proof_keeps_three_explicit_arguments():
    out = O.core_rewrites("    exact Measure.map_smul ((μ : Measure G) (e.coset z))⁻¹\n"
                          "      (e.measurable_coordinate.comp (measurable_id.div_const z)).aemeasurable\n")
    assert "exact Measure.map_smul ((μ : Measure G) (e.coset z))⁻¹ _ _\n" in out


def test_map_smul_with_no_proof_argument_is_untouched():
    src = "  rw [Measure.map_smul c μ f, Measure.map_smul c]\n  simp [Measure.map_smul]\n"
    assert O.core_rewrites(src) == src


def test_probabilitymeasure_map_gets_its_measurability_proof():
    # Brenier/SmoothObstruction: `let v (n : ℕ) : ProbabilityMeasure X := μ.map (b n)`; explicit form
    src = ("  let v (n : ℕ) : ProbabilityMeasure X := μ.map (b n)\n"
           "  let w : ProbabilityMeasure Y := ProbabilityMeasure.map μ f\n")
    out = O.core_rewrites(src)
    assert "  let v (n : ℕ) : ProbabilityMeasure X := μ.map (f := (b n)) (by %s)\n" % O.AEM_TAC in out
    assert "  let w : ProbabilityMeasure Y := ProbabilityMeasure.map μ (f := f) (by %s)\n" % O.AEM_TAC in out
    assert O.core_rewrites(out) == out
    # with a proof already given, or a Measure (not ProbabilityMeasure) map, nothing changes
    same = ("  let a : ProbabilityMeasure Y := μ.map hf.aemeasurable\n  let b : Measure Y := μ.map f\n"
            "  let c : ProbabilityMeasure Y := ProbabilityMeasure.map μ hf.aemeasurable\n")
    assert O.core_rewrites(same) == same


def test_probabilitymeasure_map_with_applied_arguments_gets_its_proof():
    # PolycyclicRecognition (q145): `ProbabilityMeasure.map (samples r) (profile r)` inside a binder, a cast, and
    # split over two lines; the measurability fact is a `∀ r, Measurable (profile r)` hypothesis
    src = ("theorem foo (samples : ℝ → ProbabilityMeasure A) (profile : ℝ → A → X)\n"
           "    (hp : ∀ r, Measurable (profile r))\n"
           "    (hν : Tendsto (fun r => ProbabilityMeasure.map (samples r) (profile r)) atTop (𝓝 ν)) :\n"
           "    ((ProbabilityMeasure.map (samples s) (profile s) : Measure X) U) = 0 ∧\n"
           "      ProbabilityMeasure.map (samples t)\n"
           "        (profile t) = ν := by\n"
           "  sorry\n")
    out = O.core_rewrites(src)
    tac = "first | exact (hp r).aemeasurable | %s" % O.AEM_TAC[len('first | '):]
    assert "ProbabilityMeasure.map (samples r) (f := (profile r)) (by %s)) atTop" % tac in out
    assert "(ProbabilityMeasure.map (samples s) (f := (profile s)) (by first | exact (hp s).aemeasurable" in out
    assert "ProbabilityMeasure.map (samples t)\n        (f := (profile t)) (by first | exact (hp t).aemeasurable" in out
    assert O.core_rewrites(out) == out
    # both arguments on the continuation line (SequenceCellProfiles, q145)
    src3 = ("theorem baz (profile : ℕ → N → S) (hp : ∀ n, Measurable (profile n))\n"
            "    (hν : Tendsto (fun n => ProbabilityMeasure.map\n"
            "      (cell μ (Q n) (hQ0 n)) (profile n)) atTop (𝓝 ν)) : True := sorry\n")
    out3 = O.core_rewrites(src3)
    assert ("ProbabilityMeasure.map\n      (cell μ (Q n) (hQ0 n)) (f := (profile n)) (by first | exact (hp n).aemeasurable"
            in out3), out3
    # nested: the inner map is the outer one's first argument (ProfileChainConcentration, q145)
    src4 = ("theorem qux (hp : ∀ m, Measurable (profile m))\n"
            "    (h : Tendsto (fun m => ProbabilityMeasure.map\n"
            "        (ProbabilityMeasure.map (μ m) (fun a => profile m a))\n"
            "        (fun f => (f 0, f 1))) atTop (𝓝 ν)) : True := sorry\n")
    out4 = O.core_rewrites(src4)
    assert "(ProbabilityMeasure.map (μ m) (f := (fun a => profile m a)) (by " in out4, out4
    assert "\n        (f := (fun f => (f 0, f 1))) (by " in out4, out4
    assert O.core_rewrites(out4) == out4
    # a proof already given (positional or named) is left alone
    same = ("theorem bar : ProbabilityMeasure.map (samples r) (hp r).aemeasurable = ν ∧\n"
            "    ProbabilityMeasure.map (μ n) (f := g) (by fun_prop) = ν := sorry\n")
    assert O.core_rewrites(same) == same


def test_fst_map_prodmk_drops_its_first_measurability_argument():
    # CompactFactors AlgebraModels: d13f23b `Measure.fst_map_prodMk hq measurable_id`, ours takes only the second
    out = O.core_rewrites("  simpa only [Measure.fst_map_prodMk hq measurable_id, Measure.fst_compProd] using he\n")
    assert "Measure.fst_map_prodMk measurable_id," in out


# OpenAI's Mathlib (d13f23b) states `UnifIntegrable` with extended-real ε, δ and has
# `unifIntegrable_iff`; ours (0df444a) has the real-ε definition and no such iff (SLE IntegralLimits,
# ExponentialMartingales, oaiq-027). `unifIntegrable_iff.mpr ?_` becomes the compat block's
# `unifIntegrable_of_enn`, which takes the same extended-real hypothesis.

def test_unif_integrable_iff_mpr_uses_the_compat_lemma():
    src = '  refine ⟨unifIntegrable_iff.mpr ?_, C, ?_⟩\n  apply MeasureTheory.unifIntegrable_iff.mpr\n'
    out = O.core_rewrites(src)
    assert out == '  refine ⟨OAI.unifIntegrable_of_enn ?_, C, ?_⟩\n  apply OAI.unifIntegrable_of_enn\n'
    assert O.core_rewrites('unifIntegrable_iff.mpr', None) == 'unifIntegrable_of_enn'
    assert O.core_rewrites('unifIntegrable_iff\'.2') == 'unifIntegrable_iff\'.2'


def test_the_compat_block_declares_unif_integrable_of_enn():
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem unifIntegrable_of_enn\b', block, re.M)


def test_clm_lipschitzWith_field_becomes_lipschitz():
    # d13f23b's `ContinuousLinearMap.lipschitzWith` (GeneralMahler, 2026-10-26): ours is `.lipschitz`
    out = O.core_rewrites("exact (l.lipschitzWith.comp hK).add (q.root.toContinuousLinearMap.lipschitzWith)\n"
                          "apply lipschitzWith_of_nnnorm_deriv_le\nexact hf.lipschitzWith_foo\n")
    assert "l.lipschitz.comp hK" in out
    assert "toContinuousLinearMap.lipschitz)" in out
    assert "apply lipschitzWith_of_nnnorm_deriv_le" in out
    assert "hf.lipschitzWith_foo" in out


# d13f23b's Egorov `tendstoUniformlyOn_of_ae_tendsto'` takes an extended-real ε (`0 < ENNReal.ofReal e`);
# ours takes the real ε>0 (CAT0Fillings LargePieces, oaiq-029).

def test_egorov_real_epsilon():
    src = ("  obtain ⟨e,he,hμe,hue⟩ := tendstoUniformlyOn_of_ae_tendsto'\n"
           "    (fun n => (hu n).stronglyMeasurable) stronglyMeasurable_const hc\n"
           "      (ENNReal.ofReal_pos.mpr (half_pos hε))\n")
    out = O.core_rewrites(src)
    assert "hc\n      (half_pos hε)\n" in out
    assert "ofReal_pos" not in out


# d13f23b's `PosSemidef.dotProduct_mulVec_zero_iff` has `x` implicit; ours takes it explicitly
# (CAT0Fillings Determinant, oaiq-029).

def test_posSemidef_dotProduct_mulVec_zero_iff_explicit_x():
    out = O.core_rewrites("    have hz := hP.dotProduct_mulVec_zero_iff.1 heq.symm\n")
    assert "(hP.dotProduct_mulVec_zero_iff _).1 heq.symm" in out


def test_posSemidef_dotProduct_mulVec_zero_iff_parenthesised_receiver():
    # DimensionTen FamilyGeometry (oaiq-033): `(hA i).…` and `(hAB i).1.…`
    out = O.core_rewrites("exact (hA i).dotProduct_mulVec_zero_iff.mp hi\nhave hz := (hAB i).1.dotProduct_mulVec_zero_iff.mp h\n")
    assert "exact ((hA i).dotProduct_mulVec_zero_iff _).mp hi" in out
    assert "have hz := ((hAB i).1.dotProduct_mulVec_zero_iff _).mp h" in out
    assert O.core_rewrites(out) == out


def test_clm_isTopologicalAddGroup_becomes_inferInstance():
    # d13f23b's named instance `ContinuousLinearMap.isTopologicalAddGroup` (GeneralMahler, 2026-10-26)
    out = O.core_rewrites("    let : IsTopologicalAddGroup (E →L[ℝ] F) :=\n      ContinuousLinearMap.isTopologicalAddGroup\n")
    assert "      inferInstance\n" in out
    assert "isTopologicalAddGroup" not in out.replace("IsTopologicalAddGroup", "")


# d13f23b has `NonUnitalStarRingHom.ofClass f`; ours has no such name, and the coercion
# `(f : _ →⋆ₙ+* _)` needs its types written. The compat block's `nonUnitalStarRingHomOfClass`
# takes the class instance (Kadison commutator, FreeSymmetry10, oaiq-039; Kaplansky quotient, oaiq-015).

def test_nonunital_star_ring_hom_of_class_uses_the_compat_shim():
    import os
    out = O.core_rewrites("((NonUnitalStarRingHom.ofClass f).map_le_map_of_map_star hab)\n")
    assert "((OAI.nonUnitalStarRingHomOfClass f).map_le_map_of_map_star hab)" in out
    assert O.core_rewrites("NonUnitalStarRingHom.ofClass f", None) == "nonUnitalStarRingHomOfClass f"
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean', 'compat_4_34.lean')).read()
    assert 'def nonUnitalStarRingHomOfClass' in src


# d13f23b's `Isometry.antilipschitzWith` is `Isometry.antilipschitz` in our Mathlib
# (HyperbolicGroups GeometricSpaceTransport, oaiq-034).

def test_core_rewrites_isometry_antilipschitzWith_is_antilipschitz():
    src = "  (u X).symm.isometry.antilipschitzWith.properSpace h\n  hf.antilipschitzWith\n  Isometry.antilipschitzWith hf\n"
    out = O.core_rewrites(src)
    assert '.isometry.antilipschitz.properSpace' in out
    assert 'Isometry.antilipschitz hf' in out
    assert 'hf.antilipschitzWith' in out  # not an isometry: left alone
    assert O.core_rewrites(out) == out


# `SimplexCategory.toTopHomeo` takes the realization of Δ[n] to the subtype `stdSimplex` here and to
# the structure `Convexity.StdSimplex` in d13f23b (TripleGlobe/Thomason, oaiq-043, 2026-10-27: 22 uses
# in one module alone, each needing a hand bridge). Ports in structure mode call the shim's
# `toTopHomeoD` instead, declared in the module StdSimplexTopCompat.

TOPHOMEO_SRC = ('import Mathlib\nnamespace OAI.T\nopen Convexity\n'
                'def f (n : ℕ) (x : |Δ[n]|) : StdSimplex ℝ (Fin (n + 1)) := (SimplexCategory.mk n).toTopHomeo x\n'
                'example (j : SimplexCategory) := j.left.toTopHomeo.symm\n'
                'theorem t := SimplexCategory.toTopHomeo_naturality_apply\n'
                'def keep := myToTopHomeo\ndef keep2 := toTopHomeoD\nend OAI.T\n')


def test_tophomeo_is_renamed_in_structure_mode_only():
    s = O.stdsimplex_rewrite(TOPHOMEO_SRC, 'structure')
    assert '(SimplexCategory.mk n).toTopHomeoD x' in s and 'j.left.toTopHomeoD.symm' in s
    assert 'SimplexCategory.toTopHomeoD_naturality_apply' in s
    assert 'myToTopHomeo' in s and 'toTopHomeoD' in s and 'toTopHomeoDD' not in s
    assert 'toTopHomeo ' not in s.replace('toTopHomeoD', '')
    assert 'toTopHomeo' in O.stdsimplex_rewrite(TOPHOMEO_SRC, 'subtype')
    assert 'toTopHomeoD_naturality' not in O.stdsimplex_rewrite(TOPHOMEO_SRC, 'subtype')


def test_module_route_adds_the_tophomeo_module_where_used():
    src = {'OAI.G.A': ('A', TOPHOMEO_SRC),
           'OAI.G.B': ('B', 'import OAI.G.A\nnamespace OAI.G\ndef g (n : ℕ) : StdSimplex ℝ (Fin (n+1)) := default\nend OAI.G\n')}
    files = O.module_files(src, 'Solutions.G', (), '')
    assert 'import Solutions.G.StdSimplexTopCompat' in files['A.lean']
    assert 'StdSimplexTopCompat' not in files['B.lean']
    top = files['StdSimplexTopCompat.lean']
    assert 'import Solutions.G.StdSimplexCompat' in top and '@MOD@' not in top
    assert 'def SimplexCategory.toTopHomeoD' in top and 'theorem SimplexCategory.toTopHomeoD_naturality_apply' in top
    assert 'sorry' not in top
    files = O.module_files({'OAI.G.A': ('A', SIMPLEX_SRC)}, 'Solutions.G', (), '')
    assert 'StdSimplexTopCompat.lean' not in files


# `TopCat.toSSetObjEquiv` maps a singular simplex to a continuous map from the subtype `stdSimplex` here
# and from the structure `Convexity.StdSimplex` in d13f23b. Three ports hand-wrote the same bridge
# (oaiq-043 Thomason, oaiq-066 FiniteType, q225 ArtinGroups); structure mode now calls the shim's
# `toSSetObjEquivD` and its four lemmas. OpenAI's own `toSSetObjEquiv_…` lemmas keep their names.

TOSSET_SRC = ('import Mathlib\nnamespace OAI.T\nopen Convexity\n'
              'def s (X : TopCat) (f : C(StdSimplex ℝ (Fin 3), X)) := (TopCat.toSSetObjEquiv X _).symm f\n'
              'example := X.toSSetObjEquiv _ x\nexample := h.snd.toSSetObjEquiv\n'
              'example := TopCat.toSSetObjEquiv_δ_apply\nexample := TopCat.toSSetObjEquiv_σ_apply\n'
              'example := TopCat.toSSetObjEquiv_naturality_apply\nexample := TopCat.toSSetObjEquiv_symm_naturality\n'
              'theorem toSSetObjEquiv_map_apply : True := trivial\n'
              'theorem coverSmallFacet_toSSetObjEquiv_delta_vertex : True := toSSetObjEquiv_map_apply\n'
              'example := TopCat.toSSetObj₀Equiv\nend OAI.T\n')


def test_tossetobjequiv_is_renamed_in_structure_mode_only():
    s = O.stdsimplex_rewrite(TOSSET_SRC, 'structure')
    assert '(TopCat.toSSetObjEquivD X _).symm f' in s and 'X.toSSetObjEquivD _ x' in s
    assert 'h.snd.toSSetObjEquivD\n' in s
    for lem in ('_δ_apply', '_σ_apply', '_naturality_apply', '_symm_naturality'):
        assert 'TopCat.toSSetObjEquivD' + lem in s, lem
    # OpenAI's own lemmas, and the 0- and 1-simplex equivalences, are not d13f23b's API: left alone
    assert 'theorem toSSetObjEquiv_map_apply' in s and ':= toSSetObjEquiv_map_apply\n' in s
    assert 'coverSmallFacet_toSSetObjEquiv_delta_vertex' in s and 'TopCat.toSSetObj₀Equiv\n' in s
    assert 'toSSetObjEquivDD' not in s and O.stdsimplex_rewrite(s, 'structure') == s
    assert 'toSSetObjEquivD' not in O.stdsimplex_rewrite(TOSSET_SRC, 'subtype')


def test_top_shim_declares_every_name_the_rewrite_produces():
    top = O.stdsimplex_top_shim(body=True)
    s = O.stdsimplex_rewrite(TOSSET_SRC + TOPHOMEO_SRC, 'structure')
    for n in set(re.findall(r"(?:toTopHomeoD|toSSetObjEquivD)[\w'₀-₉δσ]*", s)):
        assert re.search(r'^(?:@\[simp\]\n)?(?:noncomputable )?(?:def|theorem) (?:SimplexCategory\.|TopCat\.)?%s ' % n,
                         top, re.M) or re.search(r'^(?:noncomputable )?(?:def|theorem) %s\b' % n, top, re.M), n
    # inlinable into a single file: no imports, one closed section, no top-level universe (merge.py
    # declares `universe u v` at the top of a single file)
    assert not re.search(r'^import |^universe ', top, re.M)
    assert top.lstrip().startswith('/-!') and 'noncomputable section OAIStdSimplexTopCompat' in top
    assert top.rstrip().endswith('end OAIStdSimplexTopCompat')
    assert 'sorry' not in top


def test_top_shim_module_and_bundle_texts():
    assert 'import Solutions.G.StdSimplexCompat\n' in O.stdsimplex_top_shim('Solutions.G')
    bundle = O.stdsimplex_top_shim()
    assert bundle.startswith('import Mathlib\nimport %s\n' % O.STDSIMPLEX_BUNDLE) and '@MOD@' not in bundle


# needs the workspace, which only the Lean run has
@pytest.mark.lean
def test_published_shim_bundles_match_the_shim_files():
    # a published bundle is frozen: the shim text the tools generate must stay byte-identical to it, or a
    # carve that makes the bundle's declarations external would refer to declarations it does not have
    from p2mlib.workspace import workspace
    try:
        ws = workspace()
    except SystemExit:
        pytest.skip('no prove2.me workspace')
    checked = 0
    for bundle, text in ((O.STDSIMPLEX_BUNDLE, O.stdsimplex_shim()), (O.STDSIMPLEX_TOP_BUNDLE, O.stdsimplex_top_shim())):
        path = os.path.join(ws, *bundle.split('.')) + '.lean'
        if os.path.exists(path):
            assert open(path, encoding='utf-8').read() == text, bundle
            checked += 1
    if not checked:
        pytest.skip('no shim bundle in the workspace')


def test_single_file_route_brings_the_top_shim_when_used():
    # no bundles: both shims inlined, the top one after the one it builds on
    t, imports, block = O.stdsimplex_single(TOSSET_SRC, 'auto')
    assert imports == [] and 'X.toSSetObjEquivD _ x' in t
    assert block.index('end StdSimplexCompat') < block.index('noncomputable section OAIStdSimplexTopCompat')
    # the StdSimplex bundle only: imported, the top shim inlined
    t, imports, block = O.stdsimplex_single(TOSSET_SRC, 'auto', use_bundle=True)
    assert imports == ['import ' + O.STDSIMPLEX_BUNDLE] and block.startswith('/-!')
    assert 'section StdSimplexCompat' not in block
    # both bundles: the top bundle (which imports the other) only
    t, imports, block = O.stdsimplex_single(TOSSET_SRC, 'auto', use_bundle=True, use_top_bundle=True)
    assert imports == ['import ' + O.STDSIMPLEX_TOP_BUNDLE] and block == ''
    # no D call, no top shim
    t, imports, block = O.stdsimplex_single(SIMPLEX_SRC, 'auto', use_bundle=True, use_top_bundle=True)
    assert imports == ['import ' + O.STDSIMPLEX_BUNDLE] and block == ''
    # a statement bundle that already declares one of its names keeps it
    t, imports, block = O.stdsimplex_single(TOSSET_SRC, 'auto', use_bundle=True,
                                            drop=({'TopCat.toSSetObjEquivD_apply'}, set()))
    assert 'theorem toSSetObjEquivD_apply' not in block and 'theorem toSSetObjEquivD_δ_apply' in block


def test_module_route_adds_the_top_module_for_tossetobjequiv():
    files = O.module_files({'OAI.G.A': ('A', TOSSET_SRC)}, 'Solutions.G', (), '')
    assert 'import Solutions.G.StdSimplexTopCompat' in files['A.lean']
    assert files['StdSimplexTopCompat.lean'] == O.stdsimplex_top_shim('Solutions.G')


# d13f23b's `MvPowerSeries.pderiv i` takes the index only; ours is `MvPowerSeries.pderiv R i` with the
# ring explicit (SharpRamsey RichLines, oaiq-045). Lemma names (`pderiv_X`, `pderiv_coe`) are untouched.
def test_mv_power_series_pderiv_gets_the_ring_argument():
    src = ('(MvPowerSeries.pderiv i (MvPowerSeries.pderiv j h)) simp [MvPowerSeries.pderiv_X] '
           'MvPowerSeries.pderiv a\n  (f)')
    out = O.core_rewrites(src)
    assert out.count('MvPowerSeries.pderiv _ ') == 3
    assert 'MvPowerSeries.pderiv_X' in out
    assert O.core_rewrites(out) == out


def test_compat_has_finsupp_mapdomain_fintype():
    # d13f23b's `Finsupp.mapDomain_fintype` (Thomason Polyhedra, oaiq-043): `mapDomain f v` as a sum
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert '_root_.Finsupp.mapDomain_fintype' in src and '∑ i, Finsupp.single (f i) (v i)' in src


# ---------------------------------------------------------------- eLpNorm-family argument drift
# Signatures checked against both Mathlibs (d13f23b via `git show` in the workspace's mathlib checkout; ours 0df444a):
# d13f23b's `eLpNorm_eq_eLpNorm' hp0 hptop hf`, `eLpNorm_nnreal_eq_eLpNorm' hp hf`, `eLpNorm_mono_real hf h` and
# `Lp.eLpNorm_le_of_ae_tendsto bound hf hg h_tendsto` take a measurability proof ours does not (oaiq-038, oaiq-048).

def test_elpnorm_eq_elpnorm_prime_drops_its_third_argument():
    src = ("  rw [eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) hmeas,\n"
           "    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num)\n"
           "      (hmeas ds), ENNReal.toReal_ofNat]\n"
           "  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmem.aestronglyMeasurable]\n"
           "  simpa only [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)\n"
           "    (by norm_num)] using h\n")
    out = O.core_rewrites(src)
    assert out == ("  rw [eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num),\n"
                   "    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num), ENNReal.toReal_ofNat]\n"
                   "  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]\n"
                   "  simpa only [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)\n"
                   "    (by norm_num)] using h\n")


def test_a_dropped_argument_never_comes_from_the_next_tactic():
    # a two-argument call at the end of its line: the next line is a new tactic, not a third argument
    src = ("  have h := eLpNorm_eq_eLpNorm' hp0 hptop\n"
           "  exact foo\n"
           "  have h2 := eLpNorm_mono_real\n"
           "  hb\n"
           "  exact eLpNorm_nnreal_eq_eLpNorm' hp\n"
           "  simp\n")
    assert O.core_rewrites(src) == src


def test_elpnorm_nnreal_and_mono_real_drop_their_measurability_argument():
    src = ("      (eLpNorm_nnreal_eq_eLpNorm' (p:=(n:NNReal)) (by exact_mod_cast hn.ne') hsm)\n"
           "    simpa using (eLpNorm_nnreal_eq_eLpNorm' (p := 2) (by norm_num) hf)\n"
           "    eLpNorm_mono_real (hm n).aestronglyMeasurable (hdom n)\n"
           "  apply (eLpNorm_mono_real\n"
           "    (continuous_matrix (fun _ _ => (hp _).smooth.continuous)).aestronglyMeasurable\n"
           "    (fun y => splitMatrix_norm_le _ e)).trans\n"
           "  have hb := eLpNorm_mono_real (μ:=law) (p:=p) hg hb\n")
    out = O.core_rewrites(src)
    assert out == ("      (eLpNorm_nnreal_eq_eLpNorm' (p:=(n:NNReal)) (by exact_mod_cast hn.ne'))\n"
                   "    simpa using (eLpNorm_nnreal_eq_eLpNorm' (p := 2) (by norm_num))\n"
                   "    eLpNorm_mono_real (hdom n)\n"
                   "  apply (eLpNorm_mono_real\n"
                   "    (fun y => splitMatrix_norm_le _ e)).trans\n"
                   "  have hb := eLpNorm_mono_real (μ:=law) (p:=p) hb\n")


def test_elpnorm_mono_enorm_and_nnnorm_ae_drop_their_measurability_argument():
    # d13f23b's `eLpNorm_mono_enorm_ae hf h` and `eLpNorm_mono_nnnorm_ae hf h` take the measurability first; ours
    # take the bound only (Boltzmann q141: 14 OpenAI sites, every first argument a measurability proof)
    src = ("  exact ⟨hu.ae_mono hm hb,C,fun n => (eLpNorm_mono_enorm_ae (hm n) (hb n)).trans (hC n)⟩\n"
           "  apply le_trans (eLpNorm_mono_enorm_ae ((hf n).indicator hs.compl) ?_) (hgs n)\n"
           "  exact MeasureTheory.eLpNorm_mono_nnnorm_ae hX h\n")
    assert O.core_rewrites(src) == (
        "  exact ⟨hu.ae_mono hm hb,C,fun n => (eLpNorm_mono_enorm_ae (hb n)).trans (hC n)⟩\n"
        "  apply le_trans (eLpNorm_mono_enorm_ae ?_) (hgs n)\n"
        "  exact MeasureTheory.eLpNorm_mono_nnnorm_ae h\n")


def test_elpnorm_add_and_sub_le_get_their_measurability_by_name():
    # ours: `eLpNorm_add_le hf hg hp`, `eLpNorm_sub_le hf hg hp`, `eLpNorm_add_le' hf hg p`; d13f23b drops hf, hg
    # (its eLpNorm is ∞ off measurable functions). Passed by name; a call already in our shape is left alone
    # (Boltzmann q141: 26 modules)
    src = ("  _ ≤ _ := eLpNorm_add_le (by norm_num)\n"
           "  exact (eLpNorm_sub_le (by norm_num : (1:ℝ≥0∞) ≤ 1)).trans h\n"
           "  exact (eLpNorm_add_le' p).trans h\n"
           "  exact eLpNorm_add_le (hf.sub hg) (hg.sub hh) (by norm_num)\n")
    out = O.core_rewrites(src)
    tac = 'by ' + O.AESM_TAC
    assert out == ("  _ ≤ _ := eLpNorm_add_le (hf := %s) (hg := %s) (by norm_num)\n"
                   "  exact (eLpNorm_sub_le (hf := %s) (hg := %s) (by norm_num : (1:ℝ≥0∞) ≤ 1)).trans h\n"
                   "  exact (eLpNorm_add_le' (hf := %s) (hg := %s) p).trans h\n"
                   "  exact eLpNorm_add_le (hf.sub hg) (hg.sub hh) (by norm_num)\n") % ((tac,) * 6)


def test_tendsto_in_measure_indicator_le_and_mono_ae_real_drift():
    # ours: `tendstoInMeasure_of_tendsto_eLpNorm hp hf hg hfg` (d13f23b: `hp hfg`), `eLpNorm_indicator_le f`
    # (d13f23b: `f hs`), `eLpNorm_mono_ae_real h` (d13f23b: `hf h`) (Boltzmann q141)
    tac = 'by ' + O.AESM_TAC
    src = ("  have := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ℝ≥0∞) ≠ 0) ha\n"
           "  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hfm ham hf\n"
           "  _ ≤ _ := add_le_add ((eLpNorm_indicator_le _ hs.compl).trans (hj n)) (hgs n)\n"
           "  exact eLpNorm_indicator_le _\n"
           "  exact (eLpNorm_mono_ae_real (Measurable.aestronglyMeasurable hFm) hb).trans h\n")
    assert O.core_rewrites(src) == (
        "  have := tendstoInMeasure_of_tendsto_eLpNorm (hf := fun _ => %s) (hg := %s) "
        "(by norm_num : (1:ℝ≥0∞) ≠ 0) ha\n" % (tac, tac) +
        "  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hfm ham hf\n"
        "  _ ≤ _ := add_le_add ((eLpNorm_indicator_le _).trans (hj n)) (hgs n)\n"
        "  exact eLpNorm_indicator_le _\n"
        "  exact (eLpNorm_mono_ae_real hb).trans h\n")


def test_map_smul_side_goal_after_rw_is_dropped():
    # d13f23b's `rw [Measure.map_smul]` leaves an AEMeasurable side goal, closed by the next `exact ….aemeasurable`;
    # ours has none, so that line hits "no goals" (Boltzmann oaiq-080 8 sites by hand, q141; 10 in openai/math)
    src = ("  rw [← he',← normalReflectionLaw_isometry,normalReflectionLaw_north,Measure.map_smul,\n"
           "    (sphereIsometry_measurePreserving R).map_eq]\n"
           "  exact (sphereIsometry R).measurable.aemeasurable\n"
           "\n"
           "  rw [h,measure_smul,Measure.map_smul]\n"
           "  exact (measurable_point v).aemeasurable\n"
           "  rw [Measure.map_map]\n"
           "  exact hf.aemeasurable\n"
           "  · rw [Measure.map_smul]\n"
           "    exact foo\n")
    assert O.core_rewrites(src) == (
        "  rw [← he',← normalReflectionLaw_isometry,normalReflectionLaw_north,Measure.map_smul,\n"
        "    (sphereIsometry_measurePreserving R).map_eq]\n"
        "\n"
        "  rw [h,measure_smul,Measure.map_smul]\n"
        "  rw [Measure.map_map]\n"
        "  exact hf.aemeasurable\n"
        "  · rw [Measure.map_smul]\n"
        "    exact foo\n")


def test_lp_elpnorm_le_of_ae_tendsto_drops_the_limit_measurability():
    src = ("  have he := Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hFm hmeas hlim\n"
           "  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hb)\n"
           "    (fun index => (hm index).aestronglyMeasurable)\n"
           "    (Measure.measurable_rnDeriv γ s).ennreal_toReal.aestronglyMeasurable\n"
           "  apply Eventually.of_forall\n"
           "  refine (Lp.eLpNorm_le_of_ae_tendsto (C := c) ?_ (fun j => Lp.aestronglyMeasurable (f j)) hg hl)\n"
           "  apply eLpNorm_le_of_ae_tendsto a b c d\n")
    out = O.core_rewrites(src)
    assert out == ("  have he := Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hFm hlim\n"
                   "  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hb)\n"
                   "    (fun index => (hm index).aestronglyMeasurable)\n"
                   "  apply Eventually.of_forall\n"
                   "  refine (Lp.eLpNorm_le_of_ae_tendsto (C := c) ?_ (fun j => Lp.aestronglyMeasurable (f j)) hl)\n"
                   "  apply eLpNorm_le_of_ae_tendsto a b c d\n")


# ours ADDS a measurability argument to `eLpNorm_sum_le` (hfs), `eLpNorm_le_eLpNorm_of_exponent_le` (hf) and the
# Bochner `tendsto_integral_of_L1'` (hfi). It goes in by name, so its place among the positional arguments does not
# matter, with a tactic that finds it (oaiq-038, oaiq-048).

def test_added_measurability_arguments_go_in_by_name():
    src = ("        exact eLpNorm_sum_le hp_enn\n"
           "    have h := eLpNorm_sum_le (f := f) (s := s) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)\n"
           "    _ ≤ eLpNorm v 2 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)\n"
           "  apply (eLpNorm_le_eLpNorm_of_exponent_le (μ:=μ) (f:=g) hp).trans\n"
           "  tendsto_integral_of_L1' f (Eventually.of_forall hu) (tendsto_eLpNorm_one hf hu hlim)\n"
           "    tendsto_integral_of_L1' Y\n")
    out = O.core_rewrites(src)
    sum_tac = "(hfs := fun _ _ => by %s)" % O.AESM_TAC
    one_tac = "(hf := by %s)" % O.AESM_TAC
    assert ("exact eLpNorm_sum_le %s hp_enn\n" % sum_tac) in out
    assert ("eLpNorm_sum_le %s (f := f)" % sum_tac) in out
    assert ("eLpNorm_le_eLpNorm_of_exponent_le %s (by norm_num)\n" % one_tac) in out
    assert ("(eLpNorm_le_eLpNorm_of_exponent_le %s (μ:=μ)" % one_tac) in out
    assert ("tendsto_integral_of_L1' (hfi := by %s) f (Eventually" % O.AESM_TAC) in out
    assert ("tendsto_integral_of_L1' (hfi := by %s) Y\n" % O.AESM_TAC) in out
    assert O.core_rewrites(out) == out


def test_added_measurability_tactic_uses_a_memlp_hypothesis():
    # q234: `hd : MemLp (fun x => f x - g x) 2 μ` is in context, and none of fun_prop / solve_by_elim finds
    # `AEStronglyMeasurable (fun x => f x - g x) μ` from it
    assert "exact MemLp.aestronglyMeasurable (by assumption)" in O.AESM_TAC


def test_added_measurability_argument_not_inserted_where_already_given():
    # the vector-measure `tendsto_integral_of_L1' f hfi …` already took `hfi` in d13f23b; a name inside a longer
    # name, `@`-explicit uses and an already named argument are left alone
    src = ("  exact tendsto_integral_of_L1' f hf.aestronglyMeasurable hFi hF\n"
           "  exact eLpNorm_sum_le_foo h\n"
           "  exact @eLpNorm_sum_le _ _ _ h\n"
           "  exact eLpNorm_le_eLpNorm_of_exponent_le (hf := hm) hpq\n")
    assert O.core_rewrites(src) == src


# renames: d13f23b's `Filter.eventuallyEqSet_univ` is our `Filter.eventuallyEq_univ`; its `eLpNorm_indicator_const`
# takes a NullMeasurableSet (every use), which is our `eLpNorm_indicator_const₀` (ours wants a MeasurableSet).

def test_eventually_eq_set_univ_and_indicator_const_renamed():
    src = ("    exact measure_congr (Filter.eventuallyEqSet_univ.mpr hη)\n"
           "    exact eventuallyEqSet_univ.mp (ae_eq_univ.mpr hc)\n"
           "    rw [eLpNorm_indicator_const hZ.nullMeasurableSet (by norm_num) (by norm_num)]\n"
           "  rw [he, eLpNorm_indicator_const (s := {x | N ≤ ρ x})\n")
    out = O.core_rewrites(src)
    assert out == ("    exact measure_congr (Filter.eventuallyEq_univ.mpr hη)\n"
                   "    exact eventuallyEq_univ.mp (ae_eq_univ.mpr hc)\n"
                   "    rw [eLpNorm_indicator_const₀ hZ.nullMeasurableSet (by norm_num) (by norm_num)]\n"
                   "  rw [he, eLpNorm_indicator_const₀ (s := {x | N ≤ ρ x})\n")
    keep = ("rw [eLpNorm_indicator_const₀ hs hp hp', eLpNorm_indicator_const' hs h hp, eLpNorm_indicator_const_le]\n"
            "exact Filter.eventuallyEqSet_univ_foo\n")
    assert O.core_rewrites(keep) == keep


# d13f23b's `mgf_gaussianReal` takes `HasLaw X (gaussianReal μ v) p`; ours takes its `map_eq` field,
# `p.map X = gaussianReal μ v` (oaiq-004, oaiq-036). An anonymous constructor keeps its second component; a named
# HasLaw proof gets `.map_eq`; `(by simp)` proves either and is kept.

def test_mgf_gaussian_real_takes_the_map_equation():
    src = ("  rw [mgf_gaussianReal ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩,\n"
           "  have H := mgf_gaussianReal\n"
           "    ⟨(innerSL ℝ v).continuous.measurable.aemeasurable,\n"
           "      IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)⟩ a\n"
           "  rw [mgf_gaussianReal (hB.hasLaw_eval t)]\n"
           "    rw [← mgf_pos_iff, mgf_gaussianReal hX]\n"
           "  have he := mgf_gaussianReal hl 1\n"
           "    have hh := mgf_gaussianReal (X := id) (p := gaussianReal 0 1) (by simp) (a i)\n"
           "  rw [mgf_gaussianReal (μ := 0) (v := v) (by simp)]\n"
           "  simp [mgf_gaussianReal]\n")
    out = O.core_rewrites(src)
    assert out == ("  rw [mgf_gaussianReal hX.map_eq_gaussianReal,\n"
                   "  have H := mgf_gaussianReal\n"
                   "    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)) a\n"
                   "  rw [mgf_gaussianReal (hB.hasLaw_eval t).map_eq]\n"
                   "    rw [← mgf_pos_iff, mgf_gaussianReal hX.map_eq]\n"
                   "  have he := mgf_gaussianReal hl.map_eq 1\n"
                   "    have hh := mgf_gaussianReal (X := id) (p := gaussianReal 0 1) (by simp) (a i)\n"
                   "  rw [mgf_gaussianReal (μ := 0) (v := v) (by simp)]\n"
                   "  simp [mgf_gaussianReal]\n")


# ---------------------------------------------------------------- inlined macros keep their definition-site names
# MatchingCount (oaiq-051, 2026-10-27): `macro "tree_cost"` is defined in `namespace OAI` under
# `open MatchingFPRAS.TreeTyped`, so its `apply polynomial_map` meant `TreeTyped.polynomial_map`. Inlined
# in `namespace MatchingFPRAS.ExecutableOptions` (which declares its own `polynomial_map`), the short name
# was captured, and `with_reducible repeat' (first | …)` silently left goals. The worker qualified 260
# sites by patch.

MC = 'OAI.Combinatorics.MatchingCount.'
MC_SOURCES = {
    MC + 'Complexity.TreePolynomialCollections': ('Complexity_TreePolynomialCollections', (
        'import Mathlib\n\nnamespace OAI\n\nnamespace MatchingFPRAS.TreeTyped\nopen Polynomial\n\n'
        'lemma polynomial_map {f : A → B} {F : Realizer f} (hF : PolynomialTime F) :\n'
        '    PolynomialTime (map F) := by\n  sorry\n\n'
        'lemma polynomial_add : PolynomialTime add := by\n  sorry\n\n'
        'end MatchingFPRAS.TreeTyped\n\nend OAI\n')),
    MC + 'Complexity.TreeCostTactic': ('Complexity_TreeCostTactic', (
        'import Mathlib\nimport OAI.Combinatorics.MatchingCount.Complexity.TreePolynomialCollections\n\n'
        'namespace OAI\n\nopen MatchingFPRAS.TreeTyped\n\n'
        'macro "tree_cost" : tactic => `(tactic|\n'
        '  (with_reducible repeat\' (first\n    | assumption\n    | exact polynomial_add\n'
        '    | apply polynomial_map\n    | apply Nat.le_refl)))\n\nend OAI\n')),
    MC + 'Sampling.TreeOptions': ('Sampling_TreeOptions', (
        'import Mathlib\nimport OAI.Combinatorics.MatchingCount.Complexity.TreeCostTactic\n\n'
        'namespace OAI\n\nnamespace MatchingFPRAS.ExecutableOptions\nopen TreeTyped TreeFraction\n\n'
        'lemma polynomial_map {f : C×A→B} {F : Realizer f} (hF : PolynomialTime F) :\n'
        '    PolynomialTime (mapRealizer F) := by\n  tree_cost\n\n'
        'lemma polynomial_listSingleton : PolynomialTime listSingleton := by\n  tree_cost\n\n'
        'end MatchingFPRAS.ExecutableOptions\n\n'
        'lemma polynomial_other : PolynomialTime other := by\n  tree_cost\n\nend OAI\n')),
}


def test_inlined_macro_names_are_qualified_where_a_use_site_captures_them():
    out = O.inline_module_macros(MC_SOURCES)
    opts = out[MC + 'Sampling.TreeOptions'][1]
    assert 'tree_cost' not in opts
    q = 'apply OAI.MatchingFPRAS.TreeTyped.polynomial_map'
    assert opts.count(q) == 3                                     # every inlined copy, one text per port
    assert 'apply polynomial_map' not in opts
    # outside ExecutableOptions (and its `open TreeTyped`) the short `polynomial_add` names nothing: qualified too
    assert opts.count('exact OAI.MatchingFPRAS.TreeTyped.polynomial_add') == 3
    assert opts.count('apply Nat.le_refl') == 3                    # a Mathlib name is left alone
    assert 'assumption' in opts and 'with_reducible' in opts and 'OAI.first' not in opts
    # a name every use site resolves as the definition did keeps its short form (no churn for patches)
    src = dict(MC_SOURCES)
    k2 = MC + 'Sampling.TreeOptions'
    src[k2] = (src[k2][0], src[k2][1].split('lemma polynomial_other')[0] + 'end OAI\n')
    opts = O.inline_module_macros(src)[k2][1]
    assert opts.count('exact polynomial_add') == 2 and opts.count('TreeTyped.polynomial_map') == 2


def test_inlined_macro_name_without_a_definition_site_resolution_warns_on_capture():
    # `polynomial_listCons` is not declared where the macro is defined (a Mathlib or hypothesis name, as far
    # as the port can tell), but the use site's namespace declares one: no guess, a warning
    src = dict(MC_SOURCES)
    k = MC + 'Complexity.TreeCostTactic'
    src[k] = (src[k][0], src[k][1].replace('| apply Nat.le_refl', '| apply polynomial_listCons'))
    k2 = MC + 'Sampling.TreeOptions'
    src[k2] = (src[k2][0], src[k2][1].replace(
        'end MatchingFPRAS.ExecutableOptions', 'lemma polynomial_listCons : True := trivial\n\n'
        'end MatchingFPRAS.ExecutableOptions'))
    with pytest.warns(UserWarning, match=r'tree_cost.*polynomial_listCons.*ExecutableOptions'):
        out = O.inline_module_macros(src)
    assert 'apply polynomial_listCons' in out[k2][1]


def test_inlined_macro_names_qualify_with_root_when_the_full_name_is_shadowed():
    src = dict(MC_SOURCES)
    k2 = MC + 'Sampling.TreeOptions'
    src[k2] = (src[k2][0], src[k2][1].replace(
        'end MatchingFPRAS.ExecutableOptions', 'end MatchingFPRAS.ExecutableOptions\n\n'
        'namespace OAI.MatchingFPRAS.TreeTyped\nlemma polynomial_map : True := trivial\n'
        'end OAI.MatchingFPRAS.TreeTyped\n'))
    opts = O.inline_module_macros(src)[k2][1]
    assert opts.count('apply _root_.OAI.MatchingFPRAS.TreeTyped.polynomial_map') == 3


def test_macro_identifiers_skip_tactic_names_and_binders():
    # WLIdentification `word_poly`: `repeat' first | rfl | simp` — `first` is a tactic, though
    # `SchemaRealizer.first` is a ported declaration at a use site
    body = "repeat' first | rfl | simp [foo, Bar.baz] | (intro h; exact h.trans qux) | try apply quux 3"
    got = [x for _, _, x in O._macro_idents(body)]
    assert got == ['foo', 'Bar.baz', 'qux', 'quux']


# ---------------------------------------------------------------- recursive `syntax` + `macro_rules` tactics
# q222 (QuantumFactoring: 8 tactics, ~130 use sites) and q241 (thin trees: `bit_linear`, 11 sites): a `syntax "x" :
# tactic` with a `macro_rules` arm that calls `x` again survived the module port, and `carve.py gen` refused the
# `syntax` command after the whole build. Lean tactics cannot recurse without a macro, so the port writes each use
# as `repeat' (WRAP first | …)`: a recursive alternative `(apply A <;> x)` / `(apply A; x)` / `apply A <;> x`
# becomes `apply A`, and the alternatives of a macro it tail-calls are appended. Backtracking is lost: q222 needed
# `apply PolyBound.mul` before `apply PolyBound.add` (a goal `Nat.mul a (b+35)` unified with `x + y`); the port keeps
# the source order, so such a reorder is a port patch.

BIT_LINEAR = ('import Mathlib\n\nnamespace OAI.Thin\n\n'
              'private def mesh (x : Args) : ℚ := step x\n\n'
              '/-- Closes `LinearBits` goals. -/\n'
              'syntax "bit_linear" : tactic\n'
              'macro_rules\n'
              '  | `(tactic| bit_linear) => `(tactic|\n'
              '      with_reducible first\n'
              '      | assumption\n'
              '      | exact LinearBits.coordinate _\n'
              '      | apply LinearBits.add <;> bit_linear\n'
              '      | apply LinearBits.mul <;> bit_linear)\n\n'
              'theorem lin_mesh : LinearBits mesh := by\n  unfold mesh; bit_linear\n\n'
              "theorem other (bit_linear' : Nat) : True := trivial\n\nend OAI.Thin\n")
BIT_LINEAR_BODY = ("(repeat' (with_reducible first | assumption | exact LinearBits.coordinate _ | "
                   "apply LinearBits.add | apply LinearBits.mul))")


def test_recursive_syntax_macro_rules_tactic_is_inlined_as_repeat_first():
    from p2mlib import leantext
    out, names = leantext.inline_tactic_macros(BIT_LINEAR)
    assert names == ['bit_linear']
    assert 'syntax' not in out and 'macro_rules' not in out and 'Closes' not in out
    assert 'theorem lin_mesh : LinearBits mesh := by\n  unfold mesh; %s\n' % BIT_LINEAR_BODY in out
    assert "(bit_linear' : Nat)" in out and 'private def mesh' in out
    assert '\n\n\n' not in out
    assert leantext.inline_tactic_macros(out) == (out, [])


QF = 'OAI.Computability.QuantumFactoring.'
QF_SOURCES = {
    QF + 'Rational': ('QF_Rational', (
        'import Mathlib\n\nnamespace ExactQuantumFactoring\n'
        'lemma NetworkEmission.Emits.rConst : True := trivial\n'
        'syntax "rat_emit" : tactic\n'
        'macro_rules\n'
        '  | `(tactic| rat_emit) => `(tactic|\n'
        '    with_reducible_and_instances first\n'
        '    | assumption\n'
        '    | exact BitStackProgram.Emits.const _ _ _\n'
        '    | (apply NetworkEmission.Emits.rOfInt;rat_emit)\n'
        '    | (apply NetworkEmission.Emits.rConst;rat_emit)\n'
        '    | (apply NetworkEmission.Emits.rIfEq <;> rat_emit))\n'
        'end ExactQuantumFactoring\n')),
    QF + 'Polynomial': ('QF_Polynomial', (
        'import Mathlib\nimport OAI.Computability.QuantumFactoring.Rational\n\nnamespace ExactQuantumFactoring\n'
        'syntax "poly_emit" : tactic\n'
        'macro_rules\n'
        '  | `(tactic| poly_emit) => `(tactic|\n'
        '    with_reducible_and_instances first\n'
        '    | assumption\n'
        '    | exact NetworkEmission.PolyEmits.X\n'
        '    | (apply NetworkEmission.PolyEmits.add <;> poly_emit)\n'
        '    | (apply NetworkEmission.PolyEmits.mul <;> poly_emit)\n'
        '    | (apply NetworkEmission.PolyEmits.neg;poly_emit)\n'
        '    | (apply NetworkEmission.PolyEmits.C;rat_emit))\n'
        'end ExactQuantumFactoring\n')),
    QF + 'Use': ('QF_Use', (
        'import Mathlib\nimport OAI.Computability.QuantumFactoring.Polynomial\n\nnamespace Elsewhere\n'
        'lemma a : PolyEmits p := by\n  unfold p;poly_emit\n'
        'lemma b : Emits q := by\n  · rat_emit\n'
        'end Elsewhere\n')),
}
RAT = ('assumption | exact BitStackProgram.Emits.const _ _ _ | apply NetworkEmission.Emits.rOfInt | '
       'apply ExactQuantumFactoring.NetworkEmission.Emits.rConst | apply NetworkEmission.Emits.rIfEq')


def test_mutually_calling_recursive_tactics_are_unioned_in_source_order_across_modules():
    out = O.inline_module_macros(QF_SOURCES)
    use = out[QF + 'Use'][1]
    assert 'poly_emit' not in use and 'rat_emit' not in use
    # poly_emit's own alternatives first, in source order (add before mul: no reordering), then rat_emit's
    # (its tail call `(apply …C; rat_emit)` became `apply …C`); `assumption` once
    assert ("  unfold p;(repeat' (with_reducible_and_instances first | assumption | exact NetworkEmission.PolyEmits.X | "
            "apply NetworkEmission.PolyEmits.add | apply NetworkEmission.PolyEmits.mul | "
            "apply NetworkEmission.PolyEmits.neg | apply NetworkEmission.PolyEmits.C | %s))\n"
            % RAT.replace('assumption | ', '')) in use
    # rat_emit is reached only through poly_emit in `Polynomial`, yet its body is checked at poly_emit's use sites:
    # `Emits.rConst` names the ported `ExactQuantumFactoring.NetworkEmission.Emits.rConst`, which `namespace
    # Elsewhere` does not see, so it is qualified (the Mathlib-or-hypothesis names stay short)
    assert "  · (repeat' (with_reducible_and_instances first | %s))\n" % RAT in use
    for k in (QF + 'Rational', QF + 'Polynomial'):
        assert 'syntax' not in out[k][1] and 'macro_rules' not in out[k][1]


def test_non_recursive_syntax_macro_rules_tactic_is_inlined_like_a_macro():
    from p2mlib import leantext
    text = ('syntax "pos_simp" : tactic\nmacro_rules\n  | `(tactic| pos_simp) => `(tactic| (simp; positivity))\n\n'
            'theorem t : 0 < 1 := by pos_simp\n')
    out, names = leantext.inline_tactic_macros(text)
    assert names == ['pos_simp'] and out == '\ntheorem t : 0 < 1 := by ((simp; positivity))\n'


def test_a_macro_calling_a_macro_is_expanded_whatever_the_order():
    from p2mlib import leantext
    text = ('macro "outer" : tactic => `(tactic| (inner; rfl))\nmacro "inner" : tactic => `(tactic| simp)\n\n'
            'theorem t : 1 = 1 := by outer\n')
    out, _ = leantext.inline_tactic_macros(text)
    assert out.endswith('theorem t : 1 = 1 := by (((simp); rfl))\n')


def test_recursive_tactics_the_port_cannot_flatten_are_dropped_with_a_warning_and_uses_kept():
    # a recursive call that is not the last step of its alternative (`(constructor <;> (go; simp))`) has no
    # `repeat'` form: the definition still goes (the carve would refuse it after the whole build), each use stays
    # as written, so the build fails at once where a hand expansion is needed
    from p2mlib import leantext
    text = ('syntax "go" : tactic\nmacro_rules\n  | `(tactic| go) => `(tactic|\n    first\n    | rfl\n'
            '    | (constructor <;> (go; simp)))\n\ntheorem t : True ∧ True := by\n  go\n')
    with pytest.warns(UserWarning, match=r'`go`.*by hand'):
        out, names = leantext.inline_tactic_macros(text)
    assert names == ['go'] and 'macro_rules' not in out and out.endswith(':= by\n  go\n')


def test_syntax_with_several_macro_rules_arms_is_left_with_a_warning():
    from p2mlib import leantext
    text = ('syntax "two" : tactic\nmacro_rules\n  | `(tactic| two) => `(tactic| rfl)\n'
            'macro_rules\n  | `(tactic| two) => `(tactic| simp)\n\ntheorem t : 1 = 1 := by two\n')
    with pytest.warns(UserWarning, match=r'`two`.*macro_rules'):
        out, names = leantext.inline_tactic_macros(text)
    assert out == text and names == []


def test_elpnorm_norm_drops_its_measurability_argument():
    # d13f23b's `eLpNorm_norm f hf` takes a measurability proof; ours is `eLpNorm_norm f` (oaiq-059)
    src = ("    rw [Lp.norm_toLp,eLpNorm_norm (v i) (Lp.memLp (v i)).aestronglyMeasurable,Lp.norm_def]\n"
           "        simp only [nLp, Lp.norm_toLp, eLpNorm_norm f hf.aestronglyMeasurable]\n")
    assert O.core_rewrites(src) == ("    rw [Lp.norm_toLp,eLpNorm_norm (v i),Lp.norm_def]\n"
                                    "        simp only [nLp, Lp.norm_toLp, eLpNorm_norm f]\n")


def test_elpnorm_le_nnreal_smul_ae_le_mul_drops_its_measurability_argument():
    # d13f23b's `eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hf h p` takes `hf`; ours is `… h p` (oaiq-059)
    src = ("    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul\n"
           "      (hv.continuous_fderiv (by simp)).aestronglyMeasurable\n"
           "      (Eventually.of_forall fun point => by\n"
           "        exact_mod_cast foo point) 2\n"
           "  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' h p\n")
    assert O.core_rewrites(src) == ("    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul\n"
                                    "      (Eventually.of_forall fun point => by\n"
                                    "        exact_mod_cast foo point) 2\n"
                                    "  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' h p\n")


# oaiq-068 (PiExponent, 2026-10-28): d13f23b names differ from ours (0df444a) in five spots.
def test_pi_exponent_renames():
    src = ('PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M N\n'
           'PresheafOfModulesOfCommRing.monoidalCategory\n'
           'exact Ideal.under_lt_under_of_integral_mem_sdiff h x\n'
           'PowerSeries.order_zero_of_isUnit (u.isUnit.map φ)\n'
           'Finset.sum_le_sum_of_subset_of_nonpos (f := a) h g\n'
           'IsCompactElement.exists_finset_of_le_iSup hN f h\n')
    out = O.core_rewrites(src)
    assert 'PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)' in out
    assert 'PresheafOfModules.monoidalCategory' in out and 'OfCommRing.' not in out
    assert 'Ideal.comap_lt_comap_of_integral_mem_sdiff h x' in out
    assert 'PowerSeries.order_zero_of_unit (u' in out
    assert "Finset.sum_le_sum_of_subset_of_nonpos' (f := a)" in out
    assert 'CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hN' in out
    # idempotent: already-qualified names are left alone
    assert O.core_rewrites(out) == out


def test_the_compat_block_declares_transcendental_ne_zero():
    # d13f23b's `Transcendental.ne_zero` (PiExponent CurveZeroPole, oaiq-068); ours has none
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem _root_\.Transcendental\.ne_zero\b', block, re.M)


def test_the_compat_block_declares_extend_of_isometry_and_closed_submodule_norms():
    # d13f23b's `LinearMap.extendOfIsometry` and the normed-space instances on `ClosedSubmodule`
    # (Kadison similarity, oaiq-075); ours has neither
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^noncomputable def _root_\.LinearMap\.extendOfIsometry\b', block, re.M)
    assert re.search(r'^theorem _root_\.LinearMap\.extendOfIsometry_eq\b', block, re.M)
    assert re.search(r'^instance closedSubmoduleNormedAddCommGroup\b', block, re.M)
    assert re.search(r'^instance closedSubmoduleInner\b', block, re.M)


def test_the_compat_block_declares_c_star_order_and_completion_lemmas():
    # d13f23b's `NonUnitalStarAlgHom.map_le_map_iff`, `IsSelfAdjoint.norm_le_max_of_le_of_le` and
    # `LinearIsometry.completion` (Kadison similarity, oaiq-075); ours has none of them
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem _root_\.NonUnitalStarAlgHom\.map_le_map_iff\b', block, re.M)
    assert re.search(r'^theorem _root_\.IsSelfAdjoint\.norm_le_max_of_le_of_le\b', block, re.M)
    assert re.search(r'^noncomputable def _root_\.LinearIsometry\.completion\b', block, re.M)
    assert re.search(r'^theorem _root_\.LinearIsometry\.completion_apply_coe\b', block, re.M)


def test_cstar_algebra_lemmas_take_their_element_as_named_argument():
    # d13f23b's `CStarAlgebra.pow_nonneg a n ha` and `norm_or_neg_norm_mem_spectrum a ha` take the element
    # explicitly; ours has it implicit with the proof an autoParam (Kadison similarity, oaiq-075)
    src = ('exact CStarAlgebra.pow_nonneg b n hb0\n'
           'rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a : M) a.property with ha|ha\n'
           )
    out = O.core_rewrites(src)
    assert 'CStarAlgebra.pow_nonneg (a := b) hb0 n' in out
    assert 'CStarAlgebra.norm_or_neg_norm_mem_spectrum a.property with' in out


def test_the_compat_block_declares_subtype_star_ordered_ring():
    # d13f23b's `Subtype.starOrderedRing` and the instance on a von Neumann algebra (Kadison similarity,
    # oaiq-075); ours has neither
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem _root_\.Subtype\.starOrderedRing\b', block, re.M)
    assert re.search(r'^instance vonNeumannAlgebraStarOrderedRing\b', block, re.M)


def test_the_compat_block_declares_the_non_unital_subalgebra_star_ordered_ring_instance():
    # d13f23b's `Subtype.starOrderedRing` is an instance for every closed non-unital ⋆-subalgebra; OpenAI's
    # projection corners (`ProjectionCorner q hq hqq`, a `NonUnitalStarSubalgebra`) rely on it (q360)
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^instance nonUnitalStarSubalgebraStarOrderedRing\b', block, re.M)


@pytest.mark.lean
def test_the_non_unital_subalgebra_star_ordered_ring_instance_is_found(tmp_path):
    from p2mlib import carve as C
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    f = tmp_path / 'SOR.lean'
    f.write_text('import Mathlib\n\n' + block + '\n'
                 'example {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]\n'
                 '    (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S :=\n'
                 '  inferInstance\n', encoding='utf-8')
    C.compile_file(str(f), None, str(tmp_path / 'olean'))


def test_pow_antitone_takes_the_upper_bound_by_name():
    # d13f23b's `CStarAlgebra.pow_antitone hb1 hb0 hnm`; ours has `ha₀ ha₁` (Kadison similarity, oaiq-075)
    out = O.core_rewrites('simpa only [pow_zero] using CStarAlgebra.pow_antitone hb1 hb0 (Nat.zero_le n)\n')
    assert 'CStarAlgebra.pow_antitone (ha₀ := hb0) (ha₁ := hb1) (Nat.zero_le n)' in out
    assert O.core_rewrites(out) == out


def test_the_compat_block_declares_state_monotone_and_cauchy_schwarz():
    # a norm-one functional with `φ 1 = 1` is monotone, and Cauchy–Schwarz for positive functionals
    # (d13f23b's `monotone_iff_opNorm_eq_map_one`, `PositiveLinearMap.norm_map_star_mul_sq_le`; oaiq-075)
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem monotone_of_opNorm_eq_one_of_apply_one\b', block, re.M)
    assert re.search(r'^theorem _root_\.PositiveLinearMap\.norm_map_star_mul_sq_le\b', block, re.M)


# openai/math modules begin with `open Lean in run_cmd modifyEnv fun env => … nameDenyListExt.addEntry env "name"`
# (a library-suggestion deny list). prove2.me's soundness guard rejects `run_cmd` and `modifyEnv`, so a bundle
# or piece carrying one is refused ("definition does not compile"; Kadison commutator, oaiq-039).

def test_library_suggestion_deny_list_blocks_are_removed():
    src = ('namespace OAI\n\nopen Lean in\nrun_cmd modifyEnv fun env =>\n'
           '  let env := Lean.LibrarySuggestions.nameDenyListExt.addEntry env "a"\n'
           '  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "b"\n\nnoncomputable section\n'
           'open Lean in\nrun_cmd modifyEnv fun env =>\n  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "c"\n\n'
           'theorem t : True := trivial\n')
    out = O.core_rewrites(src)
    assert 'run_cmd' not in out and 'modifyEnv' not in out and 'nameDenyListExt' not in out
    assert out == 'namespace OAI\n\nnoncomputable section\ntheorem t : True := trivial\n' or \
        out.replace('\n\n\n', '\n\n').count('theorem t : True := trivial') == 1
    # another run_cmd is left to fail loudly
    other = 'run_cmd Lean.logInfo "x"\n'
    assert O.core_rewrites(other) == other


def test_the_compat_block_declares_is_unital():
    # d13f23b's `IsUnital` and `IsUnital.toNormedRing` (Kadison similarity CStarCorner, oaiq-075)
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^class IsUnital\b', block, re.M)
    assert re.search(r'^noncomputable def IsUnital\.toNormedRing\b', block, re.M)


def test_the_compat_block_declares_comm_cstar_subalgebra_instance():
    # a closed commutative star subalgebra is a `CommCStarAlgebra` (Kadison similarity, oaiq-075); a def, not a
    # global instance: as one it made `whnf` time out in three FactorGeneration modules that never use it (oaiq-122)
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^noncomputable def starSubalgebraCommCStarAlgebra\b', block, re.M)
    assert not re.search(r'^(noncomputable )?instance starSubalgebraCommCStarAlgebra\b', block, re.M)


def test_comm_cstar_modules_get_the_subalgebra_instance_locally():
    # oaiq-122: only modules naming `CommCStarAlgebra` or `IsMulCommutative` (Kadison similarity's) turn it on
    line = 'attribute [local instance] OAI.starSubalgebraCommCStarAlgebra'
    srcs = {'OAI.A': ('A', 'import Mathlib\n\nvariable {A : Type*} [CommCStarAlgebra A]\ntheorem a : True := trivial\n'),
            'OAI.B': ('B', 'import OAI.A\ntheorem b (S : StarSubalgebra ℂ ℂ) [IsMulCommutative S] : True := trivial\n'),
            'OAI.D': ('D', 'import OAI.A\ntheorem d (S : StarSubalgebra ℂ ℂ) : True := trivial\n')}
    files = O.module_texts(srcs, 'Solutions.X')
    a = files['A.lean']
    assert a.count(line) == 1 and a.index('set_option linter.unreachableTactic false\n') < a.index(line) < a.index('variable')
    assert line in files['B.lean'] and line not in files['D.lean']
    assert O.comm_cstar_line('theorem t [IsMulCommutative S] : True := trivial\n') == line + '\n'
    assert O.comm_cstar_line('theorem t : True := trivial\n') == ''
    assert O.comm_cstar_line('theorem t [CommCStarAlgebra A] : True := trivial\n', None) == \
        'attribute [local instance] starSubalgebraCommCStarAlgebra\n'


# ---------------------------------------------------------------- the map fallback names its measurability first
# oaiq-054 (HardSphere), oaiq-061 (Perceptron), oaiq-071 (CoulombAtom), oaiq-072 (SKGap): the chain timed out or hit
# maxRecDepth where a hypothesis or a lemma of the port proved the map measurable at once. Snippets from the sources.

def _named_first(*alts):
    return ("first | exact Measure.isProbabilityMeasure_map (by first | %s) | "
            "(set_option synthInstance.maxHeartbeats 20000 in infer_instance) | " % ' | '.join(alts))


def test_the_fallback_bounds_instance_search_and_tries_it_before_the_tactic_chain():
    assert O._PM_FALLBACK.startswith("first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | ")
    assert O._PM_FALLBACK.endswith("exact Measure.isProbabilityMeasure_map (by %s)" % O.AEM_TAC)


def test_a_let_bound_map_uses_the_measurability_hypothesis_in_scope():
    # SKGap IntegrableResidualRecipeSq / RegeneratedNormalizedQuery (oaiq-072)
    src = ("open MeasureTheory\n"
           "theorem normalized_query {ν : Measure ℝ} [IsProbabilityMeasure ν] : True := by\n"
           "  let φ := fun x => (x,residualRecipe u g c x/Real.sqrt s)\n"
           "  let ν' := ν.map φ\n"
           "  have hφ : Measurable φ := by\n"
           "    apply measurable_id.prodMk\n"
           "  let : IsProbabilityMeasure ν' := inferInstance\n")
    out = O.core_rewrites(src)
    assert "  let : IsProbabilityMeasure ν' := by " + _named_first("exact hφ.aemeasurable") in out
    assert O.core_rewrites(out) == out


def test_a_lipschitz_binder_of_the_mapped_function_is_used():
    # SKGap ProdFst (oaiq-072): `(hf : LipschitzWith K f)` ... `have : IsProbabilityMeasure (ν.map f) := inferInstance`
    src = ("open MeasureTheory\n"
           "lemma ExponentialEmpiricalConcentration.lipschitz_secondMoment\n"
           "    {ν : Measure E} [IsProbabilityMeasure ν] (f : E → ℝ) {K : ℝ≥0}\n"
           "    (hf : LipschitzWith K f) (hg : Measurable g)\n"
           "    (hi : Integrable (fun x => f x^2) ν) : True := by\n"
           "  have : IsProbabilityMeasure (ν.map f) := inferInstance\n")
    out = O.core_rewrites(src)
    assert "  have : IsProbabilityMeasure (ν.map f) := by " + _named_first("exact hf.continuous.measurable.aemeasurable") in out
    assert "hg.aemeasurable" not in out             # a hypothesis about another function is not named


def test_no_named_fact_leaves_the_plain_fallback():
    src = ("open MeasureTheory\n"
           "lemma foo (hg : Measurable g) : True := by\n"
           "  have : IsProbabilityMeasure (ν.map f) := inferInstance\n")
    assert "  have : IsProbabilityMeasure (ν.map f) := by %s\n" % O._PM_FALLBACK in O.core_rewrites(src)


def test_unfold_of_a_def_uses_the_lemma_declared_for_its_mapped_function():
    # HardSphere BridgeReference (oaiq-054): the chain hit maxRecDepth; `midpointPoint_continuous t y z` closes it
    src = ("open MeasureTheory\n"
           "lemma midpointPoint_continuous (t : ℝ) (y z : Point) : Continuous (midpointPoint t y z) := by\n"
           "  fun_prop\n"
           "\n"
           "def midpointLaw (t : ℝ) (y z : Point) : Measure Point := midpointNoise.map (midpointPoint t y z)\n"
           "instance midpointLaw_probability (t : ℝ) (y z : Point) : IsProbabilityMeasure (midpointLaw t y z) := by\n"
           "  unfold midpointLaw\n"
           "  infer_instance\n")
    out = O.core_rewrites(src)
    assert ("  unfold midpointLaw\n  " +
            _named_first("(apply Continuous.aemeasurable; apply midpointPoint_continuous <;> assumption)")) in out
    assert O.core_rewrites(out) == out


def test_a_one_line_unfold_then_infer_instance_gets_the_fallback():
    # HardSphere Bridges/Index (oaiq-054): `by unfold wiener; infer_instance` was not rewritten at all
    src = ("open MeasureTheory\n"
           "lemma measurable_path : Measurable path := by\n"
           "  fun_prop\n"
           "\n"
           "def wiener : Measure C(Time, ℝ) := law.map path\n"
           "instance : IsProbabilityMeasure wiener := by unfold wiener; infer_instance\n"
           "instance : IsProbabilityMeasure ν := by simp only [foo]; infer_instance\n"
           "instance : Fintype X := by unfold X; infer_instance\n")
    out = O.core_rewrites(src)
    assert ("instance : IsProbabilityMeasure wiener := by unfold wiener; (" +
            _named_first("(apply Measurable.aemeasurable; apply measurable_path <;> assumption)")) in out
    assert "instance : IsProbabilityMeasure ν := by simp only [foo]; (%s)\n" % O._PM_FALLBACK in out
    assert "instance : Fintype X := by unfold X; infer_instance\n" in out
    assert O.core_rewrites(out) == out


def test_a_constructor_slot_uses_a_lemma_declared_in_another_module():
    # Perceptron CovarianceMatrix (oaiq-061): `gramCovariance_continuous` lives in SphericalField GaussianRows
    src = ("open MeasureTheory\n"
           "noncomputable def gramLaw {E : Type*} [MeasurableSpace E]\n"
           "    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) : ProbabilityMeasure (CovarianceMatrix (Fin n)) :=\n"
           "  ⟨(Measure.pi (fun _ : Fin n => μ)).map gramCovariance,\n"
           "    inferInstance⟩\n")
    known = O.declared_lemmas(["lemma gramCovariance_continuous {ι E : Type*} [Fintype ι] :\n    Continuous x := by\n"])
    out = O.core_rewrites(src, known=known)
    assert ("    (by " + _named_first("(apply Continuous.aemeasurable; apply gramCovariance_continuous <;> assumption)")) in out
    assert "(by %s)⟩" % O._PM_FALLBACK in O.core_rewrites(src)        # not declared anywhere: plain


def test_module_texts_pass_every_modules_lemmas():
    srcs = {'OAI.A': ('A', "lemma gramCovariance_continuous : Continuous gramCovariance := by\n  fun_prop\n"),
            'OAI.B': ('B', "import OAI.A\nopen MeasureTheory\nnoncomputable def g (μ : Measure E) [IsProbabilityMeasure μ] :\n"
                           "    ProbabilityMeasure M :=\n  ⟨μ.map gramCovariance,\n    inferInstance⟩\n")}
    files = O.module_texts(srcs, 'Solutions.X')
    assert 'apply gramCovariance_continuous <;> assumption' in files['B.lean']


def test_inferinstanceas_of_a_map_becomes_show_by_the_fallback():
    # SKGap IndependentPathTail and GOE (oaiq-072), Perceptron (oaiq-061)
    src = ("open MeasureTheory\n"
           "lemma tail_law (hB : IsBrownian B) : IsProbabilityMeasure (P.map X) := by\n"
           "  exact inferInstanceAs (IsProbabilityMeasure (P.map _))\n"
           "lemma goe : True := by\n"
           "  let : IsProbabilityMeasure (goeLaw (ι := ι) r) :=\n"
           "    inferInstanceAs (IsProbabilityMeasure ((gaussianCoordinates (MatrixCoordinates ι)).map _))\n"
           "  have := inferInstanceAs (IsProbabilityMeasure ((stdGaussian E).map (σ • ·)))\n"
           "  have := inferInstanceAs (IsProbabilityMeasure μ)\n"
           "  have := inferInstanceAs (Fintype (X.map f))\n")
    out = O.core_rewrites(src)
    assert "  exact (show IsProbabilityMeasure (P.map _) by %s)\n" % O._PM_FALLBACK in out
    assert ("    (show IsProbabilityMeasure ((gaussianCoordinates (MatrixCoordinates ι)).map _) by %s)\n"
            % O._PM_FALLBACK) in out
    assert "  have := (show IsProbabilityMeasure ((stdGaussian E).map (σ • ·)) by %s)\n" % O._PM_FALLBACK in out
    assert "  have := inferInstanceAs (IsProbabilityMeasure μ)\n" in out
    assert "  have := inferInstanceAs (Fintype (X.map f))\n" in out
    assert O.core_rewrites(out) == out


def test_probabilitymeasure_binder_dot_map_gets_its_proof():
    # Perceptron ProbabilityMaps (oaiq-061): a lemma statement and `(… : Measure X)` casts of `μ.map (F n)`
    src = ("open MeasureTheory\n"
           "lemma probabilityMap_tendsto_of_ae_tendsto {Ω X : Type*}\n"
           "    (μ : ProbabilityMeasure Ω) (F : ℕ → Ω → X) (G : Ω → X)\n"
           "    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)\n"
           "    (hlim : ∀ᵐ ω ∂(μ : Measure Ω), Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) :\n"
           "    Tendsto (fun n => μ.map (F n)) atTop (𝓝 (μ.map G)) := by\n"
           "  have he n : (∫ x, f x ∂(μ.map (F n) : Measure X)) =\n"
           "      ∫ ω, f (F n ω) ∂(μ : Measure Ω) :=\n"
           "    integral_map (hF n).aemeasurable f.measurable.aestronglyMeasurable\n")
    out = O.core_rewrites(src)
    tac = lambda h: 'first | exact %s | ' % h + O.AEM_TAC[len('first | '):]
    assert "Tendsto (fun n => μ.map (f := (F n)) (by %s)) atTop" % tac('(hF n).aemeasurable') in out
    assert "(𝓝 (μ.map (f := G) (by %s)))" % tac('hG.aemeasurable') in out
    assert "∂(μ.map (f := (F n)) (by %s) : Measure X)" % tac('(hF n).aemeasurable') in out
    assert "∂(μ : Measure Ω)" in out
    assert O.core_rewrites(out) == out


def test_probabilitymeasure_dot_map_in_a_def_body_and_an_applied_family():
    # IndependentSets PatternInvariant (oaiq-069), Perceptron `(μ n).map f = μ n` (oaiq-061)
    src = ("lemma ListPattern.measurable_restrict {s d : ℕ} (e : X ↪o Y) :\n"
           "    Measurable (ListPattern.restrict (s := s) (d := d) e) := by\n"
           "  fun_prop\n"
           "noncomputable def restrictionLaw {s d : ℕ} {X Y : Type*}\n"
           "    [LinearOrder X] [LinearOrder Y] (e : X ↪o Y)\n"
           "    (μ : ProbabilityMeasure (ListPattern s d Y)) : ProbabilityMeasure (ListPattern s d X) :=\n"
           "  μ.map (ListPattern.restrict e)\n"
           "lemma relabel (μ : ℕ → ProbabilityMeasure X) (hc : Continuous c) (n : ℕ) :\n"
           "    (μ n).map c = μ n := by\n"
           "  sorry\n")
    out = O.core_rewrites(src)
    assert ("  μ.map (f := (ListPattern.restrict e)) (by first | (apply Measurable.aemeasurable; apply "
            "ListPattern.measurable_restrict <;> assumption) | fun_prop") in out
    assert "    (μ n).map (f := c) (by first | exact hc.measurable.aemeasurable | fun_prop" in out
    assert O.core_rewrites(out) == out


def test_typed_lambda_binder_dot_map_gets_its_proof():
    # CircleDomains (q146): `fun μ : ProbabilityMeasure X => μ.map f` in statements and `let`s; the binder
    # names the type, so the map takes its proof like a declaration binder's
    src = ("lemma emb {A B : Type*} {f : A → B} (hfm : MeasurableEmbedding f) :\n"
           "    IsEmbedding (fun μ : ProbabilityMeasure A => μ.map f) := by\n"
           "  sorry\n"
           "lemma meas (f : Ω → T) (hf : Measurable f) :\n"
           "    Measurable (fun μ : MeasureTheory.ProbabilityMeasure (T 0) => μ.map f) := by\n"
           "  sorry\n")
    out = O.core_rewrites(src)
    assert "(fun μ : ProbabilityMeasure A => μ.map (f := f) (by first | exact hfm.measurable.aemeasurable" in out \
        or "(fun μ : ProbabilityMeasure A => μ.map (f := f) (by first | " in out
    assert "(fun μ : MeasureTheory.ProbabilityMeasure (T 0) => μ.map (f := f) (by first | exact hf.aemeasurable" in out
    assert O.core_rewrites(out) == out


def test_variable_and_exists_binders_dot_map_gets_its_proof():
    # CircleDomains (q146): `variable (μ : ProbabilityMeasure X)` used by later theorems (TerminalArcLaw), and a
    # statement's `∃ P : ProbabilityMeasure A, P.map K = η` (ProbabilityImageLifting)
    src = ("variable (μ : ProbabilityMeasure C(PathTime, Sphere)) (hfm : AEMeasurable f (μ : Measure _))\n"
           "theorem hit_le (x : Sphere) :\n"
           "    pathHitProbability (μ.map f) x ≤ pathHitProbability μ x := by\n"
           "  sorry\n"
           "theorem lift (K : A → B) (hK : Measurable K) (η : ProbabilityMeasure B) :\n"
           "    ∃ P : ProbabilityMeasure A, P.map K = η := by\n"
           "  sorry\n")
    out = O.core_rewrites(src)
    assert "pathHitProbability (μ.map (f := f) (by first | " in out
    assert "∃ P : ProbabilityMeasure A, P.map (f := K) (by first | exact hK.aemeasurable" in out
    assert O.core_rewrites(out) == out


def test_variable_binder_is_shadowed_by_a_later_binder():
    src = ("variable (μ : ProbabilityMeasure X)\n"
           "lemma a (μ : Measure X) : μ.map f = 0 := sorry\n"
           "lemma b {ν μ : Measure X} : μ.map f = ν := sorry\n")
    assert O.core_rewrites(src) == src


def test_forall_family_binder_dot_map_gets_its_proof():
    # CircleDomains (q146) CountableCodedCollarLaws: `(μ : ∀ i, ProbabilityMeasure (Ω i))`, used as `(μ i).map (a i)`
    src = ("theorem fam (Ω : I → Type*) [∀ i, MeasurableSpace (Ω i)]\n"
           "    (μ : ∀ i, ProbabilityMeasure (Ω i)) (a : ∀ i, Ω i → X) (ha : ∀ i, Measurable (a i))\n"
           "    (h : ∀ i, NullSingletonClass (law ((μ i).map (a i)) : Measure X)) : True := by\n"
           "  trivial\n")
    out = O.core_rewrites(src)
    assert "law ((μ i).map (f := (a i)) (by first | " in out
    assert O.core_rewrites(out) == out


def test_dot_map_is_left_alone_unless_a_binder_makes_mu_a_probability_measure():
    src = ("lemma a (μ : Measure X) : μ.map f = 0 := sorry\n"
           "lemma b (μ : ProbabilityMeasure X) : (μ : Measure X).map f = 0 := sorry\n"
           "lemma c (P : ProbabilityMeasure X) : (law K P).map f = P := sorry\n"
           "lemma d (μ : ProbabilityMeasure X) : ∀ ν, (fun μ => μ.map f) ν = ν := sorry\n"
           "lemma e (μ : ProbabilityMeasure X) (hf : AEMeasurable f μ) : μ.map hf = μ := sorry\n"
           "lemma f (μ : ProbabilityMeasure X) : μ.map (f := g) (by fun_prop) = μ := sorry\n")
    assert O.core_rewrites(src) == src


def test_inferinstanceas_with_a_hole_takes_the_function_from_the_statement():
    # SKGap IndependentPathTail (oaiq-072): `(P.map _)`; without a name the chain's `measurability` hit maxRecDepth
    src = ("open MeasureTheory\n"
           "lemma measurable_path : Measurable path := by\n  fun_prop\n"
           "lemma tail {P : Measure ℝ} [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map path) := by\n"
           "  exact inferInstanceAs (IsProbabilityMeasure (P.map _))\n")
    out = O.core_rewrites(src)
    assert ("  exact (show IsProbabilityMeasure (P.map _) by " +
            _named_first("(apply Measurable.aemeasurable; apply measurable_path <;> assumption)")) in out


# ---------------------------------------------------------------- MemLp.mul swapped its factors
# d13f23b `MemLp.mul hφ hf : MemLp (φ * f)`; ours `MemLp.mul hf hφ : MemLp (φ * f)`; d13f23b's `fun_mul` (and the
# deprecated `mul'`) is our `mul'`, likewise swapped; the argument names `hφ`/`hf` agree, so the port names them. Sites from HardSphere (oaiq-054), Conductivity (oaiq-059),
# CoulombAtom (oaiq-071), SKGap (oaiq-072).

def test_memlp_mul_swaps_where_the_receiver_is_certainly_memlp():
    src = ("def apply (f : α → ℂ) (hf : MemLp f ∞ μ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=\n"
           "  (hf.mul (Lp.memLp u)).toLp (f * u)\n"
           "lemma clm_mul (f g : α → ℂ) (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ)\n"
           "    (u : Lp ℂ 2 μ) : clm (f * g) (hf.mul hg) u = clm f hf (clm g hg u) := by\n"
           "  sorry\n"
           "def mul (f g : T) : T where\n"
           "  smooth := f.smooth.mul g.smooth\n"
           "  memLp_top := f.memLp_top.mul g.memLp_top\n"
           "lemma x : True := by\n"
           "    exact (f.memLp_top.mul (g.partial_memLp_top p)).add\n"
           "      (g.memLp_top.mul (f.partial_memLp_top p))\n"
           "lemma y (hf : MemLp f 2 volume) : True := by\n"
           "  have hfm : MemLp (fun X ↦ f X*u (Fin.tail X)) 2 volume :=\n"
           "    hf.mul (memLp_configurationTail (Lp.memLp u))\n"
           "lemma z (hA : ∀ i k, MemLp (A i k) 2 μ) : True := by\n"
           "    exact ((attachedCollarTensor_entry_memLp s ha i j).restrict D).mul (r := 2)\n"
           "      (originalPiGradient_memLp hD hb v j)\n"
           "  exact (hA i k).mul (r := 2) ((memLp_piLp_iff.mp hE) (k,j))\n"
           "  have h4 : MemLp (fun x => a x * b x) 1 μ :=\n"
           "    (centeredSquared_memLp v i j).mul (centeredSquared_memLp v j k)\n")
    out = O.core_rewrites(src)
    assert "  (MeasureTheory.MemLp.mul (hφ := hf) (hf := (Lp.memLp u))).toLp (f * u)\n" in out
    assert "clm (f * g) (MeasureTheory.MemLp.mul (hφ := hf) (hf := hg)) u = clm f hf" in out
    assert "  smooth := f.smooth.mul g.smooth\n  memLp_top := MeasureTheory.MemLp.mul (hφ := f.memLp_top) (hf := g.memLp_top)\n" in out
    assert ("    exact (MeasureTheory.MemLp.mul (hφ := f.memLp_top) (hf := (g.partial_memLp_top p))).add\n"
            "      (MeasureTheory.MemLp.mul (hφ := g.memLp_top) (hf := (f.partial_memLp_top p)))\n") in out
    assert "    MeasureTheory.MemLp.mul (hφ := hf) (hf := (memLp_configurationTail (Lp.memLp u)))\n" in out
    assert ("    exact MeasureTheory.MemLp.mul (hφ := ((attachedCollarTensor_entry_memLp s ha i j).restrict D)) (r := 2)\n"
            "      (hf := (originalPiGradient_memLp hD hb v j))\n") in out
    assert "  exact MeasureTheory.MemLp.mul (hφ := (hA i k)) (r := 2) (hf := ((memLp_piLp_iff.mp hE) (k,j)))\n" in out
    assert "    MeasureTheory.MemLp.mul (hφ := (centeredSquared_memLp v i j)) (hf := (centeredSquared_memLp v j k))\n" in out
    assert O.core_rewrites(out) == out


def test_memlp_fun_mul_becomes_our_swapped_mul_prime():
    src = ("lemma a (ht : MemLp t 2 μ) : True := by\n"
           "  exact ht.fun_mul hf\n"
           "  have := (hd.memLp.fun_mul (Lp.memLp (F.val none)))\n"
           "  exact MemLp.mul (Lp.memLp u) ht\n"
           "  exact MemLp.fun_mul ht (Lp.memLp u)\n")
    out = O.core_rewrites(src)
    assert "  exact MeasureTheory.MemLp.mul' (hφ := ht) (hf := hf)\n" in out
    assert "  have := (MeasureTheory.MemLp.mul' (hφ := hd.memLp) (hf := (Lp.memLp (F.val none))))\n" in out
    assert "  exact MemLp.mul (hφ := (Lp.memLp u)) (hf := ht)\n" in out
    assert "  exact MemLp.mul' (hφ := ht) (hf := (Lp.memLp u))\n" in out
    assert O.core_rewrites(out) == out


def test_other_mul_calls_are_left_alone():
    src = ("lemma a (hf : Continuous f) (hg : Integrable g μ) (hm : MemLp m 2 μ) : True := by\n"
           "  exact hf.mul hg\n"
           "  exact (hf.continuous).mul (hg.integrable)\n"
           "  exact hm.integrable.mul hg\n"
           "  exact foo (hm).mul hg\n"                        # an argument of foo: `foo ((hm).mul) hg`
           "  exact (memLp_piLp_iff.mp hE).mul hg\n"         # an iff's direction: not certain
           "  exact hm.mul hg x\n"                            # two positional arguments
           "  exact (hasDerivAt_id x).mul (hasDerivAt_const x c)\n"
           "  have := foo\n    hm.mul hg\n")                 # a continuation argument of foo
    assert O.core_rewrites(src) == src


# q231 (Riesz rectifiability): nine MemLp.mul / MemLp.smul sites survived the port unswapped, one build round each.
# The receivers came from untyped `have h := …_memLp …`, and `MemLp.smul` (likewise swapped: d13f23b `smul hφ hf`,
# ours `smul hf hφ`, names agreeing) was not handled at all.

def test_memlp_mul_receiver_from_an_untyped_have_of_a_memlp_lemma():
    src = ("theorem t (hL2 : MemLp w 2 ν) : True := by\n"
           "  have htestL2 := squared_cutoff_test_memLp ν w χ hw hχ hL2 hbound\n"
           "  have hprodLp : MemLp (fun x => (χ x ^ 2 * w x) * w x) 1 ν := htestL2.mul hL2\n"
           "  have hf := weightedDifference_memLp (p + 1) w hw (μ.prod μ)\n"
           "    (fractionalEnergy_integrable_of_ae_lipschitz p C μ hg w hw K hK r hr hdiam)\n"
           "  have hgtest := weightedDifference_memLp (p + 1) ψ hψ (μ.prod μ) h\n"
           "  have hprod : MemLp (fun q : Ambient d × Ambient d =>\n"
           "      weightedDifference (p + 1) w q.1 q.2 * weightedDifference (p + 1) ψ q.1 q.2)\n"
           "      1 (μ.prod μ) := hf.mul hgtest\n"
           "  have ha := normalizedSetIndicator_memLp μ A hA hAf\n"
           "  have hp : MemLp (fun x => a x * b x) 1 μ :=\n"
           "    ha.mul hb\n"
           "  have hφL2 := lipschitz_height_memLp_on_ball m C μ hg φ L hφ a R hR\n"
           "  have hφw : Integrable (fun x => φ x * w x) ν := memLp_one_iff_integrable.mp (hφL2.mul hwL2)\n")
    out = O.core_rewrites(src)
    assert ":= MeasureTheory.MemLp.mul (hφ := htestL2) (hf := hL2)\n" in out
    assert "      1 (μ.prod μ) := MeasureTheory.MemLp.mul (hφ := hf) (hf := hgtest)\n" in out
    assert "    MeasureTheory.MemLp.mul (hφ := ha) (hf := hb)\n" in out
    assert "memLp_one_iff_integrable.mp (MeasureTheory.MemLp.mul (hφ := hφL2) (hf := hwL2))\n" in out
    assert O.core_rewrites(out) == out


def test_memlp_mul_receiver_from_a_have_that_is_not_certainly_memlp_is_left():
    src = ("theorem t (hm : MemLp m 2 μ) : True := by\n"
           "  have hi := integrable_of_memLp hm\n"            # concludes Integrable
           "  exact hi.mul hg\n"
           "  have hc := foo x\n"
           "  exact hc.mul hg\n"
           "  have hm := hm.integrable one_ne_zero\n"         # the last binding of hm wins
           "  exact hm.mul hg\n")
    assert O.core_rewrites(src) == src


def test_memlp_smul_is_swapped_like_mul():
    src = ("theorem truncation (f : Ambient d → ℝ) (hf : MemLp f 2 μ) : True := by\n"
           "  apply memLp_one_iff_integrable.mp\n"
           "  exact (hf.restrict _).smul (kernel_memLp_two_on_exterior n hn C μ hg x ε hε)\n"
           "theorem pairing (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (e : E) : True := by\n"
           "  have hi : Integrable (fun x => f x • u x) μ := memLp_one_iff_integrable.mp (hf.smul hu)\n"
           "  exact MemLp.smul hf (Lp.memLp v)\n"
           "  exact MeasureTheory.MemLp.smul (hφ := hf) (hf := hu)\n")
    out = O.core_rewrites(src)
    assert ("  exact MeasureTheory.MemLp.smul (hφ := (hf.restrict _)) "
            "(hf := (kernel_memLp_two_on_exterior n hn C μ hg x ε hε))\n") in out
    assert "memLp_one_iff_integrable.mp (MeasureTheory.MemLp.smul (hφ := hf) (hf := hu))\n" in out
    assert "  exact MemLp.smul (hφ := hf) (hf := (Lp.memLp v))\n" in out
    assert "  exact MeasureTheory.MemLp.smul (hφ := hf) (hf := hu)\n" in out
    assert O.core_rewrites(out) == out
    other = ("lemma a (hg : Integrable g μ) (hm : MemLp m 2 μ) : True := by\n"
             "  exact hg.smul hm\n  exact hm.const_smul c\n  exact hm.integrable.smul c\n")
    assert O.core_rewrites(other) == other


# ---------------------------------------------------------------- oaiq-054..072 renames and argument changes
# signatures checked against both Mathlibs (d13f23b vs 0df444a), 2026-10-28

def test_oaiq_renames():
    src = ("  exact (Submodule.isTopologicalAddGroup H10).toContinuousAdd\n"
           "  simp only [LinearMap.coe_ofClass, map_mul]\n"
           "  induction o using Ordinal.lt_wf.induction with\n  | ind o ih =>\n"
           "  refine OAI.unifIntegrable_of_enn ?_\n  exact unifIntegrable_iff.2 h\n"
           "  rw [he,cgf_gaussianReal hlaw]\n")
    out = O.core_rewrites(src)
    assert "(Submodule.topologicalAddGroup H10).toContinuousAdd" in out
    assert "simp only [LinearMap.coe_coe, map_mul]" in out
    assert "induction o using WellFoundedLT.induction with\n  | ind o ih =>" in out
    assert "exact OAI.unifIntegrable_of_enn h" in out
    assert "rw [he,cgf_gaussianReal hlaw.map_eq]" in out
    # look-alikes stay
    same = "  exact Ordinal.lt_wf.has_min s hs\n  exact InvImage.wf ZFSet.rank Ordinal.lt_wf\n  exact unifIntegrable_iff.mp h\n"
    assert O.core_rewrites(same) == same


def test_measurability_taking_lemmas_go_to_their_compat_forms():
    src = ("  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable\n"
           "  · exact (FiniteMeasure.mass_map_le measurable_subtype_coe.aemeasurable).trans hν'\n"
           "  exact (Measure.lintegral_bind_le _ _ hkernel).trans ?_\n"
           "    _ ≤ _ := lintegral_map_le (fun pair => f pair)\n      measurable_prodMk_left.aemeasurable\n")
    out = O.core_rewrites(src)
    assert "  exact OAI.isProbabilityMeasure_of_map_ae measurable_fst.aemeasurable\n" in out
    assert "(OAI.finiteMeasure_mass_map_le measurable_subtype_coe.aemeasurable).trans hν'" in out
    assert "(OAI.lintegral_bind_le_ae _ _ hkernel).trans ?_" in out
    assert "lintegral_map_le_ae (fun pair => f pair)\n      measurable_prodMk_left.aemeasurable" in out
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    for n in ('isProbabilityMeasure_of_map_ae', 'finiteMeasure_mass_map_le', 'lintegral_bind_le_ae',
              'lintegral_map_le_ae'):
        assert re.search(r'^theorem %s\b' % n, block, re.M), n


def test_elpnorm_lt_top_iff_drops_a_bare_third_argument():
    # CoulombAtom TensorLp (oaiq-071), DiskMaximal WeakLimits
    src = ("  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top\n    (p := 2) (by norm_num) (by simp) hm).mpr\n"
           "  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num) hmax]\n")
    out = O.core_rewrites(src)
    assert "(p := 2) (by norm_num) (by simp)).mpr" in out
    assert "(by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)]" in out


def test_joinedin_map_of_a_continuous_on_and_meas_ge_hf():
    src = ("  exact (hj.map hc.continuousOn).mono h\n  exact hj.map hc\n"
           "  have := meas_ge_le_mul_pow_eLpNorm_enorm μ hp hp' (f := fun ω : Noise ↦ ω i)\n")
    out = O.core_rewrites(src)
    assert "(hj.map_continuousOn hc.continuousOn).mono h" in out and "exact hj.map hc\n" in out
    assert "meas_ge_le_mul_pow_eLpNorm_enorm (hf := by %s) μ hp hp'" % O.AESM_TAC in out


def test_joinedin_map_rewrite_leaves_a_function_argument_alone():
    # Yamabe q888: `g.chart.map` is the function argument, `….continuousOn` the next one
    src = ("def p := CompactGraph.ofInjection hc g.chart.map g.chart.emb.continuous.continuousOn (show _ from rfl)\n"
           "  have z := (hj.map (hc.continuousOn.mono h)).mono k\n  exact hj.map hc.continuousOn\n")
    out = O.core_rewrites(src)
    assert "hc g.chart.map g.chart.emb" in out
    assert out.count(".map_continuousOn") == 2


def test_eventuallyeqset_renames_and_the_simple_graph_hom_token():
    # Yamabe q888: 17 uses in 10 modules; ours has `→g` as a global token, so `K→g y` no longer parses
    src = ("  rw [nhdsWithin_eq_iff_eventuallyEqSet, eventuallyEqSet_iff]\n  exact inter_eventuallyEqSet_left.mpr h\n"
           "  have : y∈K→g y=f y := h\n  let l := LinearMap.ofClass a\n  exact (φ : G →g H)\n")
    out = O.core_rewrites(src)
    assert "rw [nhdsWithin_eq_iff_eventuallyEq, eventuallyEq_set]" in out and "inter_eventuallyEq_left.mpr" in out
    assert "y∈K → g y=f y" in out and "LinearMapClass.linearMap a" in out and "G →g H" in out


def test_simp_lists_naming_ite_true_also_name_if_true():
    # oaiq-056, BalancedRyser oaiq-063: an `if True` with a non-standard Decidable instance
    src = ("  · simp only [hr, ite_true]\n  simpa only [ite_true, foo] using h\n  rw [ite_true]\n"
           "  dsimp only [ite_true]\n  simp only [ite_true, if_true]\n  simp [Finset.sum_ite, ite_true] at h\n")
    out = O.core_rewrites(src)
    assert "  · simp only [hr, ite_true, if_true]\n" in out
    assert "  simpa only [ite_true, if_true, foo] using h\n" in out
    assert "  rw [ite_true]\n  dsimp only [ite_true]\n  simp only [ite_true, if_true]\n" in out
    assert "  simp [Finset.sum_ite, ite_true, if_true] at h\n" in out
    assert O.core_rewrites(out) == out


def test_simp_lists_naming_ite_false_also_name_if_false():
    # oaiq-078: ~15 modules under `open scoped Classical`, `if False` left unsimplified
    src = "  simp only [ite_false, hx]\n  simp only [ite_true, ite_false]\n  simp [dite_false]\n  rw [ite_false]\n"
    out = O.core_rewrites(src)
    assert "  simp only [ite_false, if_false, hx]\n" in out
    assert "  simp only [ite_true, if_true, ite_false, if_false]\n" in out
    assert "  simp [dite_false]\n  rw [ite_false]\n" in out
    assert O.core_rewrites(out) == out


def test_identifiers_that_full_mathlib_makes_tokens_are_escaped():
    # oaiq-082 BinPacking: Std-only OpenAI modules, but our Compat imports Mathlib, whose `variables`
    # command and `c[...]` cycle notation then swallow these identifiers
    src = ("/-- the variables of a formula; `c[j]` in prose -/\n"
           "structure Literal (variables : Nat) where\n  index : Fin variables\n"
           "abbrev Clause (variables : Nat) := Vector (Literal variables) 3\n"
           "structure Formula where\n  variables : Nat\n"
           "inductive Slot | input | variables | counter\n"
           "example (F : Formula) : F.variables = F.variables := rfl  -- change-of-variables\n"
           "theorem t (c : Clause 3) (j : Fin 3) (hj : c[j].eval A = true) : afterHeaders_variables = c[j+1]! := by\n"
           "  exact (c[1, 2] : Equiv.Perm (Fin 3))\n")
    out = O.core_rewrites(src)
    assert out.startswith("/-- the variables of a formula; `c[j]` in prose -/\n")
    assert "structure Literal («variables» : Nat) where\n  index : Fin «variables»\n" in out
    assert "(Literal «variables») 3" in out and "  «variables» : Nat\n" in out
    assert "| input | «variables» | counter" in out
    assert "F.variables = F.variables := rfl  -- change-of-variables\n" in out
    assert "(hj : (c)[j].eval A = true) : afterHeaders_variables = (c)[j+1]! := by" in out
    assert "exact (c[1, 2] : Equiv.Perm (Fin 3))" in out
    assert O.core_rewrites(out) == out


def test_finset_antidiagonal_is_the_class_one_unless_the_file_uses_hahn_series():
    src = ("  Fintype.ofFinset (Finset.antidiagonal n) (by intro p; exact Finset.mem_antidiagonal)\n")
    assert O.core_rewrites(src) == ("  Fintype.ofFinset (Finset.HasAntidiagonal.antidiagonal n) "
                                    "(by intro p; exact Finset.HasAntidiagonal.mem_antidiagonal)\n")
    hahn = "  rw [HahnSeries.coeff_mul]\n  simp [Finset.mem_antidiagonal, Finset.antidiagonal hs ht a]\n"
    assert O.core_rewrites(hahn) == hahn


# ---------------------------------------------------------------- HasDerivAt pi-form vs lambda-form

def test_convert_funext_rfl_becomes_congr_deriv():
    # OpenAI's `HasDerivAt.add/sub/mul…` conclude lambdas, ours Pi-form sums; `convert h using 1` then
    # leaves a function goal `funext x; rfl` (and instance diamonds that `funext` cannot touch).
    # The function equality is definitional, so only the derivative value needs proving
    # (oaiq-080: Boltzmann, 14 sites).
    src = ('theorem foo : HasDerivAt f (g x) x := by\n'
           '  have h := (hasDerivAt_id x).add_const 1\n'
           '  convert h using 1\n'
           '  · funext y\n'
           '    rfl\n'
           '  · ring\n')
    out = O.core_rewrites(src)
    assert 'refine h.congr_deriv (Eq.symm ?_)\n  · ring\n' in out
    assert 'funext' not in out
    # the first-bullet-only form, and a multi-line term
    src2 = ('theorem foo : HasFDerivAt f f\' x := by\n'
            '  convert (a.sub\n      b) using 1\n'
            '  · rfl\n'
            '  · ext v\n    simp\n')
    out2 = O.core_rewrites(src2)
    assert 'refine (a.sub\n      b).congr_fderiv (Eq.symm ?_)\n  · ext v\n    simp\n' in out2
    # a function bullet that does real work is not the rfl rule's (the ext rule keeps its body)
    src3 = ('theorem foo : HasDerivAt f (g x) x := by\n'
            '  convert h using 1\n'
            '  · funext y\n'
            '    exact (Real.sqrt_sq (norm_nonneg _)).symm\n'
            '  · ring\n')
    assert 'congr_deriv' not in O.convert_funext_rfl_to_congr_deriv(src3)


def test_convert_rfl_rewrite_does_not_swallow_an_earlier_convert():
    # the lazy `convert (.+?) using 1` ran across a convert that has no `· rfl` bullet and ended at a
    # later one, mangling the proof between them (oaiq-091, EinsteinFour SineLogPolynomial)
    src = ('theorem a : HasDerivAt f (g x) x := by\n'
           '  convert h1 using 1\n'
           '  all_goals first | rfl | ring\n'
           '\n'
           'theorem b : HasDerivAt f (g x) x := by\n'
           '  convert h2 using 1\n'
           '  · rfl\n'
           '  · ring\n')
    out = O.core_rewrites(src)
    assert '  convert h1 using 1\n' in out and 'refine h1' not in out
    assert 'all_goals first | rfl | ring' in out
    assert 'refine h2.congr_deriv (Eq.symm ?_)\n  · ring\n' in out


def test_convert_ext_bullet_becomes_congr_of_eventuallyEq():
    # `convert h using 1` + `· ext x; <body>` + `· <deriv>` on a HasDerivAt goal: ours leaves instance-diamond
    # goals (`unfold kappa` fails in `x + x✝ = x + x✝`); the function bullet is a pointwise equality
    # (oaiq-091: EinsteinFour WeylEstimates00 kappa_first/second, Energy, Variance)
    src = ('theorem foo (v b : ℝ) :\n'
           '    HasDerivAt (fun x => kappa x b) (kappaV v b) v := by\n'
           '  have h := (hasDerivAt_id v).sub_const 1\n'
           '  convert h using 1\n'
           '  · ext x\n'
           '    unfold kappa\n'
           '    ring\n'
           '  · unfold kappaV\n'
           '    ring\n')
    out = O.core_rewrites(src)
    assert ('  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv (Eq.symm ?_)\n'
            '  · beta_reduce\n'
            '    unfold kappa\n'
            '    ring\n'
            '  · unfold kappaV\n') in out
    # an fderiv goal is left alone
    src2 = src.replace('HasDerivAt', 'HasFDerivAt')
    assert O.core_rewrites(src2) == src2


def test_congr_deriv_rules_read_the_conclusion_not_a_hypothesis():
    # a `HasDerivAt` hypothesis does not make a `Tendsto` conclusion a derivative goal: the ext rule turned
    # `convert hh using 1` on a `Tendsto` into `hh.congr_of_eventuallyEq …` (q136, CAT0Fillings
    # Calculus/Piecewise `scalarAverageDeriv_tendsto`)
    src = ('lemma foo {F : ℝ → ℝ} {D t : ℝ} (hd : HasDerivAt F D t)\n'
           '    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :\n'
           '    Tendsto (fun j => avg F (e j) t) atTop (𝓝 D) := by\n'
           '  have hh := foo\n'
           '  convert hh using 1\n'
           '  · funext j\n'
           '    exact heq j\n'
           '  · congr 1\n')
    assert O.core_rewrites(src) == src
    src2 = src.replace('    exact heq j\n', '    rfl\n')
    assert O.core_rewrites(src2) == src2
    # a `have` whose stated type is the derivative still counts
    src3 = ('lemma foo (hd : Tendsto e atTop (𝓝 0)) : True := by\n'
            '  have k : HasDerivAt f (g x) x := by\n'
            '    convert h using 1\n'
            '    · funext y\n'
            '      rfl\n'
            '    · ring\n'
            '  trivial\n')
    assert 'refine h.congr_deriv (Eq.symm ?_)' in O.core_rewrites(src3)


def test_congr_deriv_rules_keep_converts_orientation():
    # `convert h using 1` leaves the value goal as `goal' = h'`; `h.congr_deriv ?_` leaves `h' = goal'`, which
    # broke the kept bullet wherever it was not symmetric (`change A = B`, `rw` of the unfolded left side,
    # `exact foo.symm`: oaiq-090, oaiq-091 item 11, 4 sites). `Eq.symm ?_` puts the goal back as convert had it.
    src = ('theorem foo : HasDerivAt f (g x) x := by\n'
           '  convert h using 1\n'
           '  · rfl\n'
           '  · change g x = 1\n'
           '    simp\n')
    out = O.core_rewrites(src)
    assert '  refine h.congr_deriv (Eq.symm ?_)\n  · change g x = 1\n' in out
    src2 = ('theorem foo : HasDerivAt (fun x => k x) (g x) x := by\n'
            '  convert h using 1\n'
            '  · ext y\n'
            '    rfl\n'
            '  · exact hg.symm\n')
    out2 = O.core_rewrites(src2)
    assert '.congr_deriv (Eq.symm ?_)\n' in out2 and '  · exact hg.symm\n' in out2
    assert 'congr_deriv ?_' not in out + out2
    # a second pass leaves the output alone
    assert O.core_rewrites(out) == out and O.core_rewrites(out2) == out2


def test_compat_ite_lemmas_name_the_proposition_c():
    # OpenAI writes `ite_eq_right (c := d = 0) hd.ne'` (Lean core's binder is `c`): ours was `p`
    # (oaiq-080, Boltzmann SheetGain)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for n in ('ite_eq_left', 'ite_eq_right', 'dite_eq_left', 'dite_eq_right'):
        i = src.index('theorem ' + n)
        assert '{c : Prop}' in src[i:i + 120], n


def test_convert_using_one_ring_gets_an_inequality_fallback():
    # `convert h using 1 <;> ring` on a `≤` goal leaves `Real.instLE = Real.instPreorder.toLE` (ring_nf
    # "made no progress"); the fallback chains `le_of_eq` on both sides (oaiq-080: 4 sites)
    src = '  have hdiv := foo\n  convert hdiv using 1 <;> ring\n'
    out = O.core_rewrites(src)
    # the convert alternative closes the diamond itself: on a `<` goal the `le_of_eq` fallback cannot apply
    # (JointDickman RationalArcSeparation, q142)
    assert ('first | (convert hdiv using 1 <;> first | (with_reducible_and_instances rfl) | ring) | '
            'exact (le_of_eq (by ring)).trans (hdiv.trans (le_of_eq (by ring)))') in out
    out2 = O.core_rewrites('    convert neg_le_neg hD using 1 <;> ring\n')
    assert ('(convert neg_le_neg hD using 1 <;> first | (with_reducible_and_instances rfl) | ring) | '
            'exact (le_of_eq (by ring)).trans ((neg_le_neg hD).trans') in out2
    # idempotent
    assert O.core_rewrites(out) == out


def test_compat_has_lipschitz_comp_absolutely_continuous():
    # d13f23b's `hC.comp_absolutelyContinuousOnInterval maps hF` (Boltzmann, oaiq-080)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.LipschitzOnWith.comp_absolutelyContinuousOnInterval' in src


def test_compat_has_lipschitzwith_comp_absolutely_continuous():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.LipschitzWith.comp_absolutelyContinuousOnInterval' in src


def test_elpnorm_mono_loses_its_measurability_argument():
    # d13f23b: `eLpNorm_mono hf.aestronglyMeasurable hbound`; ours: `eLpNorm_mono hbound` (oaiq-080)
    out = O.core_rewrites('  exact (eLpNorm_mono hf.aestronglyMeasurable hbound).trans h\n'
                          '  apply eLpNorm_mono ((a.sub b)).aestronglyMeasurable\n'
                          '  exact eLpNorm_mono hbound\n'
                          '  apply eLpNorm_mono_ae (hfm n)\n'
                          '  apply eLpNorm_mono_ae ((ham n).mul (hfm n))\n')
    assert out == ('  exact (eLpNorm_mono hbound).trans h\n'
                   '  apply eLpNorm_mono\n'
                   '  exact eLpNorm_mono hbound\n'
                   '  apply eLpNorm_mono_ae\n'
                   '  apply eLpNorm_mono_ae\n')


# d13f23b's `List.sum_le_length_nsmul` is our `List.sum_le_card_nsmul` (oaiq-085, DirectedFeedback MachineProductField).

def test_list_sum_le_length_nsmul_renamed():
    src = "    have hs := List.sum_le_length_nsmul (l.map f) n h\n"
    assert O.core_rewrites(src) == "    have hs := List.sum_le_card_nsmul (l.map f) n h\n"
    keep = "exact List.sum_le_length_nsmul_foo\n"
    assert O.core_rewrites(keep) == keep


def test_convert_using_n_then_tactic_closes_instance_diamond_first():
    # `convert h using n; tac` / `<;> tac` leaves `Real.instLE = Real.instPreorder.toLE` as the first goal,
    # which field_simp / ring_nf / dsimp cannot see through; close it with reducible-instances rfl first
    # (oaiq-088: 8 sites in the Falconer all-dimensions port)
    pre = 'first | (with_reducible_and_instances rfl) | '
    out = O.core_rewrites('  have hh := foo\n  convert hh using 1 <;> field_simp\n')
    assert 'convert hh using 1 <;> ' + pre + '(field_simp)' in out
    out2 = O.core_rewrites("      convert hh' using 1; ring_nf\n")
    assert "convert hh' using 1 <;> " + pre + '(ring_nf)' in out2
    out3 = O.core_rewrites('    convert hh using 1 <;> dsimp [N] <;> push_cast <;> ring\n')
    assert 'convert hh using 1 <;> ' + pre + '(dsimp [N] <;> push_cast <;> ring)' in out3
    for o in (out, out2, out3):
        assert O.core_rewrites(o) == o


def test_temperate_growth_comp_and_sum_le_sum_of_injOn_go_to_their_compat_forms():
    # LipschitzHilbert (oaiq-090): our `Complex.hasTemperateGrowth_ofReal` is not a dot-notation head for `.comp`,
    # `Complex.hasTemperateGrowth_exp_mul_I` and `Finset.sum_le_sum_of_injOn` are missing
    src = ("  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)\n"
           "  apply Complex.hasTemperateGrowth_ofReal.comp\n"
           "    Finset.sum_le_sum_of_injOn (fun i : Fin N => p i) hleft\n")
    out = O.core_rewrites(src)
    assert ("exact Function.HasTemperateGrowth.comp (g := fun t : ℝ => Complex.exp (t * Complex.I)) "
            "OAI.hasTemperateGrowth_exp_mul_I (by fun_prop)\n") in out
    assert "apply Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal\n" not in out
    assert "apply Function.Complex.hasTemperateGrowth_ofReal.comp\n" in out
    assert "    OAI.sum_le_sum_of_injOn (fun i : Fin N => p i) hleft\n" in out
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    for n in ('hasTemperateGrowth_exp_mul_I', 'sum_le_sum_of_injOn'):
        assert re.search(r'^theorem %s\b' % n, block, re.M), n


def test_compat_has_compact_support_exists_bound_iteratedFDeriv():
    # Mathlib d13f23b's `HasCompactSupport.exists_bound_iteratedFDeriv`; ours has none (oaiq-088, OAIHecke)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.HasCompactSupport.exists_bound_iteratedFDeriv' in src


def test_smoothness_order_simp_gets_le_top_fallback():
    # `simp` no longer proves `(↑n : ℕ∞ω) ≤ ∞` (oaiq-088, Falconer all dimensions)
    src = ("  rw [iteratedFDeriv_comp hg hf (by simp)]\n"
           "  obtain ⟨U,hU,hx,hfU⟩ := hf.contDiffOn' (by simp : (k : ℕ∞ω) ≤ ∞) (by simp)\n"
           "    ((contDiff_const.mul hk).of_le (by simp)).contDiffAt\n"
           "  have h : 0 < x := by simp\n"
           "  have h2 : 0 < y := by simp\n"
           "  have h3 : 0 < z := by simp\n"
           "  have h4 : 0 < w := by simp\n"
           "  exact foo (by simp)\n")
    out = O.core_rewrites(src)
    fb = "first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top"
    assert "iteratedFDeriv_comp hg hf (by %s)]" % fb in out
    assert "contDiffOn' (by %s : (k : ℕ∞ω) ≤ ∞) (by %s)" % (fb, fb) in out
    assert "of_le (by %s)).contDiffAt" % fb in out
    assert "have h : 0 < x := by simp\n" in out and "exact foo (by simp)\n" in out
    out_show = O.core_rewrites("      (show (i : ℕ∞ω) ≤ ∞ by simp)\n    have hn := T.norm_iteratedFDeriv_comp_left h\n")
    assert "(show (i : ℕ∞ω) ≤ ∞ by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)" in out_show
    assert O.core_rewrites(out) == out


def test_compat_narrow_imports_cover_the_compat_lemmas():
    # Compat's AbsolutelyContinuousOnInterval, UnifIntegrable and FiniteMeasure lemmas failed to build on a
    # narrow Compat (oaiq-092)
    for m in ('Mathlib.MeasureTheory.Function.AbsolutelyContinuous', 'Mathlib.MeasureTheory.Function.UniformIntegrable',
              'Mathlib.MeasureTheory.Measure.FiniteMeasure'):
        assert m in O.COMPAT_NARROW_IMPORTS


def test_compat_narrow_imports_build_the_whole_compat_block():
    # the compat block (kernels, GNS, von Neumann algebras, Schwartz growth, Loewner order, ...) must build on the
    # narrow imports, which leave out CStarMatrix (oaiq-092: its HMul instance breaks `rw [Matrix.sum_mul]`)
    for m in ('Mathlib.Probability.Kernel.CondDistrib', 'Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal',
              'Mathlib.Analysis.VonNeumannAlgebra.Basic', 'Mathlib.Analysis.Distribution.SchwartzSpace.Basic',
              'Mathlib.Analysis.InnerProductSpace.Positive', 'Mathlib.Geometry.Manifold.IsManifold.Basic'):
        assert m in O.COMPAT_NARROW_IMPORTS


def test_smoothness_order_simp_keyword_on_a_earlier_line():
    # the smoothness keyword may sit up to three lines before the `(by simp)` (oaiq-088: 4 more sites)
    far = O.core_rewrites("  have := (hf.iteratedFDeriv_right\n    (hg x)\n    foo\n    (by simp)).continuous\n")
    assert "(by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuous" in far
    near = O.core_rewrites("  have := foo\n  bar\n  baz\n  qux\n  exact g (by simp)\n")
    assert "exact g (by simp)\n" in near
    typed = O.core_rewrites("  foo\n    (by simp : (k : ℕ∞ω) ≤ ∞)\n")
    assert "(by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)" in typed


def test_bool_eq_true_of_ne_false_renamed():
    # d13f23b's `Bool.eq_true_of_ne_false` is our Mathlib's `Bool.eq_true_of_not_eq_false` (same `{b} : ¬b = false →
    # b = true`; ours has only the root `eq_true_of_ne_false`): ContingencyTables oaiq-089, 7 sites
    out = O.core_rewrites("  apply Bool.eq_true_of_ne_false\n  exact (Bool.eq_true_of_ne_false h)\n  exact eq_true_of_ne_false h\n")
    assert out == ("  apply Bool.eq_true_of_not_eq_false\n  exact (Bool.eq_true_of_not_eq_false h)\n"
                   "  exact eq_true_of_ne_false h\n")
    assert O.core_rewrites(out) == out
    assert O.core_rewrites("  exact Bool.eq_true_of_ne_false'\n") == "  exact Bool.eq_true_of_ne_false'\n"


def test_demodule_makes_module_system_files_plain_header_and_body():
    # foreign packages written in Lean's module system (Gromov, oaiq-093: `public section`, `@[expose] public section`,
    # `public meta section`) and OpenAI's own module files (`public theorem`, `@[expose] public noncomputable section`)
    # become plain files, so no per-job strip script is needed; the header alone loses `module`/`public`/`meta`/`all`
    # (a doc comment line reading `module` stays), and `public meta import` is part of the header
    src = ('module\n\npublic import Mathlib.A\npublic meta import Mathlib.B\nimport all Mathlib.C\n\n'
           '/-! doc\nmodule\npublic import X\n-/\n\n@[expose] public section\n\n@[expose] public noncomputable section\n\n'
           'public meta section\n\n@[simp] public theorem t : True := trivial\n'
           '@[simp]\npublic noncomputable def f := 1\n  public def notAtLineStart := 1\nprivate def g := 1\n'
           'def publicity := 1\n\nend\n')
    out = O.demodule(src)
    assert out == ('\nimport Mathlib.A\nimport Mathlib.B\nimport Mathlib.C\n\n'
                   '/-! doc\nmodule\npublic import X\n-/\n\nsection\n\nnoncomputable section\n\n'
                   'meta section\n\n@[simp] theorem t : True := trivial\n'
                   '@[simp]\nnoncomputable def f := 1\n  def notAtLineStart := 1\nprivate def g := 1\n'
                   'def publicity := 1\n\nend\n')
    assert O.demodule(out) == out
    plain = 'import Mathlib\n\nnamespace OAI\n\ntheorem a : True := trivial\n\nend OAI\n'
    assert O.demodule(plain) == plain


def test_header_end_includes_public_meta_import():
    from p2mlib.leantext import header_end
    t = 'module\npublic meta import Mathlib.B\npublic import Mathlib.A\n\ndef a := 1\n'
    assert t[header_end(t):] == 'def a := 1\n'


def test_matrix_modules_prefer_the_matrix_product_default_instance():
    # oaiq-092 (ContinuumCoulomb QubitMediatorMatrix): with CStarMatrix imported (all of Mathlib, through Compat),
    # an `A * col 1` whose right factor's dimensions are still metavariables takes CStarMatrix's `@[default_instance]`
    # HMul (the later of two at priority 100; CStarMatrix unfolds to Matrix), and `rw [Matrix.sum_mul]` fails.
    # Each module that names `Matrix` raises Matrix's to 200 (global: `local` is refused), unless a module of the
    # port names CStarMatrix (the attribute reaches every importer, where it would steal CStarMatrix products).
    # Opt-in only (main session 2026-10-29): seen in one module of ~11,000 that name Matrix, and the global
    # attribute would ride along in every published bundle carved from them; a patch adds it where needed
    line = 'attribute [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid'
    srcs = {'OAI.A': ('A', 'import Mathlib.Data.Matrix.Mul\n\nopen Matrix\ntheorem a (A : Matrix (Fin 2) (Fin 2) ℕ) : '
                           'A * 1 = A := Matrix.mul_one A\n'),
            'OAI.B': ('B', 'import OAI.A\n-- import Mathlib.Data.Matrix.Mul\ntheorem b : LinearMap.toMatrix = LinearMap.toMatrix := rfl\n')}
    assert not any(line in t for t in O.module_texts(srcs, 'Solutions.X').values())
    files = O.module_texts(srcs, 'Solutions.X', matrix_default_instance=True)
    a = files['A.lean']
    assert a.count(line) == 1
    assert a.index('set_option linter.unreachableTactic false\n') < a.index(line) < a.index('open Matrix')
    assert line not in files['B.lean']
    srcs['OAI.C'] = ('C', 'import Mathlib\ndef c (A : CStarMatrix (Fin 2) (Fin 2) ℂ) := A\n')
    assert not any(line in t for t in O.module_texts(srcs, 'Solutions.X', matrix_default_instance=True).values())


# d13f23b's `List.TFAE.out i j` counts from 1 (`l[i - 1]?`, and refuses 0); ours counts from 0 (`l[i]?`).
# Every `.out N M` in openai/math is a TFAE (`Functor.exact_tfae`, `IsLocalRing.local_hom_TFAE`,
# `IsDiscreteValuationRing.TFAE`, ...), and earlier ports patched them one by one as list drift (oaiq-068).
# The port writes `.out (N-1) (M-1)`, which a second pass leaves alone (Tachikawa, oaiq-116).

def test_tfae_out_counts_from_zero():
    src = ("have h := ((Functor.exact_tfae (res φ)).out 2 4).mp (res_map_exact φ)\n"
           "exact ((IsDiscreteValuationRing.TFAE R hnf).out 5 1).mp hp\n"
           "apply (Functor.exact_tfae F).out 1 3 |>.mp\n"
           "exact (h.out 0 1).mp x\n")
    out = O.core_rewrites(src)
    assert "((Functor.exact_tfae (res φ)).out (2-1) (4-1)).mp" in out
    assert "(IsDiscreteValuationRing.TFAE R hnf).out (5-1) (1-1)).mp" in out
    assert "(Functor.exact_tfae F).out (1-1) (3-1) |>.mp" in out
    assert "(h.out 0 1).mp" in out                 # a 0 is already our indexing
    assert O.core_rewrites(out) == out
    # the RKHS rule (a changed list) still wins at its own site
    assert "(RKHS.posSemidef_tfae.out 2 0).mp" in O.core_rewrites("apply (RKHS.posSemidef_tfae.out 1 3).mpr\n")


def test_convert_wrapped_sequence_trailing_rfl_is_optional():
    # RandomMean (oaiq-117): OpenAI's `convert … using 1; simp only [l, hd]; rfl` — our `simp only` closes the
    # side goal by itself, and the trailing `rfl` failed with "No goals to be solved" (three sites)
    src = "  convert Emit.runs z [] [] cs using 1; simp only [List.nil_append,hd] ; rfl\n"
    out = O.core_rewrites(src)
    assert out == ("  convert Emit.runs z [] [] cs using 1 <;> first | (with_reducible_and_instances rfl) | "
                   "(simp only [List.nil_append,hd] ; try rfl)\n")
    # a lone `rfl` after convert is left alone, as before
    assert "using 1; rfl\n" in O.core_rewrites("  convert h using 1; rfl\n")


# ---------------------------------------------------------------- norm_num on Fin literals
# This Mathlib's `norm_num` runs no simprocs: it leaves `(1 : Fin 4) < 2`, `Fin.succ 2 = 3`, `(0 : Fin 7) ≠ 5`,
# `(190 : Fin 768) ∉ [..]` and `![..] 3` that `simp` decides (oaiq-081, oaiq-091 item 13, oaiq-092: ~250 hand
# patches, mostly `fin_cases … <;> norm_num [L]` -> `simp [L] <;> norm_num`). A terminal `norm_num` after
# `fin_cases`, or one whose list names a `Fin.` lemma, tries simp + norm_num/rfl/decide first (norm_num first
# hit the heartbeat limit on 144 goals), then norm_num alone, then norm_num again (its error if nothing closes it).

def _fin_wrap(args):
    return ('first | (simp%s; all_goals first | (norm_num%s; done) | rfl | decide) | (norm_num%s; done) | norm_num%s'
            % (args, args, args, args))


def test_fin_cases_norm_num_tries_simp():
    src = ('theorem t (i : Fin 6) : tbl i ≤ 7 := by\n'
           '  fin_cases i <;> norm_num [tbl]\n'
           '\n'
           'theorem u (i : Fin 4) (h : i ≠ 0) : (i : ℕ) ≠ 0 := by\n'
           '  · fin_cases i <;> fin_cases j <;> norm_num at h ⊢\n')
    out = O.core_rewrites(src)
    assert '  fin_cases i <;> (%s)\n' % _fin_wrap(' [tbl]') in out
    assert '  · fin_cases i <;> fin_cases j <;> (%s)\n' % _fin_wrap(' at h ⊢') in out
    assert O.core_rewrites(out) == out


def test_fin_norm_num_multiline_list_is_joined():
    src = ('theorem t (i : Fin 6) : tbl i ≤ 7 := by\n'
           '  fin_cases i <;> norm_num [tbl,\n'
           '      Matrix.cons_val]\n'
           'theorem u : True := trivial\n')
    out = O.core_rewrites(src)
    assert '  fin_cases i <;> (%s)\ntheorem u' % _fin_wrap(' [tbl, Matrix.cons_val]') in out
    # a comment inside the list: left alone
    src2 = src.replace('[tbl,\n', '[tbl, -- the table\n')
    assert O.core_rewrites(src2) == src2


def test_fin_norm_num_only_when_terminal():
    # more tactics follow at the same indentation: they may expect the goals norm_num leaves
    src = ('theorem t (i : Fin 6) : tbl i ≤ 7 := by\n'
           '  fin_cases i <;> norm_num [tbl]\n'
           '  all_goals linarith\n')
    assert O.core_rewrites(src) == src
    # the bullet's block ends at the next bullet: terminal
    src2 = ('theorem t : P ∧ Q := by\n'
            '  constructor\n'
            '  · norm_num [Fin.sum_univ_succ, f]\n'
            '  · fin_cases i <;> norm_num\n')
    out2 = O.core_rewrites(src2)
    assert '  · %s\n' % _fin_wrap(' [Fin.sum_univ_succ, f]') in out2
    assert '  · fin_cases i <;> (%s)\n' % _fin_wrap('') in out2
    # an inline `by` ending the line, and a `(by norm_num [Fin.…])` term
    src3 = ('theorem t : P := by\n'
            '  have h : Q := by fin_cases i <;> norm_num\n'
            '  exact foo h (by norm_num [Fin.sum_univ_three]) (by norm_num)\n')
    out3 = O.core_rewrites(src3)
    assert '  have h : Q := by fin_cases i <;> (%s)\n' % _fin_wrap('') in out3
    assert '(by %s) (by norm_num)\n' % _fin_wrap(' [Fin.sum_univ_three]') in out3
    assert O.core_rewrites(out3) == out3


def test_fin_norm_num_leaves_other_norm_num_alone():
    src = ('theorem t : P := by\n'
           '  fin_cases i <;> norm_num only [tbl]\n'
           '  fin_cases i <;> norm_num [tbl] <;> ring\n'
           '  norm_num [foo, bar]\n'
           '  exact (by norm_num)\n'
           '  fin_cases i <;> norm_num1\n')
    assert O.core_rewrites(src) == src


def test_fin_norm_num_chain_continued_on_next_line():
    # `fin_cases i <;> fin_cases j <;>` / `  norm_num [L]` (359 sites in openai/math); a three-line chain too
    src = ('theorem t : P := by\n'
           '  fin_cases i <;> fin_cases j <;>\n'
           '    norm_num [e, Matrix.mul_apply]\n'
           '\n'
           'theorem u : P := by\n'
           '  fin_cases g <;> cases b <;>\n'
           '    norm_num [beta] at hne <;>\n'
           '    norm_num [beta] at *\n'
           '  done\n'
           'theorem v : P := by\n'
           '  fin_cases g <;> cases b <;>\n'
           '    norm_num [beta]\n'
           '  linarith\n')
    out = O.core_rewrites(src)
    assert '  fin_cases i <;> fin_cases j <;>\n    (%s)\n' % _fin_wrap(' [e, Matrix.mul_apply]') in out
    # u: the chain's block continues (`done` at the chain's column): not terminal; v likewise
    assert '    norm_num [beta] at *\n  done\n' in out
    assert '    norm_num [beta]\n  linarith\n' in out
    src2 = src.replace('  done\n', '')
    out2 = O.core_rewrites(src2)
    assert '    norm_num [beta] at hne <;>\n    (%s)\ntheorem v' % _fin_wrap(' [beta] at *') in out2
    assert O.core_rewrites(out2) == out2



# A bare alias use under `open Finset` is rewritten to the full name: our Mathlib also has
# `Filter.prod_le_prod`, so a bare `prod_le_prod` under `open Filter Finset` is "ambiguous term"
# (JointDickman DeletedPrimeFactors and about twenty more sites, q142).

def test_bare_alias_use_becomes_the_full_name():
    rw = {'Finset.prod_le_prod₀': 'Finset.prod_le_prod'}
    src = 'open Filter Finset\n\n  apply prod_le_prod₀\n  exact prod_le_prod₀ (fun i _ => h i) h\'\n'
    out = O.apply_rewrites(src, rw)
    assert '  apply Finset.prod_le_prod\n' in out and 'exact Finset.prod_le_prod (fun i' in out
    assert O.apply_rewrites(out, rw) == out


# d13f23b's `EuclideanDomain.instIsPrincipalIdealRing` is our `EuclideanDomain.to_principal_ideal_domain`, and
# d13f23b's `integral_comp_log_Ioi_zero` (∫ x in Ioi 0, x⁻¹ • g (log x) = ∫ y, g y) is missing here
# (JointDickman Jacobsthal PrimitiveResultant and MellinSieveProfile, q142; CubicMoment uses the second too).

def test_euclidean_pid_instance_rename_and_integral_comp_log_Ioi_zero_compat():
    src = "    exact EuclideanDomain.instIsPrincipalIdealRing\n  rw [MeasureTheory.integral_comp_log_Ioi_zero g]\n"
    out = O.core_rewrites(src)
    assert "    exact EuclideanDomain.to_principal_ideal_domain\n" in out
    assert "  rw [OAI.integral_comp_log_Ioi_zero g]\n" in out
    assert O.core_rewrites(out) == out
    block, _ = O.compat_block(open(O_COMPAT, encoding='utf-8').read())
    assert re.search(r'^theorem integral_comp_log_Ioi_zero\b', block, re.M)


# Every `convert … using n <;> ring`, not only a one-line statement at the start of a line, gets the
# instance-diamond rfl before `ring` (JointDickman WeightedRationalKernel: the term spans two lines; others
# sit after `by` or `gcongr;`, q142). d13f23b's `Filter.EventuallyEqSet.inter` / `union` / `compl` / `diff`
# are our `Filter.EventuallyEq.*` (JointDickman ArcWindowUnfolding, IrrationalRotation).

def test_every_convert_ring_closes_diamonds_and_eventually_eq_set_renames():
    src = ("    convert mul_le_mul_of_nonneg_left hfloor\n      (show 0 ≤ c by positivity) using 1 <;> ring\n"
           "      _ ≤ _ := by convert hmul using 1 <;> ring\n"
           "  rw [setIntegral_congr_set (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl h)]\n")
    out = O.core_rewrites(src)
    assert "(show 0 ≤ c by positivity) using 1 <;> first | (with_reducible_and_instances rfl) | ring\n" in out
    assert "_ ≤ _ := by convert hmul using 1 <;> first | (with_reducible_and_instances rfl) | ring\n" in out
    assert "(Filter.EventuallyEq.inter Filter.EventuallyEq.rfl h)" in out
    assert O.core_rewrites(out) == out


# `convert h using 1; ring` after `by` (a calc step `_ ≤ _ := by convert h using 1; ring`) gets the same
# diamond-safe form as one at the start of a line (JointDickman GraphEdgeMajorant, q142; 38 such sites in
# openai/math).

def test_by_convert_semicolon_ring_becomes_first_rfl_ring():
    src = "    _ ≤ _ := by convert hCAB using 1; ring\n"
    out = O.core_rewrites(src)
    assert "    _ ≤ _ := by convert hCAB using 1 <;> first | rfl | ring\n" in out
    assert O.core_rewrites(out) == out


# ... and where the convert spans lines, the `using n; ring` on its last line (TwoPointCorrelations
# ModFiveSmoothedDecay, q142: two sites)

def test_multiline_convert_semicolon_ring_becomes_first_rfl_ring():
    src = ("      convert mul_le_mul_of_nonneg_left hHsq\n"
           "        (by positivity : 0 ≤ 4 * Real.pi * C) using 1; ring\n"
           "      convert foo hHsq (by positivity : 0 ≤ 4 * C)\n        using 1; ring\n"
           "  simp only [foo] at h\n  exact bar using 1; ring\n")
    out = O.core_rewrites(src)
    assert "(by positivity : 0 ≤ 4 * Real.pi * C) using 1 <;> first | rfl | ring\n" in out
    assert "        using 1 <;> first | rfl | ring\n" in out
    assert "  exact bar using 1; ring\n" in out   # no convert above: left alone
    assert O.core_rewrites(out) == out


# `convert h using 1 <;> tac` after `by` (a `have … := by convert …` on one line) gets the same
# diamond-first form as one at the start of a line (JointDickman CountingRamp, q142)

def test_by_convert_chain_closes_the_diamond_first():
    src = "          (T : ℝ)*((candidateLow e : ℝ)*(N+1)) := by convert h using 1 <;> push_cast <;> ring\n"
    out = O.core_rewrites(src)
    assert (":= by convert h using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)\n"
            in out), out
    assert O.core_rewrites(out) == out
    # inside a bracket the tactic ends before the closing `)`/`]`: left alone (Erdos970 MellinCalculus)
    src2 = "      (by convert (preTransparency := .instances) int_F using 1; simp only [f', F, f]; field_simp)]\n"
    assert O.core_rewrites(src2) == src2


def test_convert_tactic_whose_bracket_continues_on_the_next_line():
    # PolycyclicRecognition FilteredNilpotentPerturbation (q145): the simp list opened after `using 1;` closes
    # on the next line; the rule cut it at the line's end and left `(simp only [a, b,)` and a stray line
    src = ("      convert hh using 1; simp only [pow_succ', Module.End.mul_apply,\n"
           "        LinearMap.sub_apply, map_sub]; abel\n"
           "  obtain ⟨m, hm⟩ := hbn\n")
    out = O.core_rewrites(src)
    assert ("      convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (simp only [pow_succ', "
            "Module.End.mul_apply, LinearMap.sub_apply, map_sub]; abel)\n  obtain ⟨m, hm⟩ := hbn\n") in out, out
    assert O.core_rewrites(out) == out


def test_compat_has_average_add_sub_const_mul_and_homeomorph_lpc():
    # d13f23b's `MeasureTheory.average_add`, `average_sub`, `average_const_mul` and
    # `Homeomorph.locallyPathConnectedSpace`, missing in 0df444a (CircleDomains, q146)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert '_root_.MeasureTheory.average_add' in src and '⨍ a, (f + g) a ∂μ' in src
    assert '_root_.MeasureTheory.average_sub' in src and '⨍ a, (f - g) a ∂μ' in src
    assert '_root_.MeasureTheory.average_const_mul' in src
    assert '_root_.Homeomorph.locallyPathConnectedSpace' in src


def test_subgroup_map_top_in_rewrite_lists():
    # d13f23b's `Subgroup.map_top f : (⊤ : Subgroup G).map f = f.range` is `(range_eq_map f).symm`; ours has no
    # `Subgroup.map_top`. Inside rw/simp lists it becomes `← MonoidHom.range_eq_map` (a `←` use the unreversed
    # lemma); term uses are left alone (PolycyclicRecognition q145: 15 sites, all in lists)
    src = ("      | zero => simp only [derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype,\n"
           "          foo]\n"
           "  rw [← Subgroup.map_top f, bar] at h\n"
           "  rw [AddSubgroup.map_top]\n"
           "  simpa [Subgroup.map_top] using h\n"
           "  nth_rw 2 [Subgroup.map_top]\n"
           "  exact (Subgroup.map_top f).trans h\n"
           "  rw [Subgroup.map_top_of_surjective f hf]\n")
    out = O.core_rewrites(src)
    assert out == (
        "      | zero => simp only [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype,\n"
        "          foo]\n"
        "  rw [MonoidHom.range_eq_map f, bar] at h\n"
        "  rw [← AddMonoidHom.range_eq_map]\n"
        "  simpa [← MonoidHom.range_eq_map] using h\n"
        "  nth_rw 2 [← MonoidHom.range_eq_map]\n"
        "  exact (Subgroup.map_top f).trans h\n"
        "  rw [Subgroup.map_top_of_surjective f hf]\n"), out
    assert O.core_rewrites(out) == out


def test_eventually_empty_or_univ_unprimed_and_mfderiv_abuse_renamed():
    # d13f23b's `Filter.eventuallyEmptyOrUniv_iff` is our `Filter.eventuallyConst_set` (same `(∀ᶠ x in l, x ∈ s) ∨
    # (∀ᶠ x in l, x ∉ s)`); `HasMFDerivAt.congr_of_eventuallyEq_abuse` is our `HasMFDerivAt.congr_of_eventuallyEq`
    # (d13f23b's unsuffixed one inserts `tangentSpaceCast`) (PolycyclicRecognition q145)
    src = ("  · exact eventuallyEmptyOrUniv_iff.2 (Or.inr h)\n"
           "  apply Filter.eventuallyEmptyOrUniv_iff.mp\n"
           "  rw [eventuallyEmptyOrUniv_iff']\n"
           "  exact eventuallyEmptyOrUniv_preimage\n"
           "    exact hh'.congr_of_eventuallyEq_abuse heq.symm\n"
           "  apply HasMFDerivAt.congr_of_eventuallyEq_abuse (f := γ 1)\n")
    assert O.core_rewrites(src) == (
        "  · exact eventuallyConst_set.2 (Or.inr h)\n"
        "  apply Filter.eventuallyConst_set.mp\n"
        "  rw [eventuallyConst_set']\n"
        "  exact eventuallyEmptyOrUniv_preimage\n"
        "    exact hh'.congr_of_eventuallyEq heq.symm\n"
        "  apply HasMFDerivAt.congr_of_eventuallyEq (f := γ 1)\n")


def test_additive_combination_becomes_linear_combination_with_abel():
    # the vendored PrimeNumberTheoremAnd `additive_combination` is an `elab` tactic the platform refuses; its default
    # form is `linear_combination` with its normalizer `(try simp only [smul_add, smul_sub]); abel` (JointDickman
    # q142, as the Erdos970 copy of the same lemma has it). Forms with `(norm := …)`/`(exp := …)`, the tactic's own
    # definition and comments are left alone
    lc = 'linear_combination (norm := ((try simp only [smul_add, smul_sub]); abel))'
    src = ("  additive_combination h₁ + h₂ + h₃\n"
           "  · additive_combination 2 • h\n"
           "  have : a = b := by additive_combination h\n"
           "  all_goals additive_combination\n")
    assert O.core_rewrites(src) == (
        "  %s h₁ + h₂ + h₃\n"
        "  · %s 2 • h\n"
        "  have : a = b := by %s h\n"
        "  all_goals %s\n") % (lc, lc, lc, lc)
    keep = ("  additive_combination (norm := skip) 2 • h1\n"
            "  additive_combination (exp := 2) h\n"
            "  additive_combination2 h\n"
            "  -- additive_combination h\n"
            "/-- Example:\n  additive_combination h1 - h2\n-/\n"
            'syntax (name := AdditiveCombination) "additive_combination"\n'
            "  | `(tactic| additive_combination%$tk $[(norm := $tac)]? $(e)?) =>\n")
    assert O.core_rewrites(keep) == keep


def test_compat_has_more_d13f23b_lemmas_from_circle_domains():
    # d13f23b names missing in 0df444a (CircleDomains, q146)
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for n in ('MeasureTheory.average_nonneg_of_ae', 'MeasureTheory.average_nonneg', 'Set.Finite.isClosed_sUnion',
              'Finset.frontier_biUnion_subset', 'Set.Finite.frontier_biUnion_subset',
              'MeasureTheory.Measure.prod_apply₀'):
        assert 'theorem _root_.%s ' % n in src, n


def test_compat_has_congr_sdiff_and_contdiff_bump_from_circle_domains():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for n in ('AbsolutelyContinuousOnInterval.congr', 'Set.subset_image_sdiff',
              'exists_contDiff_support_eq_eq_one_iff'):
        assert 'theorem _root_.%s ' % n in src, n


def test_compat_narrow_imports_include_one_dim_change_of_variables():
    # Compat's integral_comp_log_Ioi_zero uses integral_image_eq_integral_abs_deriv_smul, which only
    # Mathlib.MeasureTheory.Function.JacobianOneDim provides; a narrow Compat failed to build (q222)
    assert 'Mathlib.MeasureTheory.Function.JacobianOneDim' in O.COMPAT_NARROW_IMPORTS


# d13f23b's `OrderHom.ofClass f` is `OrderHomClass.toOrderHom f` in our Mathlib
# (ArtinGroups Salvetti cover, q225).

def test_order_hom_of_class_is_order_hom_class_to_order_hom():
    out = O.core_rewrites("(weightMap (OrderHom.ofClass (insertOldIso A v hv)) a)\n")
    assert "OrderHomClass.toOrderHom (insertOldIso A v hv)" in out
    assert "ofClass" not in out
    assert O.core_rewrites("MyOrderHom.ofClass f", None) == "MyOrderHom.ofClass f"


# d13f23b's `Set.orderIsoOfEq s t h` is `OrderIso.setCongr s t h` in our Mathlib (q225).

def test_set_order_iso_of_eq_is_order_iso_set_congr():
    out = O.core_rewrites("(Set.orderIsoOfEq _ _ (congrArg Set.Iic h))\n")
    assert "(OrderIso.setCongr _ _ (congrArg Set.Iic h))" in out
    assert "orderIsoOfEq" not in out


# d13f23b's `attribute [-instance]` lines name `TopologicalSpace.IsCompletelyMetrizableSpace.instMetrizableSpace`
# (ours: `TopologicalSpace.IsCompletelyMetrizableSpace.MetrizableSpace`) and `IsUniformAddGroup.isTopologicalAddGroup`
# (gone; the Left/Right variants remain) (CoarseAssembly, q229).

def test_hidden_instance_names_follow_mathlib_drift():
    src = ("attribute [-instance] IsUniformAddGroup.isTopologicalAddGroup\n"
           "  IsLeftUniformAddGroup.toIsTopologicalAddGroup\n"
           "attribute [-instance] TopologicalSpace.IsCompletelyMetrizableSpace.instMetrizableSpace\n")
    out = O.core_rewrites(src)
    assert "IsUniformAddGroup.isTopologicalAddGroup" not in out
    assert "instMetrizableSpace" not in out
    assert "attribute [-instance] TopologicalSpace.IsCompletelyMetrizableSpace.MetrizableSpace" in out
    assert out.count("IsLeftUniformAddGroup.toIsTopologicalAddGroup") == 1
    assert out.startswith("attribute [-instance] IsLeftUniformAddGroup")


def test_convert_tail_trailing_comma_stays_outside_the_wrapper():
    # q238 KMedianRecovery LengthHeight: `⟨by convert h using 1; simp; omega,\n by …⟩` put the separating comma
    # inside the wrapper parentheses ("unexpected token ','; expected ')'")
    src = "  exact ⟨by convert hb using 1; simp [f]; omega,\n    by convert hc using 1; simp [f]; omega⟩\n"
    out = O.core_rewrites(src)
    assert "omega,)" not in out
    assert "(simp [f]; omega),\n" in out


def test_convert_chain_continued_over_several_lines_stays_one_tactic():
    # q241 (MatrixSigning ConditionalRoutine, RowDotCounter): `<;>` at the end of three consecutive lines
    # left the wrapped chain cut after the first continuation line (`…<;>)`, "unexpected token ')'")
    src = ("  convert h using 1 <;> (try rfl) <;> funext j <;>\n"
           "    simp only [a,b] <;>\n"
           "    dsimp [s] <;>\n"
           "    simp_all\n")
    out = O.core_rewrites(src)
    assert out == ("  convert h using 1 <;> first | (with_reducible_and_instances rfl) | "
                   "((try rfl) <;> funext j <;> simp only [a,b] <;> dsimp [s] <;> simp_all)\n")


def test_convert_chain_with_bracket_opening_on_a_continuation_line_is_joined():
    # q241 (MatrixSigning FramedMapRoutine, DenseInputMachine): the first line ends in `<;>` with no bracket
    # open; the `simp only [a,\n b]` bracket opens and closes on the next lines
    src = ("  convert h using 1 <;> (try rfl) <;> funext j <;>\n"
           "    simp only [a,b,c,\n"
           "      d,e] <;>\n"
           "    split_ifs <;> simp_all\n")
    out = O.core_rewrites(src)
    assert out == ("  convert h using 1 <;> first | (with_reducible_and_instances rfl) | "
                   "((try rfl) <;> funext j <;> simp only [a,b,c, d,e] <;> split_ifs <;> simp_all)\n")


def test_foreign_modules_open_the_compat_namespace():
    # q244 (ClassFieldTheory): a foreign-package module is not inside `namespace OAI`, so the compat
    # lemmas (`ite_eq_left`, ...) were unknown there; it gets `open OAI` after the imports
    srcs = {'OAI.A': ('A', 'import Mathlib\n\ntheorem a : True := trivial\n'),
            'Foreign.B': ('B', 'import Mathlib\n\ntheorem b : True := trivial\n')}
    files = O.module_texts(srcs, 'Solutions.X')
    assert '\nopen OAI\n' in files['B.lean'] and 'open OAI' not in files['A.lean']
    assert 'open OAI' not in O.module_texts(srcs, 'Solutions.X', compat_ns=None)['B.lean']


def test_compat_has_is_invertible_eventually_nhds():
    # d13f23b's `ContinuousLinearMap.IsInvertible.eventually_nhds` (openness of the invertible
    # operators; SurfaceImmersion primitives, q249): ours has only `ContinuousLinearEquiv.nhds`
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.ContinuousLinearMap.IsInvertible.eventually_nhds ' in src


# d13f23b's `MDifferentiableAt.mfderiv_abuse` is `MDifferentiableAt.mfderiv` in our Mathlib
# (CKS q227, SurfaceImmersion q249).

def test_mfderiv_abuse_is_mfderiv():
    out = O.core_rewrites("simpa using hd.mfderiv_abuse\n    ((hF p).mdifferentiableAt (by simp)).mfderiv_abuse\n")
    assert "hd.mfderiv\n" in out and "(by simp)).mfderiv\n" in out
    assert "mfderiv_abuse" not in out
    assert O.core_rewrites("my_mfderiv_abuse x", None) == "my_mfderiv_abuse x"


# d13f23b has `Int.IsFundamentalDiscr` (+ `isFundamentalDiscr_iff_squarefree`, `_four_mul`, `.emod_four_eq_zero_or_one`),
# `Int.sq_emod_four`, `Int.squarefree_iff_prime_sq_not_dvd` and `logDeriv_fun_comp`; ours has none (q247 Jacobsthal Siegel).

def test_compat_has_int_fundamental_discr_and_friends():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for needle in ('def _root_.Int.IsFundamentalDiscr', 'theorem _root_.Int.isFundamentalDiscr_iff_squarefree',
                   'theorem _root_.Int.isFundamentalDiscr_four_mul',
                   'theorem _root_.Int.IsFundamentalDiscr.emod_four_eq_zero_or_one',
                   'theorem _root_.Int.sq_emod_four', 'theorem _root_.Int.squarefree_iff_prime_sq_not_dvd',
                   'theorem _root_.logDeriv_fun_comp'):
        assert needle in src, needle


# d13f23b has `PositiveLinearMap.norm_map_star_mul_le` (Cauchy-Schwarz with square roots, for non-unital C*-algebras)
# and `IsUnital.toCStarAlgebra`; ours has neither (weak infiniteness q246: Nuclearity_PositiveFunctional*,
# Nuclearity_Unital*).

def test_compat_has_norm_map_star_mul_le_and_isunital_tocstaralgebra():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.PositiveLinearMap.norm_map_star_mul_le ' in src
    assert 'noncomputable def IsUnital.toCStarAlgebra' in src


# q251 (InvariantIsing): d13f23b has `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean); ours has
# none, so `Measure (Orthogonal N)` does not elaborate. The compat block supplies it under an explicit name (the platform's
# Def_InvariantIsing bundle declares an anonymous copy; a same-named one would clash). The compat `Int.squarefree_iff_prime_sq_not_dvd`
# needs `Nat.squarefree_iff_prime_squarefree`, so the narrow Compat must import `Mathlib.Data.Nat.Squarefree`.

def test_compat_has_matrix_measurable_space_instance():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'instance _root_.Matrix.compatMeasurableSpace' in src


def test_narrow_compat_imports_cover_the_squarefree_shim():
    assert 'Mathlib.Data.Nat.Squarefree' in O.COMPAT_NARROW_IMPORTS


def test_compat_has_rnderiv_compprod_right_charfun_and_haslaw_lemmas():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for needle in ('theorem _root_.ProbabilityTheory.rnDeriv_measure_compProd_right',
                   'theorem _root_.ProbabilityTheory.charFun_map_eq_charFun_map_inner_one',
                   'theorem _root_.ProbabilityTheory.HasLaw.memLp ', 'theorem _root_.ProbabilityTheory.HasLaw.memLp_comp ',
                   'theorem _root_.ProbabilityTheory.HasLaw.integrable_comp '):
        assert needle in src, needle


# q258 (InvariantIsing): d13f23b's Matrix measurable API beyond the bare instance (BorelSpace, eval/of_eval, measurable_iff)
# and `CFC.measurable_sqrt`; without them `Measure (Orthogonal N)` has no `MeasurableMul` and the Gram/cavity modules fail.

def test_compat_has_matrix_borel_and_cfc_measurable_sqrt():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for needle in ('instance _root_.Matrix.compatBorelSpace', 'lemma _root_.Measurable.eval_matrix',
                   'lemma _root_.Measurable.of_eval_matrix', 'protected lemma _root_.Matrix.measurable_iff',
                   'lemma _root_.CFC.measurable_sqrt'):
        assert needle in src, needle


def test_compat_has_matrix_order_closed_topology():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'instance _root_.Matrix.compatOrderClosedTopology' in src


def test_compat_has_tendstoindistribution_iff_and_measurable_multivariategaussian():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    for needle in ('theorem _root_.MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto',
                   'theorem _root_.ProbabilityTheory.measurable_multivariateGaussian'):
        assert needle in src, needle


def test_compat_has_haslaw_map():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'theorem _root_.ProbabilityTheory.hasLaw_map' in src


def test_compat_has_probabilitymeasure_mapae():
    import os
    src = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean',
                            'compat_4_34.lean')).read()
    assert 'ProbabilityMeasure.mapAE ' in src and 'ProbabilityMeasure.mapAE_eq' in src


def test_apply_natcast_le_one_drops_old_explicit_arguments():
    # q244/q359 (ClassFieldTheory on Mathlib 5ed2965): `IsNonarchimedean.apply_natCast_le_one` took `f 0 = 0`-style and
    # `f 1 = 1` arguments; ours takes only the nonarchimedean hypothesis (n implicit). Six sites in two batches.
    src = ("example := ⟨1, fun n => h.apply_natCast_le_one (by simp) (by simp)⟩\n"
           "example :=\n  (hvFna.apply_natCast_le_one\n    (map_zero_le vF 1) (map_one vF))\n"
           "example := IsNonarchimedean.apply_natCast_le_one hvK (by simp) (by simp)\n"
           "example := h.apply_natCast_le_one\n"
           "example := (h.apply_natCast_le_one : vF 3 ≤ 1)\n")
    out = O.core_rewrites(src)
    assert "fun n => h.apply_natCast_le_one⟩\n" in out
    assert "  (hvFna.apply_natCast_le_one)\n" in out
    assert "example := IsNonarchimedean.apply_natCast_le_one hvK\n" in out
    assert "example := h.apply_natCast_le_one\n" in out
    assert "example := (h.apply_natCast_le_one : vF 3 ≤ 1)\n" in out
    assert O.core_rewrites(out) == out


def test_narrow_compat_imports_cover_the_kernel_haslaw_and_gaussian_shims():
    # q527 (L = RL = BPL): with these missing, the narrow Compat failed on `Kernel.rnDeriv`, `charFun`, `HasLaw`,
    # `TendstoInDistribution` and `multivariateGaussian`
    for m in ('Probability.Kernel.RadonNikodym', 'MeasureTheory.Measure.CharacteristicFunction.Basic',
              'Probability.HasLaw', 'Probability.Kernel.CompProdEqIff',
              'Probability.Kernel.Composition.AbsolutelyContinuous', 'MeasureTheory.Function.ConvergenceInDistribution',
              'Probability.Distributions.Gaussian.Multivariate', 'MeasureTheory.Measure.LevyConvergence',
              'MeasureTheory.Measure.ProbabilityMeasure'):
        assert 'Mathlib.' + m in O.COMPAT_NARROW_IMPORTS, m


def test_open_private_from_names_the_ported_module():
    """q564: `open private x from OAI.A` is a module reference; it follows the import rewrite."""
    src = {'OAI.A': ('A', 'import Mathlib\n\nnamespace OAI\nprivate def x := 1\nend OAI\n'),
           'OAI.B': ('B', 'import OAI.A\n\nnamespace OAI\nopen private x from OAI.A\ntheorem t : x = 1 := rfl\nend OAI\n')}
    out = O.module_texts(src, 'Solutions.Q')
    b = out['B.lean'] if 'B.lean' in out else out['B']
    assert 'open private x from Solutions.Q.A' in b


def test_demodule_drops_module_line_with_comment():
    assert 'module' not in O.demodule('module -- shake: keep-all\n\nimport Mathlib.Init\n\ndef x := 1\n')


def test_same_named_local_macros_keep_their_own_bodies():
    """q564: four modules each define `local macro "unary_step"`; every use gets its own module's body."""
    def src(body, use):
        return ('import Mathlib\n\nnamespace OAI\n\nlocal macro "unary_step" : tactic => `(tactic| %s)\n\n'
                'theorem t : True := by\n  unary_step\n%s\nend OAI\n' % (body, use))
    s = {'OAI.A': ('A', src('trivial', '')), 'OAI.B': ('B', src('exact True.intro', ''))}
    out = O.inline_module_macros(s)
    assert 'trivial' in out['OAI.A'][1] and 'True.intro' not in out['OAI.A'][1]
    assert 'True.intro' in out['OAI.B'][1] and 'trivial' not in out['OAI.B'][1]


def test_open_private_from_on_a_continuation_line():
    src = {'OAI.A': ('A', 'import Mathlib\n\nnamespace OAI\nprivate def x := 1\nend OAI\n'),
           'OAI.B': ('B', 'import OAI.A\n\nnamespace OAI\nopen private x y\n  from OAI.A\ntheorem t : x = 1 := rfl\nend OAI\n')}
    out = O.module_texts(src, 'Solutions.Q')
    assert 'from Solutions.Q.A' in (out.get('B.lean') or out['B'])


def test_a_narrow_port_gets_a_narrow_stdsimplex_shim():
    """q888 (2026-12-23): the shim's `import Mathlib` reached the bottom bundle, and through it 93 generated files."""
    src = {'OAI.A': ('OAI/A.lean', 'import Mathlib.Logic.Basic\n\ndef f (x : Convexity.StdSimplex ℝ (Fin 2)) := x\n')}
    whole = O.module_files(src, 'Solutions.G', (), '')['StdSimplexCompat.lean']
    narrow = O.module_files(src, 'Solutions.G', (), '', compat_imports=O.COMPAT_NARROW_IMPORTS)['StdSimplexCompat.lean']
    assert whole == O.stdsimplex_shim() and whole.startswith('import Mathlib\n')
    assert 'import Mathlib\n' not in narrow and 'import Mathlib.Geometry.Convex.ConvexSpace.Defs\n' in narrow
    assert narrow.split('\n\n', 1)[1] == whole.split('\n\n', 1)[1]


def test_a_big_port_is_rewritten_in_parallel_and_kept(monkeypatch, tmp_path):
    # family 386, 657 MB: 10 minutes of rewriting, twice for every patch round
    srcs = {'OAI.A': ('A', 'import Mathlib\nlemma a : f = g := by norm_num\n'),
            'OAI.B': ('B', 'import OAI.A\ndef x := OAI.A.b._proof_1\n')}
    plain, p0, n0 = O.module_texts(srcs, 'Solutions.X', pre=(p0 := {}), notes=(n0 := {}), aux='on'), p0, n0
    monkeypatch.setenv('HOME', str(tmp_path))
    monkeypatch.setattr(O, 'BIG_PORT', 1)
    p1, n1 = {}, {}
    assert O.module_texts(srcs, 'Solutions.X', pre=p1, notes=n1, aux='on') == plain and (p1, n1) == (p0, n0)
    monkeypatch.setattr(O, '_module_texts', None)                               # the second call reads the kept result
    p2, n2 = {}, {}
    assert O.module_texts(srcs, 'Solutions.X', pre=p2, notes=n2, aux='on') == plain and (p2, n2) == (p0, n0)
    with pytest.raises(TypeError):
        O.module_texts(srcs, 'Solutions.Y', aux='on')                           # other arguments: not that one
