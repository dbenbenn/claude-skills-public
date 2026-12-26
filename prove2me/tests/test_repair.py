"""p2mlib.repair: cutting a context command Lean rejects from a carved file."""
from p2mlib import repair as R

FILE = '''import Mathlib

section
namespace OAI

variable {m : ℕ} (J : Fin m → Type*)
  [∀ j, Fintype (J j)]

local notation "G" => EnlargedKernel m J

open Foo Bar

/-- A definition. -/
def keep (n : ℕ) : ℕ :=
  n + 1

theorem keep_eq : keep 0 = 1 := by
  rfl

end OAI
end
'''


def err(line, col=0, msg='error: boom'):
    return 'Def_X.lean:%d:%d: %s' % (line, col, msg)


def test_errors_are_read_from_compiler_output():
    out = ('Def_X.lean:9:31: error: Unknown identifier `m` at quotation precheck\n'
           'Def_X.lean:9:31: warning: unused\nnoise\n/abs/Def_X.lean:14:2: error(lean.x): bad\n')
    assert R.error_lines(out) == [9, 14]


def test_a_failing_local_notation_is_cut():
    new, cut = R.repair(FILE, [err(9, 31)])
    assert 'local notation "G"' not in new and cut == ['local notation "G" => EnlargedKernel m J']
    assert 'def keep' in new and 'variable {m : ℕ}' in new


def test_a_group_on_a_continuation_line_is_cut_alone():
    new, cut = R.repair(FILE, [err(7, 4)])                    # the continuation line
    assert cut == ['[∀ j, Fintype (J j)]']
    assert 'variable {m : ℕ} (J : Fin m → Type*)\n\nlocal notation' in new


def test_an_error_inside_a_declaration_is_not_repaired():
    assert R.repair(FILE, [err(15, 2)]) is None               # in `def keep`'s body
    assert R.repair(FILE, [err(9, 1), err(18, 2)]) is None    # any genuine error: no repair at all


def test_scoped_notation_is_never_cut():
    f = FILE.replace('local notation "G"', 'scoped[S] notation "G"')
    assert R.repair(f, [err(9, 3)]) is None


def test_open_include_omit_and_local_attributes_are_context():
    for cmd in ('open Foo Bar', 'include hx', 'omit hx', 'attribute [local instance] foo',
                'open scoped Foo', 'local notation3 "X" => y'):
        f = FILE.replace('open Foo Bar', cmd)
        new, cut = R.repair(f, [err(11, 1)])
        assert cut == [cmd] and cmd not in new


def test_recorded_cuts_reapply_only_where_their_text_still_is():
    cuts = ['local notation "G" => EnlargedKernel m J', 'variable (gone : ℕ)']
    new, applied, stale = R.apply_cuts(FILE, cuts)
    assert 'local notation "G"' not in new
    assert applied == [cuts[0]] and stale == [cuts[1]]
    again, applied2, _ = R.apply_cuts(new, cuts)
    assert again == new and applied2 == []                    # idempotent


VARS = """import Mathlib

variable {D I J : Type*} [Fintype D]
  (W : Submodule ℝ D) [∀ j, IsZLattice ℝ (latticeSection W)]
  (o : OrthonormalBasis I ℝ W)

def keep : ℕ := 1
"""


def test_only_the_failing_binder_group_of_a_variable_is_cut():
    # the error column points into `[∀ j, IsZLattice …]` (Erdős 3 v2 B066): its neighbours stay
    new, cut = R.repair(VARS, ['Def_X.lean:4:22: error: failed to synthesize instance'])
    assert '[∀ j, IsZLattice ℝ (latticeSection W)]' not in new
    assert '(W : Submodule ℝ D)' in new and '(o : OrthonormalBasis I ℝ W)' in new
    assert '{D I J : Type*} [Fintype D]' in new
    assert cut == ['[∀ j, IsZLattice ℝ (latticeSection W)]']


def test_a_variable_whose_only_group_fails_goes_whole():
    f = 'variable (out : P.Conclusion a b)\n\ndef keep : ℕ := 1\n'
    new, cut = R.repair(f, ['Def_X.lean:1:16: error: unknown'])
    assert new == 'def keep : ℕ := 1\n' and cut == ['variable (out : P.Conclusion a b)']


def test_recorded_group_cuts_reapply():
    cut = ['[∀ j, IsZLattice ℝ (latticeSection W)]']
    new, applied, stale = R.apply_cuts(VARS, cut)
    assert applied == cut and '(W : Submodule ℝ D)' in new and 'IsZLattice' not in new


def test_a_local_instance_that_does_not_elaborate_is_context():
    # Erdős 3 v2 B232: a local instance re-emitted for its scope names `N`, a local notation the
    # carved file does not keep ("Unknown identifier `N`")
    f = ('variable (primes : ℕ → ℕ)\n\nlocal instance modNeZero_r1_1 : NeZero N :=\n  ⟨by simp⟩\n\n'
         'def keep : ℕ := 1\n')
    new, cut = R.repair(f, ['Def_X.lean:3:39: error(lean.unknownIdentifier): Unknown identifier `N`'])
    assert cut == ['local instance modNeZero_r1_1 : NeZero N :=\n  ⟨by simp⟩']
    assert 'local instance' not in new and 'def keep' in new


def test_a_statement_never_loses_an_include():
    # in a statement file `include h in` decides the statement's hypotheses: cutting it changes the
    # statement (Erdős 3 v2: five statements lost hypotheses this way; their proofs then failed)
    f = 'variable (h : 1 = 1)\n\ninclude h in\ntheorem t : True := trivial\n'
    assert R.repair(f, ['Def_X.lean:3:8: error: unknown'], statement=True) is None
    assert R.repair(f, ['Def_X.lean:3:8: error: unknown'])[1] == ['include h in']


def test_a_local_notation_declared_twice_that_is_used_is_not_cut():
    # q142 (JointDickman): the server-shape check (solution, then statement) declared the named
    # `local notation (name := mellintransform2) "𝓜"` twice; the repair cut it, and the cut, applied to
    # the piece too, gave "Unknown identifier `𝓜`" at its first use. Lean's own error stays instead.
    f = ('section\nlocal notation (name := tw) "G" => keep\ntheorem a : G 0 = 1 := rfl\nend\n'
         'section\nlocal notation (name := tw) "G" => keep\ntheorem b : G 0 = 1 := sorry\nend\n')
    msg = 'error: private declaration `tw` has already been declared'
    assert R.repair(f, [err(6, 0, msg)]) is None
    # unused after it, or another error: cut as before
    assert R.repair(f.replace('theorem b : G 0', 'theorem b : keep 0'), [err(6, 0, msg)])[1] == \
        ['local notation (name := tw) "G" => keep']
    assert R.repair(f, [err(6, 0)])[1] == ['local notation (name := tw) "G" => keep']


HIDING = 'import A\nsection\nattribute [-instance] _root_.N.a _root_.N.b\n  _root_.N.c\nattribute [-simp] _root_.N.s\ntheorem t : 1 = 1 := rfl\nend\n'


def test_names_hidden_from_the_file_that_a_dropped_import_took_away_go_too():
    # q901: `--drop-false-edges` replaced an import; the `attribute [-instance]` line still named 25 instances it brought
    err = "x.lean:3:36: error(lean.unknownIdentifier): Unknown constant `_root_.N.b`"
    assert R.hidden_names(HIDING, err) == ['_root_.N.a', '_root_.N.b', '_root_.N.c', '_root_.N.s']
    cuts = R.hidden_cuts(HIDING, {'_root_.N.b', '_root_.N.s'})
    new, applied, stale = R.apply_cuts(HIDING, cuts)
    assert applied == cuts and not stale
    assert new == 'import A\nsection\nattribute [-instance] _root_.N.a _root_.N.c\ntheorem t : 1 = 1 := rfl\nend\n'
    # recorded cuts, made again on a file generated anew, change nothing more the second time
    assert R.apply_cuts(new, cuts)[0] == new


def test_hidden_names_are_left_alone_when_another_line_fails():
    assert R.hidden_names(HIDING, "x.lean:6:0: error: Unknown constant `_root_.N.b`") == []
    assert R.hidden_names(HIDING, "x.lean:3:36: error: unexpected token") == []
