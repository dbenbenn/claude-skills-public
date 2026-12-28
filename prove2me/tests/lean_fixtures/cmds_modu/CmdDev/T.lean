import Mathlib.Tactic.Translate.ToAdditive
import Mathlib.Tactic.Eqns
import CmdDev.U

namespace CM
namespace Diag

/-- Marks a step still to be filled in. -/
def eoOpen : Prop := False
/-- What replaces the mark. -/
def eoFilled : Prop := True

def R (n : Nat) : Type := {i : Nat // i < base n}

theorem _goodI (n : Nat) (_ : eoFilled) : 0 < base n := Nat.succ_pos n
theorem holeI (n : Nat) (openMark : eoOpen) : False := openMark
def goodP (n : Nat) (h : 0 < base n) : R n := ⟨0, h⟩
noncomputable def holeP (n : Nat) (noProof : False) : R n :=
  if (⟨0, Nat.succ_pos n⟩ : Fin (n+1)) = ⟨0, noProof.elim⟩ then noProof.elim else noProof.elim

insert_to_additive_translation CM.Diag.eoOpen CM.Diag.eoFilled
insert_to_additive_translation CM.Diag.holeI CM.Diag._goodI
insert_to_additive_translation CM.Diag.holeP CM.Diag.goodP
attribute [to_additive self] holeP._proof_1
set_option maxRecDepth 26000 in
set_option linter.defProp false in
@[eqns, to_additive (relevant_arg := _) C]
noncomputable def C' (n : Nat) (openMark : eoOpen) : R n := holeP n (holeI n openMark)

end Diag
end CM
