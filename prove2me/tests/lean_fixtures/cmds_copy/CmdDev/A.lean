import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Translate.ToAdditive

/-! Copies made by a separate `attribute [to_additive C] X'` line (q685: 112 of them, most under `set_option … in`), and
constants made by a separate `attribute [ext]`. Lean gives both the attribute line's position. -/

namespace CC

section
variable {M : Type} [Mul M]

def dbl' (a : M) : M := a * a
attribute [to_additive dbl] dbl'

def quad' (a : M) : M := dbl' (dbl' a)
set_option maxRecDepth 2000 in
set_option linter.unusedVariables false in
attribute [to_additive (relevant_arg := _) quad] quad'

theorem dbl_eq' (a : M) : dbl' a = a * a := rfl
set_option maxRecDepth 2000 in
attribute [to_additive dbl_eq] dbl_eq'
attribute [simp] dbl_eq

/-- its lifted proof mentions no operation: tagged, so that the copy uses it as it is -/
def idx' (n : Nat) (h : 1 < n) (a : M) : Fin n × M := (⟨0, Nat.lt_trans Nat.zero_lt_one h⟩, a * a)
attribute [to_additive self] idx'._proof_1
attribute [to_additive idx] idx'

private def hid' (a : M) : M := dbl' a * a
set_option maxRecDepth 2000 in
attribute [to_additive hid] hid'

private theorem junk_eq' (a : M) : dbl' a * a = hid' a := rfl
set_option maxRecDepth 2000 in
attribute [to_additive (relevant_arg := _) junk_eq] junk_eq'

@[to_additive pair_eq]
private theorem pair_eq' (a : M) : hid' a = dbl' a * a := rfl
end

def six (a : Nat) : Nat := hid (dbl a)

structure P where
  x : Nat
  y : Nat
attribute [ext] P

structure Q where
  x : Nat
set_option maxRecDepth 2000 in
attribute [ext] Q

/-- `low'._proof_1`, lifted from its statement, is reused by `lowUser` -/
private theorem low' (n : Nat) : (⟨n, by omega⟩ : Fin (n + 23)).val = n := rfl
attribute [simp] low'._proof_1
def lowUser (n : Nat) : Fin (n + 23) := ⟨n, by omega⟩

private theorem P.x_le (p : P) : p.x ≤ p.x + p.y := Nat.le_add_right _ _
def P.fin (p : P) : Fin (p.x + p.y + 1) := ⟨p.x, Nat.lt_succ_of_le p.x_le⟩

/-- uses no copy at all: a file with it alone holds none of the lines above -/
def plain (a : Nat) : Nat := a + 1

end CC
