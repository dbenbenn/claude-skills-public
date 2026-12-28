import Mathlib.Data.Fin.Basic

namespace CM

def depth (n : ℕ) : ℕ := n + 1
theorem depth_pos (n : ℕ) : 0 < depth n := Nat.succ_pos n
attribute [irreducible] depth
def Wrap (n : ℕ) : Type := Fin n

section Hinted
theorem depth_pred (n : ℕ) : depth n = depth n - 1 + 1 := (Nat.succ_pred_eq_of_pos (depth_pos n)).symm

/-- A module-level bridge: `depth n` is reducible here, so both sides unfold. -/
def base (n : ℕ) : ℕ := n + 1

/-- Taking one off and putting it back changes nothing. -/
local unif_hint basePredSucc (n : ℕ) where
  ⊢ base n ≟ base n - 1 + 1

attribute [local irreducible] base in
/-- Needs the hint: with `base` irreducible, `m + 1 =?= base n` has no other solution. -/
def last (n : ℕ) : Fin (base n) := Fin.last _

attribute [local irreducible] base in
theorem last_exists (n : ℕ) : Nonempty (Fin (base n)) := ⟨Fin.last _⟩
end Hinted

theorem last_val (n : ℕ) : (last n).val = n := rfl

end CM
