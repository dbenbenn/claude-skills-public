import Mathlib.Algebra.Group.Defs
import Mathlib.Order.Defs.LinearOrder

namespace CR

/-- Recursive: Lean makes `total._f`, which has no declaration range. -/
def total : List Nat → Nat
  | [] => 0
  | a :: l => a + total l

theorem total_nil : total [] = 0 := rfl

/-- A recursive theorem and its additive copy: `nsmul_zero._f` has the range of `nsmul_zero`. -/
@[to_additive nsmul_zero]
theorem npow_one {M : Type*} [Monoid M] : ∀ n : Nat, (1 : M) ^ n = 1
  | 0 => pow_zero _
  | n + 1 => by rw [pow_succ, npow_one n, mul_one]

/-- The copy's name is as wide as `_f`: the width alone would take `na._f` for a written name. -/
@[to_additive na]
theorem pa {M : Type*} [Monoid M] : ∀ n : Nat, 1 = (1 : M) ^ n
  | 0 => (pow_zero _).symm
  | n + 1 => by rw [pow_succ, ← pa n, mul_one]

/-- The text names these three with an underscore; the additive one stands in the attribute. -/
@[to_additive _zero_add_twice]
theorem _one_mul_twice {M : Type*} [Monoid M] (a : M) : 1 * (1 * a) = a := by rw [one_mul, one_mul]

theorem Sub._total_one (a : Nat) : total [a] = a := rfl

/-- Lean lifts a proof out of it (`half._proof_1`). -/
def half (n : Nat) (h : 0 < n) : Fin n := ⟨n / 2, Nat.div_lt_self h (by decide)⟩

@[to_dual self]
theorem le_twice {P : Type*} [Preorder P] {a b : P} (h : a ≤ b) : a ≤ b := le_trans h (le_refl b)

/-- `to_dual` copies the lifted proof too: `botWitness._proof_1` has the range of `botWitness`. -/
@[to_dual botWitness]
def topWitness {P : Type*} [PartialOrder P] (a : P) (h : ∀ b : P, b ≤ a) : {c : P // ∀ b : P, b ≤ c} :=
  ⟨a, fun b => le_trans (h b) (le_refl a)⟩

/-- An automatic argument: `withAuto._auto_1`. -/
def withAuto (n : Nat) (h : n = n := by rfl) : Nat := (fun _ : n = n => n) h

theorem all_used (a : Nat) : total [a] + withAuto 0 = a + 0 ∧ (half 2 (by decide)).val = 1 :=
  ⟨congrArg (· + withAuto 0) (Sub._total_one a), rfl⟩

end CR
