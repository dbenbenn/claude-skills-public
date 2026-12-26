import CarveDev.Base

/-! Private theorems in a bundle (config `keep_private_theorems`, q685 2026-12-26). When Lean writes the olean, it
walks the statement of every public theorem; a bundle that deprivatizes a private theorem with a huge statement pays
for it there. `bigLocal` is named only inside its bundle, by a declaration of its own module: it stays private.
`tagged` lifts a proof that `taggedUser` reuses (`tagged._proof_1`, tagged by the `attribute` line): once
`taggedUser` sits in another bundle, `tagged` is named outside and is deprivatized. `helper` has a namesake in
`PrivKeep2`. `farTagged` stands for a theorem another module tags (only Batteries' `open private` can name it
there, so test_carve adds that tag to the graph by hand). -/

namespace CD.PrivKeep

private theorem bigLocal (n : Nat) :
    n + 0 = n ∧ 0 + n = n ∧ n * 1 = n ∧ 1 * n = n ∧ n - 0 = n ∧ n + 1 - 1 = n ∧ n + 2 - 2 = n ∧ n + 3 - 3 = n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

def bigUser (n : Nat) : Fin (n + 1) := ⟨n, by have := (bigLocal n).1; omega⟩

theorem bigUser_val (n : Nat) : (bigUser n).val = n := rfl

private theorem tagged (n : Nat) : (⟨n, by omega⟩ : Fin (n + 23)).val = n := rfl

attribute [simp] tagged._proof_1

def taggedUser (n : Nat) : Fin (n + 23) := ⟨n, by omega⟩

theorem taggedUser_val (n : Nat) : (taggedUser n).val = n := rfl

private theorem helper (n : Nat) : n + 29 > n := by omega

def helperUser (n : Nat) : Fin (n + 29) := ⟨n, helper n⟩

theorem helperUser_val (n : Nat) : (helperUser n).val = n := rfl

private theorem farTagged (n : Nat) : (⟨n, by omega⟩ : Fin (n + 37)).val = n := rfl

def farUser (n : Nat) : Fin (n + 37) := ⟨n, by omega⟩

theorem farUser_val (n : Nat) : (farUser n).val = n := rfl

end CD.PrivKeep
