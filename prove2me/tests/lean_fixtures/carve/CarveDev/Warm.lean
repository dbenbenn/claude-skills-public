import CarveDev.Base

/-! Lifted proofs reused through Lean's aux-lemma cache (per file, keyed by the proposition; q685 2026-12-26).
`warmUp` is named by nothing: it stands first only so that its lifted proof is in the cache, and `warmUser`
reuses it as `warmUp._proof_1`, which DeclGraph must report as an edge `warmUser -> warmUp`. `warmThm`'s
statement lifts a proof that `warmDef` reuses: no edge from a definition to a theorem (its proof would go into
a bundle). -/

namespace CD.Warm

private def warmUp (n : Nat) : Fin (n + 11) := ⟨n, by omega⟩

def warmUser (n : Nat) : Fin (n + 11) := ⟨n, by omega⟩

theorem warmUser_val (n : Nat) : (warmUser n).val = n := rfl

theorem warmThm (n : Nat) : (⟨n, by omega⟩ : Fin (n + 13)).val = n := rfl

def warmDef (n : Nat) : Fin (n + 13) := ⟨n, by omega⟩

/-- A command naming a lifted proof (r12-n's Runs tags them with `to_additive self`): it goes with `warmTagged`. -/
def warmTagged (n : Nat) : Fin (n + 17) := ⟨n, by omega⟩

attribute [simp] warmTagged._proof_1

theorem warmTagged_val (n : Nat) : (warmTagged n).val = n := rfl

/-- A real declaration whose last component looks like a lifted proof's: it is its own node. -/
def warmReal (n : Nat) : Nat := n + 1

theorem warmReal.proof_1 (n : Nat) : n < warmReal n := Nat.lt_succ_self n

/-- A public warm-up (as toy D's `toyD0`): `warmPubUser` reuses `warmPub._proof_1`, whose owner is a public name. -/
def warmPub (n : Nat) : Fin (n + 19) := ⟨n, by omega⟩

def warmPubUser (n : Nat) : Fin (n + 19) := ⟨n, by omega⟩

theorem warmPubUser_val (n : Nat) : (warmPubUser n).val = n := rfl

end CD.Warm
