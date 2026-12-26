/-! # CarveDev.LocDef: private definitions only proofs use

A de-meta'd port hoists the parts of a long proof term as private helpers, most of them definitions (q897: 139,000
helper definitions of 71 MB beside 13 MB of the paper's own). Config `local_defs` leaves them in the pieces. -/

namespace CD.LocDef

@[reducible] private def e0 : Nat := 3
private theorem h0 : e0 = 3 := rfl
@[reducible] private def e1 : Nat → Prop := fun n => n + e0 = 3 + n
private theorem h1 (n : Nat) : e1 n := by have := h0; exact Nat.add_comm n 3
@[reducible] private def e2 : Nat := 5
def pub : Nat := e2

theorem useLoc (n : Nat) : n + 3 = 3 + n := h1 n

theorem usePub : pub = 5 := rfl

end CD.LocDef
