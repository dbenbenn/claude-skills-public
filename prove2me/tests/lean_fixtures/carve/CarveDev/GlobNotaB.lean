import CarveDev.GlobNotaA

/-! # CarveDev.GlobNotaB: uses GlobNotaA's global notation from another module (q888) -/

namespace CD.GN

def far (a : Nat) : Nat := glued a ⋈ 2

theorem far_eq (a : Nat) : far a = (a ⋈ a) ⋈ 2 := by
  unfold far
  rw [glued_eq]

end CD.GN
