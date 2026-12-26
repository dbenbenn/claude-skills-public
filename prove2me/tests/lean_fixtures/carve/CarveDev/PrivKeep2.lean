import CarveDev.Base

/-! `PrivKeep.helper`'s namesake (config `keep_private_theorems`): two bundles' private theorems of one name. -/

namespace CD.PrivKeep

private theorem helper (n : Nat) : n + 31 > n := by omega

def helperUser2 (n : Nat) : Fin (n + 31) := ⟨n, helper n⟩

theorem helperUser2_val (n : Nat) : (helperUser2 n).val = n := rfl

end CD.PrivKeep
