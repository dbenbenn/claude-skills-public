import CarveDev.WrapBase

/-! Private names that clash with those of CarveDev.WrapBase, in `variable` lines and notations (q685, first compile,
2026-12-30: "Unknown identifier `G`", "Unknown constant … tile_room_p1"). -/

namespace CD.WrapClash

section
private abbrev Big (n : Nat) := Fin (n + 41)

variable (n : Nat) (z : Big n)

theorem usesBig : z.val < n + 41 := z.isLt

private theorem room (n : Nat) : n < n + 43 := by omega

local notation "ownRoom(" x ")" => room x

theorem usesOwnRoom : n < n + 43 := ownRoom(n)

end

namespace Inner

private theorem deep (n : Nat) : n < n + 53 := by omega

theorem usesInnerDeep (n : Nat) : n < n + 53 := deep n

end Inner

end CD.WrapClash
