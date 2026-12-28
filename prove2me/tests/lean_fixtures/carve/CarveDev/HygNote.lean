/-! Local notations placed before the `variable` lines they name, under `set_option hygiene false` (q685 2026-12-29: below a
`variable` line every `local notation` elaborates all section variables four times). In such a body `wid`, `cap`, `room`,
`bx` are the variables declared further down, although `wid` and `cap` are also constants of this namespace, `wid` declared
before the notations and `cap` after them, from a definition that uses one of them. -/

namespace CD.HygNote

def wid : Nat := 7

def pair (n m : Nat) : Nat := n + 2 * m

structure Box where
  size : Nat

section Late
set_option hygiene false
local notation "nWID" => Nat.succ wid
local notation "nPAIR" => pair nWID room
local notation "nFUN" => fun k => k + room
local notation "nCAP" => Nat.succ cap
local notation "nBOX" => bx.size + room
local notation "nUNUSED" => pair spare wid
set_option hygiene true

variable (wid room cap : Nat) (bx : Box) (spare : Nat)
variable (hroom : wid ≤ room)

def lateSum : Nat := nPAIR + 1

def lateFun : Nat → Nat := nFUN

def lateCap : Nat := nCAP

def lateBox : Nat := nBOX

theorem lateSum_eq : lateSum wid room = pair (Nat.succ wid) room + 1 := rfl

include hroom in
theorem lateSum_le : wid ≤ nPAIR := by
  unfold pair
  omega

theorem lateFun_app : (nFUN) 1 = 1 + room := rfl

theorem lateWid_pos : 0 < nWID := Nat.succ_pos _

theorem lateCap_pos : 0 < nCAP := Nat.succ_pos _

theorem lateBox_eq : lateBox room bx = nBOX := rfl
end Late

/-- after the notations, and it needs `lateCap`, which writes `nCAP`, the variable `cap` -/
def cap : Nat := lateCap 4

theorem cap_eq : cap = 5 := rfl

theorem wid_eq : wid = 7 := rfl

end CD.HygNote
