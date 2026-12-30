import CarveDev.WrapBase
import Batteries.Tactic.OpenPrivate

/-! Attribute lines under `set_option … in`, `open private … in` or before a declaration, and a notation nothing
uses. A carved file lacks some of the names (q685, first compile, 2026-12-30: "Unknown constant", "unknown module"). -/

namespace CD.Wrap

set_option allowUnsafeReducibility true in
attribute [local irreducible] one two
  three

set_option allowUnsafeReducibility true in
attribute [local irreducible] three

open private hidden._proof_1 from CarveDev.WrapBase in
attribute [simp] hidden._proof_1

open private far._proof_1 from CarveDev.WrapBase in
attribute [simp] far._proof_1

section
variable (k : Fin (three + 1))

local notation "bt(" x ", " u ")" => x + u + k.val
local notation "st(" x "; " u ")" => x + u

/-- uses neither notation by name, though both tokens `)` and `,` stand in it -/
theorem plain (n : Nat) : (n, n).1 = n := rfl

theorem noted (n : Nat) : st(n; 0) = n := rfl

end

section
local notation "su(" x "; " u ")" => x + u
variable (m : Fin (one + 4))

/-- its variable has a `)` as the notation above, and stays when that goes -/
theorem bounded : m.val < one + 4 := m.isLt

end

section
local notation "sv(" x "; " u ")" => x + u
variable (q : sv(one; 0) = 1)

include q in
theorem written : one = 1 := q

end

theorem usesOne : one = one := rfl

theorem usesFar (n : Nat) : CD.WrapFar.farUser n = CD.WrapFar.farUser n := rfl

theorem usesHidden (n : Nat) : hiddenUser n = hiddenUser n := rfl

set_option maxRecDepth 600 in
set_option allowUnsafeReducibility true in
attribute [local irreducible] two three in
/-- the declaration and its other options stay -/
theorem headed (n : Nat) : n + one = n + one := rfl

end CD.Wrap
