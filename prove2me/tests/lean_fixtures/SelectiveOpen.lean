namespace S
def sl : Nat := 0
def words : Nat := 1
def keep : Nat := 2
def nota : Nat := 3
def bindT : Type := Nat
end S

namespace U
open S (sl words keep)
theorem usesSl : sl = 0 := rfl
end U

namespace V
open S (nota bindT)
local notation "NN" => nota
variable (z : bindT)
end V

namespace W
open S (words)
open S hiding words
end W

theorem solution : S.sl = 0 ∧ S.keep = 2 := ⟨U.usesSl, rfl⟩
