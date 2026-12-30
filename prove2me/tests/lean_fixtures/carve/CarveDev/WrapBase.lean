/-! Names that the wrapped attribute lines of CarveDev.Wrap give (q685, first compile, 2026-12-30). -/

namespace CD.Wrap

def one : Nat := 1

def two : Nat := 2

def three : Nat := 3

private def hidden (n : Nat) : Fin (n + 23) := ⟨n, by omega⟩

def hiddenUser (n : Nat) : Nat := (hidden n).val

end CD.Wrap

namespace CD.WrapFar

private def far (n : Nat) : Fin (n + 29) := ⟨n, by omega⟩

def farUser (n : Nat) : Nat := (far n).val

end CD.WrapFar

namespace CD.WrapClash

private theorem room (n : Nat) : n < n + 31 := by omega

private abbrev Big (n : Nat) := Fin (n + 37)

def bigUser (n : Nat) (z : Big n) : Nat := z.val

private theorem deep (n : Nat) : n < n + 47 := by omega

theorem deepUser (n : Nat) : n < n + 47 := deep n

theorem roomUser (n : Nat) : n < n + 31 := room n

end CD.WrapClash
