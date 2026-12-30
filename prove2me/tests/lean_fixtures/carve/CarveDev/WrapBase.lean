/-! Names that the wrapped attribute lines of CarveDev.Wrap give (q685, first compile, 2026-12-30). -/

namespace CD.Wrap

def one : Nat := 1

def two : Nat := 2

def three : Nat := 3

private def hidden (n : Nat) : Fin (n + 23) := ⟨n, by omega⟩

def hiddenUser (n : Nat) : Nat := (hidden n).val

end CD.Wrap
