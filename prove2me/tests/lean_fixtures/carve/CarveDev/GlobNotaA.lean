/-! # CarveDev.GlobNotaA: a global notation whose module is split over several files

q888 (Yamabe, `Handles_PathTransport`): `infixr:80 " |>+ " => concatPath` is global. The module's
declarations went to several bundles and pieces, every one of which wrote the command again; a file
importing another that had it saw the notation twice: "Ambiguous term … Possible interpretations". -/

namespace CD.GN

def glue (a b : Nat) : Nat := a + b

infixr:80 " ⋈ " => glue

theorem glue_zero (a : Nat) : a ⋈ 0 = a := rfl

def glued (a : Nat) : Nat := a ⋈ a ⋈ 0

theorem glued_eq (a : Nat) : glued a = a ⋈ a := by
  unfold glued
  rw [glue_zero]

theorem glued_top (a : Nat) (v : Fin (a ⋈ 1)) : v.val < glued a ⋈ 1 ∨ glued a = a ⋈ a :=
  Or.inr (glued_eq a)

end CD.GN
