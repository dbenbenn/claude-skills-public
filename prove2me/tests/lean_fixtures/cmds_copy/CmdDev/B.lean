import CmdDev.A

namespace CC

def eight (a : Nat) : Nat := quad (dbl a)
theorem eight_eq (a : Nat) : eight a = dbl a + dbl a + (dbl a + dbl a) := rfl
theorem dbl_two : dbl 2 = 4 := by simp
theorem idx_snd (a : Nat) : (idx 2 Nat.one_lt_two a).2 = a + a := rfl
theorem six_eq (a : Nat) : six a = dbl (dbl a) + dbl a := rfl
theorem p_eq (p q : P) (h : p.x = q.x) (k : p.y = q.y) : p = q := P.ext h k
theorem q_iff (p q : Q) : p = q ↔ p.x = q.x := Q.ext_iff
theorem plain_eq (a : Nat) : plain a = a + 1 := rfl

end CC
