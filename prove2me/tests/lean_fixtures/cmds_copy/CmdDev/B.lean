import CmdDev.A
import Batteries.Tactic.OpenPrivate

namespace CC

def eight (a : Nat) : Nat := quad (dbl a)
theorem eight_eq (a : Nat) : eight a = dbl a + dbl a + (dbl a + dbl a) := rfl
theorem dbl_two : dbl 2 = 4 := by simp
theorem idx_snd (a : Nat) : (idx 2 Nat.one_lt_two a).2 = a + a := rfl
theorem six_eq (a : Nat) : six a = dbl (dbl a) + dbl a := rfl
theorem p_eq (p q : P) (h : p.x = q.x) (k : p.y = q.y) : p = q := P.ext h k
theorem q_iff (p q : Q) : p = q ↔ p.x = q.x := Q.ext_iff
theorem plain_eq (a : Nat) : plain a = a + 1 := rfl

open private junk_eq from CmdDev.A
theorem junk_use (a : Nat) : dbl a + a = dbl a + a := (junk_eq a).trans (junk_eq a).symm
open private pair_eq from CmdDev.A in
theorem pair_use (a : Nat) : dbl a + a = dbl a + a := (pair_eq a).symm.trans (pair_eq a)
theorem low_eq (n : Nat) : (lowUser n).val = n := rfl
theorem fin_eq (p : P) : p.fin.val = p.x := rfl

end CC
