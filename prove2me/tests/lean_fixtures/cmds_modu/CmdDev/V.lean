import CmdDev.W

namespace CM
namespace Diag
noncomputable def Q (n : Nat) : R n := P n
theorem Q_val (n : Nat) : (Q n).1 = 0 := P_val n
theorem Q_ex (n : Nat) : ∃ r : R n, r = C n trivial ∧ (last n).val = n := ⟨C n trivial, rfl, last_val n⟩
end Diag
end CM
