import CmdDev.T

namespace CM
namespace Diag

noncomputable def P (n : Nat) : R n := C n trivial

theorem P_val (n : Nat) : (P n).1 = 0 := rfl

end Diag
end CM
