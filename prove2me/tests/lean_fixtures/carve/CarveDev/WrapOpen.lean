import CarveDev.WrapBase
import Batteries.Tactic.OpenPrivate

/-! A private name of CarveDev.WrapBase, opened here and used in a notation; CarveDev.WrapUse has another of that name. -/

namespace CD.WrapClash

open private room from CarveDev.WrapBase

local notation "itsRoom(" x ")" => room x

theorem usesItsRoom (n : Nat) : n < n + 31 := itsRoom(n)

namespace Inner.Views

open private deep from CarveDev.WrapBase

theorem usesItsDeep (n : Nat) : n < n + 47 := by
  simpa only [id_eq] using deep n

end Inner.Views

end CD.WrapClash
