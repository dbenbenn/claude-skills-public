/-! # CarveDev.AttrScope: `attribute` commands that belong to a namespace or to an `in` head

The scoped block names only a library constant, so no kept declaration held it and it was dropped with its
namespace (q841, q846, q848, q857: `attribute [scoped instance low] HahnSeries.powerSeriesAlgebra`). LeanInfo's
attrs of `useHead` hold the `in` head's `local instance`, which a later kept declaration of a file importing
`useHead` re-activated on the lemma itself ("should not be an instance"; q841, q844, q857). -/

namespace CD.ASc
attribute [scoped instance low] instInhabitedNat
end CD.ASc

namespace CD.AS

class K (α : Type) where
  val : Nat

def kNat : K Nat := ⟨1⟩

attribute [local instance] kNat in
theorem useHead : K.val Nat = 1 := rfl

theorem later : 1 = @K.val Nat kNat := useHead.symm

end CD.AS
