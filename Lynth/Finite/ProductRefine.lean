module

public import Lynth.Finite.GuardedRefine

/-! Independent refinements distribute across product fields. -/

namespace Lynth.Finite

@[expose] public def productSubtypeEquiv (left : α → Prop) (right : β → Prop) :
    ({a // left a} × {b // right b}) ≃ {pair : α × β // left pair.1 ∧ right pair.2} where
  toFun pair := ⟨(pair.1.val, pair.2.val), pair.1.property, pair.2.property⟩
  invFun pair := (⟨pair.val.1, pair.property.1⟩, ⟨pair.val.2, pair.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

end Lynth.Finite
