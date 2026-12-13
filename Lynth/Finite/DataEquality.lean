module

public import Lynth.Finite.Reflection
import Mathlib.Logic.Equiv.Defs

/-! Structural equality bridges keep proof fields out of the circuit while
retaining equality of every computational component. -/

namespace Lynth.Finite.Reflection

public theorem proofEq {proposition : Prop} (a b : proposition) :
    true = true ↔ a = b :=
  ⟨fun _ => Subsingleton.elim a b, fun _ => rfl⟩

public theorem subtypeEq (predicate : α → Prop) (a b : Subtype predicate)
    (value : Bool) (correct : value = true ↔ a.val = b.val) :
    value = true ↔ a = b := by
  rw [correct]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

public theorem productEq (a b : α × β) (value : Bool)
    (correct : value = true ↔ a.1 = b.1 ∧ a.2 = b.2) :
    value = true ↔ a = b := by
  rw [correct]
  constructor
  · rintro ⟨left, right⟩
    exact Prod.ext left right
  · rintro rfl
    exact ⟨rfl, rfl⟩

public theorem equivEq (equivalence : α ≃ β) (a b : β) (value : Bool)
    (correct : value = true ↔ equivalence.symm a = equivalence.symm b) :
    value = true ↔ a = b := by
  rw [correct]
  exact ⟨fun h => equivalence.symm.injective h, congrArg equivalence.symm⟩

end Lynth.Finite.Reflection
