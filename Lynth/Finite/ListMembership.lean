module

public import Lynth.Finite.Reflection

/-! List membership is an element-wise fold, independent of whether the
collection or its payload type has an extensional finite index. -/

namespace Lynth.Finite.Reflection

public theorem listMembership {α : Type} (values : List α) (value : α)
    (predicate : α → Bool) (correct : ∀ item, predicate item = true ↔ value = item) :
    values.any predicate = true ↔ value ∈ values := by
  rw [existsList values (fun item => value = item) predicate correct]
  constructor
  · rintro ⟨_, member, rfl⟩
    exact member
  · intro member
    exact ⟨value, member, rfl⟩

end Lynth.Finite.Reflection
