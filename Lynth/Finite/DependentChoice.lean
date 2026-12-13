module

public import Init.Core

/-! A metadata choice may retain its local proof in either branch. The
choice is made while building the circuit, before the SAT assignment exists. -/

namespace Lynth.Finite

public theorem dependentChoice {α β γ : Type} (observe : α → γ) (convert : β → γ)
    (condition : Prop) [Decidable condition]
    (yes : condition → α) (no : ¬condition → α)
    (sourceYes : condition → β) (sourceNo : ¬condition → β)
    (correctYes : ∀ h, observe (yes h) = convert (sourceYes h))
    (correctNo : ∀ h, observe (no h) = convert (sourceNo h)) :
    observe (dite condition yes no) = convert (dite condition sourceYes sourceNo) := by
  split <;> simp_all

end Lynth.Finite
