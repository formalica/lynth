module

public import Init.Data.Array.Lemmas

/-! Equality transport can be observed without evaluating its proof. Generated
compiler certificates share this lemma instead of reconstructing its proof. -/

namespace Lynth.Finite.Reduction

universe u v w

public theorem array_get_of_lookup {α : Type u} (values : Array α) (index : Nat)
    (valid : index < values.size) (value : α) (found : values[index]? = some value) :
    values[index] = value := by
  exact Array.getElem_eq_iff.mpr found

public theorem observe_transport (α : Sort u) (a b : α)
    (β : (x : α) → a = x → Sort v) (γ : Sort w)
    (observe : (x : α) → (same : a = x) → β x same → γ)
    (value : β a rfl) (same : a = b) :
    observe b same (Eq.rec (motive := β) value same) = observe a rfl value := by
  cases same
  rfl

@[expose] public noncomputable def back_transport (α : Sort u) (a b : α)
    (β : (x : α) → a = x → Sort v) (same : a = b) (value : β b same) : β a rfl := by
  cases same
  exact value

public theorem back_refl (α : Sort u) (a : α) (β : (x : α) → a = x → Sort v)
    (value : β a rfl) : back_transport α a a β rfl value = value := rfl

public theorem back_forward (α : Sort u) (a b : α)
    (β : (x : α) → a = x → Sort v) (value : β a rfl) (same : a = b) :
    back_transport α a b β same (Eq.rec (motive := β) value same) = value := by
  cases same
  rfl

public theorem forward_back (α : Sort u) (a b : α)
    (β : (x : α) → a = x → Sort v) (same : a = b) (value : β b same) :
    Eq.rec (motive := β) (back_transport α a b β same value) same = value := by
  cases same
  rfl

public theorem apply_transport (α : Sort u) (a b : α)
    (β : (x : α) → a = x → Sort v) (γ : Sort w)
    (function : β a rfl → γ) (same : a = b) (argument : β b same) :
    (Eq.rec (motive := fun x proof => β x proof → γ) function same) argument =
      function (back_transport α a b β same argument) := by
  cases same
  rfl

end Lynth.Finite.Reduction
