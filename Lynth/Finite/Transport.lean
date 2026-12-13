module

public import Init.Core

namespace Lynth.Finite.Reflection

public theorem transport_heq {α : Sort u} {a : α}
    (motive : (b : α) → a = b → Sort v) (value : motive a rfl)
    {b : α} (equality : a = b) :
    HEq (Eq.rec (motive := motive) value equality) value := by
  cases equality
  rfl

end Lynth.Finite.Reflection
