module

public import Lynth.Finite.GuardedRefine
public import Lynth.Finite.ListBounds

/-! Canonical presentations cancel an encoder applied to a decoded valid
raw value. The extra law is optional: general guarded presentations may
have several valid raw representations for the same source value. -/

namespace Lynth.Finite

@[expose] public def Guarded.Normalizes (guarded : Guarded α) : Prop :=
  ∀ raw valid, guarded.encode (guarded.value raw valid) = raw

public theorem Guarded.normalizes_total (codec : Codec α) :
    (Guarded.total codec).Normalizes := by
  intro raw valid
  rfl

public theorem Guarded.normalizes_empty (α : Type) [IsEmpty α] :
    (Guarded.empty α).Normalizes := by
  intro raw impossible
  exact impossible.elim

public theorem Guarded.normalizes_fin (bound : Nat) : (Guarded.fin bound).Normalizes := by
  intro raw valid
  exact Fin.ext rfl

public theorem Guarded.normalizes_boundedSubtype (bound : Nat) (predicate : Nat → Prop)
    (bounded : ∀ value, predicate value → value ≤ bound) :
    (Guarded.boundedSubtype bound predicate bounded).Normalizes := by
  intro raw valid
  exact Fin.ext rfl

public theorem Guarded.normalizes_prod (left : Guarded α) (right : Guarded β)
    (hl : left.Normalizes) (hr : right.Normalizes) : (left.prod right).Normalizes := by
  intro raw valid
  exact Prod.ext (hl raw.1 valid.1) (hr raw.2 valid.2)

public theorem Guarded.normalizes_sum (left : Guarded α) (right : Guarded β)
    (hl : left.Normalizes) (hr : right.Normalizes) : (left.sum right).Normalizes := by
  intro raw valid
  cases raw with
  | inl raw => exact congrArg Sum.inl (hl raw valid)
  | inr raw => exact congrArg Sum.inr (hr raw valid)

public theorem Guarded.normalizes_function (index : Index ι) (field : Guarded α)
    (normalized : field.Normalizes) : (Guarded.function index field).Normalizes := by
  intro raw valid
  funext argument
  exact normalized (raw argument) (valid argument)

public theorem Guarded.normalizes_equiv (guarded : Guarded α) (equivalence : α ≃ β)
    (normalized : guarded.Normalizes) : (guarded.equiv equivalence).Normalizes := by
  intro raw valid
  change guarded.encode (equivalence.symm (equivalence (guarded.value raw valid))) = raw
  rw [equivalence.symm_apply_apply]
  exact normalized raw valid

public theorem Guarded.normalizes_subtype (guarded : Guarded α) (predicate : α → Prop)
    (normalized : guarded.Normalizes) : (guarded.subtype predicate).Normalizes := by
  intro raw valid
  exact normalized raw (Guarded.proofWitness valid)

public theorem Guarded.normalizes_fixedList {size : Nat} (index : Index (Fin size))
    (field : Guarded α) (predicate : List α → Prop)
    (length : ∀ values, predicate values → values.length = size)
    (normalized : field.Normalizes) :
    (Guarded.fixedList index field predicate length).Normalizes := by
  apply Guarded.normalizes_equiv
  apply Guarded.normalizes_subtype
  exact Guarded.normalizes_function index field normalized

public theorem Guarded.normalizes_boundedNatList (size bound : Nat) (predicate : List Nat → Prop)
    (length : ∀ values, predicate values → values.length = size)
    (bounded : ∀ values, predicate values → ∀ value ∈ values, value ≤ bound) :
    (Guarded.boundedNatList size bound predicate length bounded).Normalizes := by
  apply Guarded.normalizes_equiv
  apply Guarded.normalizes_fixedList
  exact Guarded.normalizes_total _

end Lynth.Finite
