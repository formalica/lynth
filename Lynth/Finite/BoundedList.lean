module

public import Lynth.Finite.ListCodec
public import Lynth.Finite.ListBounds
import Mathlib.Data.List.Nodup

/-! Bounded variable-length lists use optional rows. Padding is constructive
even when the element type is empty; decoding compacts the present rows.
The source length implication is required for completeness. -/

namespace Lynth.Finite

@[expose] public def Guarded.retract (guarded : Guarded β) (decode : β → α)
    (encode : α → β) (roundtrip : ∀ value, decode (encode value) = value) : Guarded α where
  Raw := guarded.Raw
  codec := guarded.codec
  valid := guarded.valid
  value raw valid := decode (guarded.value raw valid)
  encode value := guarded.encode (encode value)
  valid_encode value := guarded.valid_encode (encode value)
  roundtrip value := by rw [guarded.roundtrip, roundtrip]

@[expose] public def padOptions (size : Nat) (values : List α) : List (Option α) :=
  values.map some ++ List.replicate (size - values.length) none

private theorem padOptions_length {size : Nat} (values : List α) (bound : values.length ≤ size) :
    (padOptions size values).length = size := by
  simp only [padOptions, List.length_append, List.length_map, List.length_replicate]
  omega

private theorem filter_padOptions (size : Nat) (values : List α) :
    (padOptions size values).filterMap id = values := by
  simp [padOptions, List.filterMap_append, List.filterMap_map]

@[expose] public def Guarded.boundedList (size : Nat) (field : Guarded α)
    (predicate : List α → Prop) (bound : ∀ values, predicate values → values.length ≤ size) :
    Guarded { values : List α // predicate values } :=
  let optional := (Guarded.sum (Guarded.total Codec.unit) field).equiv optionSum
  let fixed := Guarded.fixedList (Index.fin size) optional
    (fun values => values.length = size ∧ predicate (values.filterMap id)) (fun _ h => h.1)
  fixed.retract
    (fun values => ⟨values.val.filterMap id, values.property.2⟩)
    (fun values => ⟨padOptions size values.val, by exact padOptions_length values.val (bound _ values.property),
      by simpa only [filter_padOptions] using values.property⟩)
    (by intro values; exact Subtype.ext (filter_padOptions size values.val))

public theorem Index.nodup_list_length {α : Type} (index : Index α) (values : List α)
    (nodup : values.Nodup) : values.length ≤ index.size := by
  have injective : Function.Injective index.find := fun _ _ h => (index.eq_iff_find_eq _ _).mpr h
  have mapped := nodup.map injective
  have subset : values.map index.find ⊆ List.finRange index.size := by
    intro value _
    exact List.mem_finRange value
  have bound := mapped.length_le_of_subset subset
  simpa only [List.length_map, List.length_finRange] using bound

@[expose] public def piSubtypeEquiv (ι : Type) (predicate : α → Prop) :
    (ι → Subtype predicate) ≃ { values : ι → α // ∀ i, predicate (values i) } where
  toFun values := ⟨fun i => (values i).val, fun i => (values i).property⟩
  invFun values i := ⟨values.val i, values.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[expose] public def Guarded.boundedNatListLE (size bound : Nat)
    (predicate : List Nat → Prop)
    (length : ∀ values, predicate values → values.length ≤ size)
    (members : ∀ values, predicate values → ∀ value ∈ values, value ≤ bound) :
    Guarded { values : List Nat // predicate values } :=
  (Guarded.boundedList size (Guarded.total (Codec.finBinary (bound + 1)))
    (fun values => predicate (values.map Fin.val))
    (fun values valid => by simpa only [List.length_map] using length _ valid)).equiv
    (boundedNatListEquiv bound predicate members)

end Lynth.Finite
