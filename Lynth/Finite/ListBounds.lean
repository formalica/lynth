module

public import Lynth.Finite.ListCodec
import Init.Data.List.Attach

/-! Finite element bounds are usable only when the source list predicate
implies them for every member. The map preserves ordering and duplicates. -/

namespace Lynth.Finite

@[expose] public def boundedNatList (bound : Nat) (values : List Nat)
    (valid : ∀ value ∈ values, value ≤ bound) : List (Fin (bound + 1)) :=
  values.pmap (fun value proof => ⟨value, Nat.lt_succ_of_le proof⟩) valid

private theorem map_boundedNatList (bound : Nat) (values : List Nat)
    (valid : ∀ value ∈ values, value ≤ bound) :
    (boundedNatList bound values valid).map Fin.val = values := by
  simp only [boundedNatList, List.map_pmap, List.pmap_eq_map]
  exact List.map_id values

private theorem boundedNatList_map (bound : Nat) (values : List (Fin (bound + 1)))
    (valid : ∀ value ∈ values.map Fin.val, value ≤ bound) :
    boundedNatList bound (values.map Fin.val) valid = values := by
  simp only [boundedNatList, List.pmap_map]
  apply List.pmap_eq_self.mpr
  intro value proof
  exact Fin.ext rfl

@[expose] public def boundedNatListEquiv (bound : Nat) (predicate : List Nat → Prop)
    (bounded : ∀ values, predicate values → ∀ value ∈ values, value ≤ bound) :
    { values : List (Fin (bound + 1)) // predicate (values.map Fin.val) } ≃
      { values : List Nat // predicate values } where
  toFun values := ⟨values.val.map Fin.val, values.property⟩
  invFun values :=
    ⟨boundedNatList bound values.val (bounded values.val values.property),
      by simpa only [map_boundedNatList] using values.property⟩
  left_inv values := by
    apply Subtype.ext
    exact boundedNatList_map _ _ _
  right_inv values := by
    apply Subtype.ext
    exact map_boundedNatList _ _ _

@[expose] public def Guarded.boundedNatList (size bound : Nat) (predicate : List Nat → Prop)
    (length : ∀ values, predicate values → values.length = size)
    (bounded : ∀ values, predicate values → ∀ value ∈ values, value ≤ bound) :
    Guarded { values : List Nat // predicate values } :=
  (Guarded.fixedList (Index.fin size) (Guarded.total (Codec.finBinary (bound + 1)))
    (fun values => predicate (values.map Fin.val))
    (fun values proof => by simpa only [List.length_map] using length _ proof)).equiv
    (boundedNatListEquiv bound predicate bounded)

end Lynth.Finite
