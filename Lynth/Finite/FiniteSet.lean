module

public import Lynth.Finite.Index
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Disjoint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Dedup

/-! Finite sets use one membership bit per indexed value. The finite index
may contain duplicates; the support list counts each element only once. -/

namespace Lynth.Finite

-- A finite index supplies a computable equality test even when the element
-- type has no native equality instance, for example a finite function type.
@[expose] public def Index.decEq {α : Type} (index : Index α) : DecidableEq α :=
  fun left right =>
    if same : index.find left = index.find right then
      .isTrue ((index.eq_iff_find_eq left right).mpr same)
    else
      .isFalse (fun equal => same ((index.eq_iff_find_eq left right).mp equal))

public theorem Reflection.membershipConditional {α β : Type} [Membership α β]
    (condition : Prop) [Decidable condition] (yes no : β) (value : α) :
    value ∈ (if condition then yes else no) ↔
      (if condition then value ∈ yes else value ∈ no) := by
  split <;> rfl

@[expose] public def Index.elements {α : Type} [DecidableEq α] (index : Index α) : List α :=
  ((List.finRange index.size).map index.get).dedup

private theorem Index.mem_elements {α : Type} [DecidableEq α] (index : Index α) (value : α) :
    value ∈ index.elements := by
  apply List.mem_dedup.mpr
  exact List.mem_map.mpr ⟨index.find value, List.mem_finRange _, index.inverse value⟩

private theorem Index.nodup_elements {α : Type} [DecidableEq α] (index : Index α) :
    index.elements.Nodup := List.nodup_dedup _

@[expose] public def Index.selectFinset {α : Type} [DecidableEq α]
    (index : Index α) (predicate : α → Bool) : Finset α :=
  (index.elements.filter predicate).toFinset

public theorem Index.mem_selectFinset {α : Type} [DecidableEq α]
    (index : Index α) (predicate : α → Bool) (value : α) :
    value ∈ index.selectFinset predicate ↔ predicate value = true := by
  simp only [selectFinset, List.mem_toFinset, List.mem_filter]
  exact and_iff_right (index.mem_elements value)

private theorem Index.decide_mem_selectFinset {α : Type} [DecidableEq α]
    (index : Index α) (predicate : α → Bool) (value : α) :
    decide (value ∈ index.selectFinset predicate) = predicate value := by
  simp only [mem_selectFinset, Bool.decide_coe]

@[expose] public def Codec.finset {α : Type} [DecidableEq α] (index : Index α) : Codec (Finset α) where
  width := index.size
  encode values i := decide (index.get i ∈ values)
  decode bits := some (index.selectFinset (fun value => bits (index.find value)))
  roundtrip values := by
    apply congrArg some
    ext value
    simp only [Index.mem_selectFinset, index.inverse, decide_eq_true_eq]

public theorem Index.card_eq_filter {α : Type} [DecidableEq α]
    (index : Index α) (values : Finset α) :
    values.card = (index.elements.filter (fun value => decide (value ∈ values))).length := by
  have representation :
      values = (index.elements.filter (fun value => decide (value ∈ values))).toFinset := by
    ext value
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact (and_iff_right (index.mem_elements value)).symm
  calc
    values.card = (index.elements.filter (fun value => decide (value ∈ values))).toFinset.card :=
      congrArg Finset.card representation
    _ = _ := List.toFinset_card_of_nodup (index.nodup_elements.filter _)

public theorem Index.ncard_eq_filter {α : Type} [DecidableEq α]
    (index : Index α) (values : Set α) (predicate : α → Bool)
    (correct : ∀ value, predicate value = true ↔ value ∈ values) :
    values.ncard = (index.elements.filter predicate).length := by
  have representation : (↑(index.selectFinset predicate) : Set α) = values := by
    ext value
    simp only [Finset.mem_coe, Index.mem_selectFinset, correct]
  calc
    values.ncard = (↑(index.selectFinset predicate) : Set α).ncard :=
      congrArg Set.ncard representation.symm
    _ = (index.selectFinset predicate).card := Set.ncard_coe_finset _
    _ = _ := List.toFinset_card_of_nodup (index.nodup_elements.filter _)

public theorem Index.sum_eq_filter {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (index : Index α) (values : Finset α) (function : α → β) (predicate : α → Bool)
    (correct : ∀ value, predicate value = true ↔ value ∈ values) :
    values.sum function = ((index.elements.filter predicate).map function).sum := by
  have representation : values = (index.elements.filter predicate).toFinset := by
    ext value
    simp only [List.mem_toFinset, List.mem_filter, correct]
    exact (and_iff_right (index.mem_elements value)).symm
  rw [representation]
  exact List.sum_toFinset function (index.nodup_elements.filter _)

public theorem Index.sum_eq_fold {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (index : Index α) (values : Finset α) (function : α → β) (predicate : α → Bool)
    (correct : ∀ value, predicate value = true ↔ value ∈ values) :
    values.sum function =
      (index.elements.filter predicate).foldl (fun total value => total + function value) 0 := by
  rw [index.sum_eq_filter values function predicate correct, List.sum_eq_foldl,
    List.foldl_map]

end Lynth.Finite
