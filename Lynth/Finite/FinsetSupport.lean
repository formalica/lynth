module

public import Lynth.Finite.FiniteSet
public import Lynth.Finite.Guarded
public import Lynth.Finite.SetSupport
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite set can be represented by membership bits for a metadata list
that contains every possible member. The list may be empty or have duplicates. -/

namespace Lynth.Finite.FinsetSupport

@[expose] public def within {α : Type} (support : List α) (values : Finset α) : Prop :=
  ∀ value ∈ values, value ∈ support

@[expose] public def select {α : Type} [DecidableEq α] (support : List α)
    (bits : BitVec support.length) : Finset α :=
  (support.filter fun value => bits.getLsbD (support.idxOf value)).toFinset

public theorem mem_select {α : Type} [DecidableEq α] (support : List α)
    (bits : BitVec support.length) (value : α) :
    value ∈ select support bits ↔ bits.getLsbD (support.idxOf value) = true := by
  simp only [select, List.mem_toFinset, List.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra absent
  have equal := List.idxOf_eq_length absent
  simp only [equal, BitVec.getLsbD_of_ge _ _ (Nat.le_refl _), Bool.false_eq_true] at h

public theorem bounded_select {α : Type} [DecidableEq α] (support : List α)
    (bits : BitVec support.length) : ∀ value ∈ select support bits, value ∈ support := by
  intro value member
  exact (List.mem_filter.mp (List.mem_toFinset.mp member)).1

public theorem bounded_list {α : Type} [DecidableEq α] (values : List α) :
    within values values.toFinset := fun _ h => List.mem_toFinset.mp h

public theorem bounded_sort {α : Type} [LinearOrder α] (values : Finset α) :
    within (values.sort (· ≤ ·)) values := fun _ h => (Finset.mem_sort _).mpr h

public theorem bounded_range (size : Nat) : within (List.range size) (Finset.range size) :=
  fun _ h => List.mem_range.mpr (Finset.mem_range.mp h)

public theorem bounded_singleton {α : Type} (value : α) :
    within [value] ({value} : Finset α) := fun _ h =>
  List.mem_singleton.mpr (Finset.mem_singleton.mp h)

public theorem bounded_empty {α : Type} : within ([] : List α) (∅ : Finset α) :=
  fun value h => (Finset.notMem_empty value h).elim

public theorem bounded_conditional {α : Type} (p : Prop) [Decidable p]
    (left right : Finset α) (xs ys : List α) (hl : within xs left) (hr : within ys right) :
    within (xs ++ ys) (if p then left else right) := by
  intro x h
  split at h
  · exact List.mem_append_left _ (hl x h)
  · exact List.mem_append_right _ (hr x h)

public theorem bounded_index {α : Type} (index : Index α) (values : Finset α) :
    within ((List.finRange index.size).map index.get) values :=
  SetSupport.indexed index (↑values : Set α)

public theorem bounded_filter {α : Type} (values : Finset α) (support : List α)
    (bounded : ∀ value ∈ values, value ∈ support) (p : α → Prop) [DecidablePred p] :
    ∀ value ∈ values.filter p, value ∈ support :=
  fun value h => bounded value (Finset.mem_filter.mp h).1

public theorem bounded_image {α β : Type} [DecidableEq β] (values : Finset α)
    (support : List α) (bounded : ∀ value ∈ values, value ∈ support) (f : α → β) :
    ∀ value ∈ values.image f, value ∈ support.map f := by
  rintro _ member
  obtain ⟨value, hv, rfl⟩ := Finset.mem_image.mp member
  exact List.mem_map_of_mem (bounded value hv)

public theorem bounded_insert {α : Type} [DecidableEq α] (value : α) (values : Finset α)
    (support : List α) (bounded : ∀ x ∈ values, x ∈ support) :
    ∀ x ∈ insert value values, x ∈ value :: support := by
  intro x member
  rcases Finset.mem_insert.mp member with rfl | member
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (bounded x member)

public theorem bounded_union {α : Type} [DecidableEq α] (left right : Finset α)
    (xs ys : List α) (hl : ∀ x ∈ left, x ∈ xs) (hr : ∀ x ∈ right, x ∈ ys) :
    ∀ x ∈ left ∪ right, x ∈ xs ++ ys :=
  fun x h => List.mem_append.mpr ((Finset.mem_union.mp h).imp (hl x) (hr x))

public theorem bounded_subset {α : Type} (values superset : Finset α) (support : List α)
    (subset : values ⊆ superset) (bounded : ∀ value ∈ superset, value ∈ support) :
    ∀ value ∈ values, value ∈ support := fun value h => bounded value (subset h)

public theorem bounded_inter_left {α : Type} [DecidableEq α] (left right : Finset α) :
    left ∩ right ⊆ left := Finset.inter_subset_left

public theorem bounded_inter_right {α : Type} [DecidableEq α] (left right : Finset α) :
    left ∩ right ⊆ right := Finset.inter_subset_right

public theorem bounded_difference {α : Type} [DecidableEq α] (left right : Finset α) :
    left \ right ⊆ left := Finset.sdiff_subset

public theorem forall_quantifier {α : Type} (values : Finset α) (support : List α)
    (bounded : within support values) (predicate : (x : α) → x ∈ values → Prop) :
    (∀ x (h : x ∈ values), predicate x h) ↔
      ∀ x ∈ support, ∀ h : x ∈ values, predicate x h :=
  ⟨fun h x _ hx => h x hx, fun h x hx => h x (bounded x hx) hx⟩

public theorem exists_quantifier {α : Type} (values : Finset α) (support : List α)
    (bounded : within support values) (predicate : α → Prop) :
    (∃ x, x ∈ values ∧ predicate x) ↔ ∃ x ∈ support, x ∈ values ∧ predicate x :=
  ⟨fun ⟨x, hx, hp⟩ => ⟨x, bounded x hx, hx, hp⟩, fun ⟨x, _, hx, hp⟩ => ⟨x, hx, hp⟩⟩

public theorem cardinality {α : Type} [DecidableEq α] (values : Finset α)
    (support : List α) (bounded : ∀ x ∈ values, x ∈ support)
    (predicate : α → Bool) (correct : ∀ x, predicate x = true ↔ x ∈ values) :
    values.card = (support.dedup.filter predicate).length := by
  rw [← Set.ncard_coe_finset]
  exact SetSupport.cardinality (↑values) support bounded predicate correct

public theorem sum_eq_filter {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (values : Finset α) (support : List α) (bounded : ∀ x ∈ values, x ∈ support)
    (function : α → β) (predicate : α → Bool) (correct : ∀ x, predicate x = true ↔ x ∈ values) :
    values.sum function = ((support.dedup.filter predicate).map function).sum := by
  have representation : values = (support.dedup.filter predicate).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_dedup, correct]
    exact ⟨fun h => ⟨bounded x h, h⟩, And.right⟩
  conv_lhs => rw [representation]
  exact List.sum_toFinset function ((List.nodup_dedup _).filter _)

public theorem sum_eq_fold {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (values : Finset α) (support : List α) (bounded : ∀ x ∈ values, x ∈ support)
    (function : α → β) (predicate : α → Bool) (correct : ∀ x, predicate x = true ↔ x ∈ values) :
    values.sum function =
      (support.dedup.filter predicate).foldl (fun total x => total + function x) 0 := by
  rw [sum_eq_filter values support bounded function predicate correct, List.sum_eq_foldl,
    List.foldl_map]

private theorem select_encode {α : Type} [DecidableEq α] (support : List α)
    (values : Finset α) (bounded : ∀ value ∈ values, value ∈ support) :
    select support (BVInput.pack fun i => decide (support.get i ∈ values)) = values := by
  ext value
  rw [mem_select]
  by_cases present : value ∈ support
  · have bound := List.idxOf_lt_length_of_mem present
    rw [BVInput.get_pack, dite_eq_left bound]
    have get : support.get ⟨support.idxOf value, bound⟩ = value := List.getElem_idxOf bound
    simpa only [get, decide_eq_true_eq]
  · have absent : value ∉ values := fun member => present (bounded value member)
    rw [List.idxOf_eq_length present, BitVec.getLsbD_of_ge _ _ (Nat.le_refl _)]
    simp [absent]

end Lynth.Finite.FinsetSupport

namespace Lynth.Finite

@[expose] public def Guarded.boundedFinset {α : Type} [DecidableEq α] (support : List α) :
    Guarded { values // FinsetSupport.within support values } where
  Raw := BitVec support.length
  codec := Codec.bitvec support.length
  valid _ := True
  value bits _ := ⟨FinsetSupport.select support bits, FinsetSupport.bounded_select support bits⟩
  encode values := BVInput.pack fun i => decide (support.get i ∈ values.val)
  valid_encode _ := True.intro
  roundtrip values := by
    apply Subtype.ext
    exact FinsetSupport.select_encode support values.val values.property

end Lynth.Finite
