module

public import Lynth.Finite.FiniteSet
import Mathlib.Data.List.Dedup

/-! A finite support suffices for cardinality; the entire element type need
not be finite. Support lists may overapproximate the set and contain duplicates. -/

namespace Lynth.Finite.SetSupport

public theorem cardinality {α : Type} [DecidableEq α]
    (values : Set α) (support : List α) (bounded : ∀ x ∈ values, x ∈ support)
    (predicate : α → Bool) (correct : ∀ x, predicate x = true ↔ x ∈ values) :
    values.ncard = (support.dedup.filter predicate).length := by
  have representation : (↑((support.dedup.filter predicate).toFinset) : Set α) = values := by
    ext value
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_dedup]
    exact ⟨fun h => (correct value).mp h.2,
      fun h => ⟨bounded value h, (correct value).mpr h⟩⟩
  calc
    values.ncard = (↑((support.dedup.filter predicate).toFinset) : Set α).ncard :=
      congrArg Set.ncard representation.symm
    _ = (support.dedup.filter predicate).toFinset.card := Set.ncard_coe_finset _
    _ = _ := List.toFinset_card_of_nodup ((List.nodup_dedup support).filter _)

public theorem indexed {α : Type} (index : Index α) (values : Set α) :
    ∀ x ∈ values, x ∈ (List.finRange index.size).map index.get := by
  intro x _
  exact List.mem_map.mpr ⟨index.find x, List.mem_finRange _, index.inverse x⟩

public theorem image {α β : Type} (values : Set α) (support : List α)
    (bounded : ∀ x ∈ values, x ∈ support) (function : α → β) :
    ∀ y ∈ function '' values, y ∈ support.map function := by
  rintro _ ⟨x, hx, rfl⟩
  exact List.mem_map.mpr ⟨x, bounded x hx, rfl⟩

public theorem range {α β : Type} (index : Index α) (function : α → β) :
    ∀ y ∈ Set.range function,
      y ∈ (List.finRange index.size).map (fun i => function (index.get i)) := by
  rintro _ ⟨x, rfl⟩
  exact List.mem_map.mpr ⟨index.find x, List.mem_finRange _, by rw [index.inverse]⟩

public theorem union {α : Type} (left right : Set α) (xs ys : List α)
    (hl : ∀ x ∈ left, x ∈ xs) (hr : ∀ x ∈ right, x ∈ ys) :
    ∀ x ∈ left ∪ right, x ∈ xs ++ ys := by
  intro x h
  exact List.mem_append.mpr (h.elim (fun h => Or.inl (hl x h)) (fun h => Or.inr (hr x h)))

public theorem interLeft {α : Type} (left right : Set α) (support : List α)
    (bounded : ∀ x ∈ left, x ∈ support) : ∀ x ∈ left ∩ right, x ∈ support :=
  fun x member => bounded x member.1

public theorem interRight {α : Type} (left right : Set α) (support : List α)
    (bounded : ∀ x ∈ right, x ∈ support) : ∀ x ∈ left ∩ right, x ∈ support :=
  fun x member => bounded x member.2

public theorem difference {α : Type} (left right : Set α) (support : List α)
    (bounded : ∀ x ∈ left, x ∈ support) : ∀ x ∈ left \ right, x ∈ support :=
  fun x member => bounded x member.1

public theorem insert {α : Type} (value : α) (values : Set α) (support : List α)
    (bounded : ∀ x ∈ values, x ∈ support) : ∀ x ∈ Set.insert value values, x ∈ value :: support := by
  intro x member
  rcases member with equal | member
  · exact List.mem_cons.mpr (.inl equal)
  · exact List.mem_cons.mpr (.inr (bounded x member))

public theorem singleton {α : Type} (value : α) :
    ∀ x ∈ ({value} : Set α), x ∈ [value] := by
  intro x member
  exact List.mem_singleton.mpr (Set.mem_singleton_iff.mp member)

public theorem empty {α : Type} : ∀ x ∈ (∅ : Set α), x ∈ ([] : List α) :=
  fun _ member => False.elim member

public theorem conditional {α : Type} (condition : Prop) [Decidable condition]
    (left right : Set α) (xs ys : List α)
    (hl : ∀ x ∈ left, x ∈ xs) (hr : ∀ x ∈ right, x ∈ ys) :
    ∀ x ∈ (if condition then left else right), x ∈ xs ++ ys := by
  intro x member
  by_cases h : condition
  · exact List.mem_append.mpr (.inl (hl x (by simpa only [ite_eq_left h] using member)))
  · exact List.mem_append.mpr (.inr (hr x (by simpa only [ite_eq_right h] using member)))

public theorem exists_quantifier {α : Type} (values : Set α) (support : List α)
    (bounded : ∀ x ∈ values, x ∈ support) (predicate : α → Prop) :
    (∃ x, x ∈ values ∧ predicate x) ↔ ∃ x ∈ support, x ∈ values ∧ predicate x := by
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, bounded x hx, hx, hp⟩
  · rintro ⟨x, _, hx, hp⟩
    exact ⟨x, hx, hp⟩

public theorem forall_quantifier {α : Type} (values : Set α) (support : List α)
    (bounded : ∀ x ∈ values, x ∈ support)
    (predicate : (x : α) → x ∈ values → Prop) :
    (∀ x (h : x ∈ values), predicate x h) ↔
      ∀ x ∈ support, ∀ h : x ∈ values, predicate x h := by
  constructor
  · intro h x _ member
    exact h x member
  · intro h x member
    exact h x (bounded x member) member

end Lynth.Finite.SetSupport
