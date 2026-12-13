module

public import Init.Data.List.FinRange
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Sum
public import Init.Data.List.TakeDrop
import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega

/-! Finite rows with optional payloads. Filtering preserves the allocation,
and empty payload types require no default inhabitant. -/

namespace Lynth.Finite

public structure Slots (α : Type) where
  size : Nat
  get : Fin size → Option α

@[expose] public def Slots.toList (slots : Slots α) : List α :=
  (List.finRange slots.size).filterMap slots.get

@[expose] public def Slots.ofFn {n : Nat} (values : Fin n → α) : Slots α :=
  ⟨n, fun i => some (values i)⟩

public theorem Slots.toList_ofFn {n : Nat} (values : Fin n → α) :
    (ofFn values).toList = List.ofFn values := by
  simp only [toList, ofFn, List.filterMap_eq_map']
  exact List.ofFn_eq_map.symm

@[expose] public def Slots.ofList (values : List α) : Slots α :=
  ofFn (fun i : Fin values.length => values[i.val])

public theorem Slots.toList_ofList (values : List α) : (ofList values).toList = values := by
  rw [ofList, toList_ofFn]
  exact List.ofFn_getElem

@[expose] public def Slots.map (function : α → β) (slots : Slots α) : Slots β :=
  ⟨slots.size, fun i => (slots.get i).map function⟩

public theorem Slots.toList_map (function : α → β) (slots : Slots α) :
    (slots.map function).toList = slots.toList.map function :=
  List.map_filterMap.symm

@[expose] public def Slots.filter (predicate : α → Bool) (slots : Slots α) : Slots α :=
  ⟨slots.size, fun i => (slots.get i).filter predicate⟩

public theorem Slots.toList_filter (predicate : α → Bool) (slots : Slots α) :
    (slots.filter predicate).toList = slots.toList.filter predicate :=
  List.filter_filterMap.symm

@[expose] public def Slots.filterMap (function : α → Option β) (slots : Slots α) : Slots β :=
  ⟨slots.size, fun i => (slots.get i).bind function⟩

public theorem Slots.toList_filterMap (function : α → Option β) (slots : Slots α) :
    (slots.filterMap function).toList = slots.toList.filterMap function :=
  List.filterMap_filterMap.symm

private def prefixAll {n : Nat} (predicate : Fin n → Bool) (i : Fin n) : Bool :=
  (List.finRange (i.val + 1)).all fun j => predicate ⟨j.val, by omega⟩

private theorem prefixAll_zero {n : Nat} (predicate : Fin (n + 1) → Bool) :
    prefixAll predicate 0 = predicate 0 := by
  simp [prefixAll, List.finRange_succ]

private theorem prefixAll_succ {n : Nat} (predicate : Fin (n + 1) → Bool) (i : Fin n) :
    prefixAll predicate i.succ =
      (predicate 0 && prefixAll (fun j => predicate j.succ) i) := by
  simp only [prefixAll, Fin.val_succ, List.finRange_succ, List.all_cons, List.all_map]
  rfl

private theorem filter_prefixAll {n : Nat} (predicate : Fin n → Bool) :
    (List.finRange n).filter (prefixAll predicate) =
      (List.finRange n).takeWhile predicate := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ]
    simp only [List.filter_cons, prefixAll_zero, List.filter_map, List.takeWhile_cons,
      List.takeWhile_map, Function.comp_def, prefixAll_succ]
    cases predicate 0 <;> simp [ih]

@[expose] public def Slots.takeWhile (predicate : α → Bool) (slots : Slots α) : Slots α where
  size := slots.size
  get i := if (List.finRange (i.val + 1)).all
      (fun j => (slots.get ⟨j.val, by omega⟩).all predicate) then slots.get i else none

public theorem Slots.toList_takeWhile (predicate : α → Bool) (slots : Slots α) :
    (slots.takeWhile predicate).toList = slots.toList.takeWhile predicate := by
  change (List.finRange slots.size).filterMap
    (fun i => if prefixAll (fun j => (slots.get j).all predicate) i then slots.get i else none) = _
  rw [Slots.toList, List.takeWhile_filterMap, ← filter_prefixAll, List.filterMap_filter]

@[expose] public def Slots.cons (head : α) (tail : Slots α) : Slots α where
  size := tail.size + 1
  get i := if h : i.val = 0 then some head
    else tail.get ⟨i.val - 1, by have := i.isLt; omega⟩

public theorem Slots.toList_cons (head : α) (tail : Slots α) :
    (tail.cons head).toList = head :: tail.toList := by
  dsimp only [toList, Slots.cons]
  rw [List.finRange_succ]
  simp [List.filterMap_map, Fin.val_succ]

@[expose] public def Slots.append (left right : Slots α) : Slots α where
  size := left.size + right.size
  get := Fin.addCases left.get right.get

private theorem finRange_add (n m : Nat) :
    List.finRange (n + m) = (List.finRange n).map (Fin.castAdd m) ++
      (List.finRange m).map (Fin.natAdd n) := by
  rw [List.finRange, List.ofFn_add]
  simp only [List.ofFn_eq_map]
  rfl

public theorem Slots.toList_append (left right : Slots α) :
    (left.append right).toList = left.toList ++ right.toList := by
  change (List.finRange (left.size + right.size)).filterMap
    (Fin.addCases left.get right.get) = _
  rw [finRange_add, List.filterMap_append]
  simp only [List.filterMap_map, Function.comp_def, Fin.addCases_left, Fin.addCases_right]
  rfl

@[expose] public def Slots.select (condition : Bool) (yes no : Slots α) : Slots α :=
  (yes.filter (fun _ => condition)).append (no.filter (fun _ => !condition))

public theorem Slots.toList_select (condition : Bool) (yes no : Slots α) :
    (Slots.select condition yes no).toList = bif condition then yes.toList else no.toList := by
  rw [Slots.select, Slots.toList_append, Slots.toList_filter, Slots.toList_filter]
  cases condition <;> simp

public theorem Slots.toList_conditional (proposition : Prop) [Decidable proposition]
    (yes no : Slots α) :
    (Slots.select (decide proposition) yes no).toList =
      if proposition then yes.toList else no.toList := by
  rw [Slots.toList_select]
  split <;> simp_all

@[expose] public def Slots.reverse (slots : Slots α) : Slots α :=
  ⟨slots.size, fun i => slots.get i.rev⟩

public theorem Slots.toList_reverse (slots : Slots α) :
    slots.reverse.toList = slots.toList.reverse := by
  simp only [Slots.toList, Slots.reverse, ← List.filterMap_reverse,
    List.finRange_reverse, List.filterMap_map, Function.comp_def]

private theorem all_filterMap (values : List ι) (rows : ι → Option α) (predicate : α → Bool) :
    (values.filterMap rows).all predicate = values.all (fun i => (rows i).all predicate) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    cases h : rows head <;> simp [h, ih]

public theorem Slots.all_toList (slots : Slots α) (predicate : α → Bool) :
    slots.toList.all predicate =
      (List.finRange slots.size).all (fun i => (slots.get i).all predicate) :=
  all_filterMap _ _ _

private theorem any_filterMap (values : List ι) (rows : ι → Option α) (predicate : α → Bool) :
    (values.filterMap rows).any predicate = values.any (fun i => (rows i).any predicate) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    cases h : rows head <;> simp [h, ih]

public theorem Slots.any_toList (slots : Slots α) (predicate : α → Bool) :
    slots.toList.any predicate =
      (List.finRange slots.size).any (fun i => (slots.get i).any predicate) :=
  any_filterMap _ _ _

private theorem foldl_filterMap (values : List ι) (rows : ι → Option α)
    (step : β → α → β) (initial : β) :
    (values.filterMap rows).foldl step initial =
      values.foldl (fun accumulator i => (rows i).elim accumulator (step accumulator)) initial := by
  induction values generalizing initial with
  | nil => rfl
  | cons head tail ih => cases h : rows head <;> simp [h, ih]

public theorem Slots.foldl_toList (slots : Slots α) (step : β → α → β) (initial : β) :
    slots.toList.foldl step initial = (List.finRange slots.size).foldl
      (fun accumulator i => (slots.get i).elim accumulator (step accumulator)) initial :=
  foldl_filterMap _ _ _ _

private theorem length_filterMap (values : List ι) (rows : ι → Option α) :
    (values.filterMap rows).length = (values.map fun i => (rows i).isSome.toNat).sum := by
  induction values with
  | nil => rfl
  | cons head tail ih => cases h : rows head <;> simp [h, ih, Nat.add_comm]

public theorem Slots.length_toList (slots : Slots α) :
    slots.toList.length = ((List.finRange slots.size).map fun i => (slots.get i).isSome.toNat).sum :=
  length_filterMap _ _

private theorem sum_filterMap (values : List ι) (rows : ι → Option Nat) :
    (values.filterMap rows).sum = (values.map fun i => (rows i).getD 0).sum := by
  induction values with
  | nil => rfl
  | cons head tail ih => cases h : rows head <;> simp [h, ih]

public theorem Slots.sum_toList (slots : Slots Nat) :
    slots.toList.sum = ((List.finRange slots.size).map fun i => (slots.get i).getD 0).sum :=
  sum_filterMap _ _

end Lynth.Finite
