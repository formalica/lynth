module

public import Lynth.Finite.SlotsRead
import Init.Data.List.Zip
import Mathlib.Tactic.SimpRw

/-! Sequence operations retain metadata allocations. Optional reads require
no default payload, including when the element type is empty. -/

namespace Lynth.Finite

public theorem observe_listRead (observe : Option α → β) (values : List α) (ordinal : Nat) :
    (values.map (fun value => observe (some value))).getD ordinal (observe none) =
      observe values[ordinal]? := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases values[ordinal]? <;> rfl

private theorem observe_head_rows (items : List ι) (get : ι → Option α)
    (observe : Option α → β) :
    items.foldr (fun i rest => bif (get i).isSome then observe (get i) else rest)
      (observe none) = observe (items.filterMap get).head? := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases h : get item with
    | none =>
      simpa only [List.foldr_cons, List.filterMap_cons, h, Option.isSome_none,
        Bool.cond_false] using ih
    | some value =>
      simp only [List.foldr_cons, List.filterMap_cons, h, Option.isSome_some,
        Bool.cond_true, List.head?_cons]

public theorem Slots.observe_head_fold (slots : Slots α) (observe : Option α → β) :
    (List.finRange slots.size).reverse.foldl
      (fun rest i => bif (slots.get i).isSome then observe (slots.get i) else rest)
      (observe none) = observe slots.toList.head? := by
  rw [List.foldl_reverse]
  exact observe_head_rows _ slots.get observe

public theorem Slots.observe_last_fold (slots : Slots α) (observe : Option α → β) :
    (List.finRange slots.size).reverse.foldl
      (fun rest i => bif (slots.reverse.get i).isSome then observe (slots.reverse.get i) else rest)
      (observe none) = observe slots.toList.getLast? := by
  have result := Slots.observe_head_fold slots.reverse observe
  rw [Slots.toList_reverse, List.head?_reverse] at result
  simpa only [Slots.reverse] using result

private theorem rank_zero {n : Nat} (rows : Fin (n + 1) → Option α) :
    (Slots.mk (n + 1) rows).rank 0 = 0 := by
  simp [Slots.rank]

private theorem rank_succ {n : Nat} (rows : Fin (n + 1) → Option α) (i : Fin n) :
    (Slots.mk (n + 1) rows).rank i.succ =
      (rows 0).isSome.toNat + (Slots.mk n fun j => rows j.succ).rank i := by
  simp only [Slots.rank, Fin.val_succ, List.finRange_succ, List.map_cons,
    List.map_map, List.sum_cons]
  rfl

@[expose] public def Slots.getElem? (slots : Slots α) (ordinal : Nat) : Option α :=
  (List.finRange slots.size).foldr (fun i rest =>
    (slots.get i).elim rest (fun value =>
      if slots.rank i = ordinal then some value else rest)) none

public theorem Slots.getElem?_toList (slots : Slots α) (ordinal : Nat) :
    slots.getElem? ordinal = slots.toList[ordinal]? := by
  rcases slots with ⟨size, rows⟩
  induction size generalizing ordinal with
  | zero => simp [Slots.getElem?, Slots.toList]
  | succ n ih =>
    simp only [Slots.getElem?, Slots.toList, List.finRange_succ,
      List.foldr_cons, List.foldr_map, List.filterMap_cons, List.filterMap_map,
      Function.comp_def] at *
    cases h : rows 0 with
    | none =>
      simp only [h, Option.elim_none, rank_succ, Option.isSome_none,
        Bool.toNat_false, Nat.zero_add]
      exact ih (rows := fun j => rows j.succ) (ordinal := ordinal)
    | some value =>
      cases ordinal with
      | zero => simp [rank_zero]
      | succ ordinal =>
        simp only [h, Option.elim_some, rank_zero, Nat.zero_ne_add_one,
          ↓reduceIte, rank_succ, Option.isSome_some, Bool.toNat_true,
          Nat.add_comm 1, Nat.add_left_inj, List.getElem?_cons_succ]
        exact ih (rows := fun j => rows j.succ) (ordinal := ordinal)

@[expose] public def Slots.drop (count : Nat) (slots : Slots α) : Slots α :=
  ⟨slots.size, fun i => if slots.rank i < count then none else slots.get i⟩

public theorem Slots.toList_drop (count : Nat) (slots : Slots α) :
    (slots.drop count).toList = slots.toList.drop count := by
  rcases slots with ⟨size, rows⟩
  induction size generalizing count with
  | zero => simp [Slots.drop, Slots.toList]
  | succ n ih =>
    cases count with
    | zero => simp [Slots.drop]
    | succ count =>
      simp only [Slots.drop, Slots.toList, List.finRange_succ,
        List.filterMap_cons, List.filterMap_map, Function.comp_def,
        rank_zero, Nat.zero_lt_succ, ↓reduceIte, rank_succ]
      cases h : rows 0 with
      | none =>
          simpa [Slots.drop, Slots.toList, h] using
            ih (rows := fun j => rows j.succ) (count := count + 1)
      | some value =>
          simpa [Slots.drop, Slots.toList, h, Nat.add_comm 1] using
            ih (rows := fun j => rows j.succ) (count := count)

public theorem Slots.rank_drop (count : Nat) (slots : Slots α) (i : Fin slots.size) :
    (slots.drop count).rank i = slots.rank i - count := by
  rcases slots with ⟨size, rows⟩
  induction size generalizing count with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases count with
    | zero => simp [Slots.drop]
    | succ count =>
      induction i using Fin.cases with
      | zero => simp [Slots.drop, rank_zero]
      | succ i =>
        simp only [Slots.drop, rank_succ, rank_zero, Nat.zero_lt_succ,
          ↓reduceIte, Option.isSome_none, Bool.toNat_false, Nat.zero_add]
        cases h : rows 0 with
        | none =>
            have tailEq :
                (fun j : Fin n =>
                  if (Slots.mk (n + 1) rows).rank j.succ < count + 1 then none else rows j.succ) =
                (fun j : Fin n =>
                  if (Slots.mk n fun k => rows k.succ).rank j < count + 1 then none else rows j.succ) := by
              funext j
              rw [rank_succ]
              simp [Slots.drop, h]
            simpa [h, Slots.drop] using
              (congrArg (fun get : Fin n → Option α => (Slots.mk n get).rank i) tailEq).trans
              (ih (rows := fun j => rows j.succ) (count := count + 1) i)
        | some value =>
            have tailEq :
                (fun j : Fin n =>
                  if (Slots.mk (n + 1) rows).rank j.succ < count + 1 then none else rows j.succ) =
                (fun j : Fin n =>
                  if (Slots.mk n fun k => rows k.succ).rank j < count then none else rows j.succ) := by
              funext j
              rw [rank_succ]
              simp [Slots.drop, h, Nat.add_comm 1]
            simpa [h, Slots.drop, Nat.add_comm 1] using
              (congrArg (fun get : Fin n → Option α => (Slots.mk n get).rank i) tailEq).trans
                (ih (rows := fun j => rows j.succ) (count := count) i)

public theorem Slots.rank_map (function : α → β) (slots : Slots α) (i : Fin slots.size) :
    (slots.map function).rank i = slots.rank i := by
  simp [Slots.rank, Slots.map]

@[expose] public def Slots.take (count : Nat) (slots : Slots α) : Slots α :=
  ⟨slots.size, fun i => if slots.rank i < count then slots.get i else none⟩

public theorem Slots.toList_take (count : Nat) (slots : Slots α) :
    (slots.take count).toList = slots.toList.take count := by
  rcases slots with ⟨size, rows⟩
  induction size generalizing count with
  | zero => simp [Slots.take, Slots.toList]
  | succ n ih =>
    cases count with
    | zero => simp [Slots.take, Slots.toList]
    | succ count =>
      simp only [Slots.take, Slots.toList, List.finRange_succ,
        List.filterMap_cons, List.filterMap_map, Function.comp_def,
        rank_zero, Nat.zero_lt_succ, ↓reduceIte, rank_succ]
      cases h : rows 0 with
      | none =>
          simpa [Slots.take, Slots.toList, h] using
            ih (rows := fun j => rows j.succ) (count := count + 1)
      | some value =>
          simpa [Slots.take, Slots.toList, h, Nat.add_comm 1] using
            congrArg (List.cons value) (ih (rows := fun j => rows j.succ) (count := count))

private theorem enumerate (values : List α) (capacity : Nat) (bounded : values.length ≤ capacity) :
    (List.finRange capacity).filterMap (fun i => values[i.val]?) = values := by
  induction capacity generalizing values with
  | zero => have : values = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bounded)
            simp [this]
  | succ capacity ih =>
    cases values with
    | nil => simp
    | cons value values =>
      simpa [List.finRange_succ, List.filterMap_map, Function.comp_def] using
        congrArg (List.cons value) (ih values (Nat.le_of_succ_le_succ bounded))

@[expose] public def Slots.zip (left : Slots α) (right : Slots β) : Slots (α × β) :=
  ⟨left.size, fun i => (left.getElem? i.val).bind fun a =>
    (right.getElem? i.val).map fun b => (a, b)⟩

public theorem Slots.toList_zip (left : Slots α) (right : Slots β) :
    (left.zip right).toList = left.toList.zip right.toList := by
  change (List.finRange left.size).filterMap (fun i =>
    (left.getElem? i.val).bind fun a => (right.getElem? i.val).map fun b => (a, b)) = _
  simp_rw [Slots.getElem?_toList]
  change (List.finRange left.size).filterMap (fun i =>
    Option.bind (left.toList[i.val]?) (fun a => Option.map (Prod.mk a) (right.toList[i.val]?))) = _
  have lookup (i : Fin left.size) :
      (left.toList[i.val]?).bind (fun a => (right.toList[i.val]?).map (Prod.mk a)) =
        (left.toList.zip right.toList)[i.val]? := by
    rw [List.zip_eq_zipWith, List.getElem?_zipWith]
    cases left.toList[i.val]? <;> cases right.toList[i.val]? <;> rfl
  simp_rw [lookup]
  apply enumerate
  have bounded : left.toList.length ≤ left.size := by
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  exact Nat.le_trans (by simp only [List.length_zip]; exact Nat.min_le_left _ _) bounded

end Lynth.Finite
