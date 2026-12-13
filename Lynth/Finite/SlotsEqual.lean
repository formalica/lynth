module

public import Lynth.Finite.Slots
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega

/-! Equality of finite list allocations. Present rows with the same prefix
rank denote the same sequence position, including filtered and duplicate rows. -/

namespace Lynth.Finite

private def rowRank (rows : List (Option α)) (i : Nat) : Nat :=
  ((rows.take i).filterMap id).length

private theorem position (rows : List (Option α)) (i : Nat) (a : α)
    (h : rows[i]? = some (some a)) :
    (rows.filterMap id)[rowRank rows i]? = some a := by
  induction rows generalizing i with
  | nil => simp at h
  | cons head tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst head
      simp [rowRank]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      cases head <;> simpa [rowRank] using ih i h

private theorem coverage (rows : List (Option α)) (k : Nat) (a : α)
    (h : (rows.filterMap id)[k]? = some a) :
    ∃ i, rows[i]? = some (some a) ∧ rowRank rows i = k := by
  induction rows generalizing k with
  | nil => simp at h
  | cons head tail ih =>
    cases head with
    | none =>
      simp only [List.filterMap_cons, id_eq] at h
      obtain ⟨i, hi, hk⟩ := ih k h
      exact ⟨i + 1, by simpa using hi, by simpa [rowRank] using hk⟩
    | some b =>
      cases k with
      | zero =>
        simp only [List.filterMap_cons, id_eq, List.getElem?_cons_zero,
          Option.some.injEq] at h
        subst b
        exact ⟨0, by simp, by simp [rowRank]⟩
      | succ k =>
        simp only [List.filterMap_cons, id_eq, List.getElem?_cons_succ] at h
        obtain ⟨i, hi, hk⟩ := ih k h
        exact ⟨i + 1, by simpa using hi, by simpa [rowRank] using congrArg Nat.succ hk⟩

private theorem equivalent (left right : List (Option α)) :
    left.filterMap id = right.filterMap id ↔
      (left.filterMap id).length = (right.filterMap id).length ∧
      (∀ i j a b, left[i]? = some (some a) → right[j]? = some (some b) →
        rowRank left i = rowRank right j → a = b) := by
  constructor
  · intro h
    refine ⟨congrArg List.length h, ?_⟩
    intro i j a b hi hj hr
    have ha := position left i a hi
    have hb := position right j b hj
    rw [h, hr, hb] at ha
    exact Option.some.inj ha.symm
  · rintro ⟨hl, h⟩
    apply List.ext_getElem hl
    intro k hk hk'
    obtain ⟨i, hi, hir⟩ := coverage left k (left.filterMap id)[k] (by simp)
    obtain ⟨j, hj, hjr⟩ := coverage right k (right.filterMap id)[k] (by simp)
    exact h i j _ _ hi hj (hir.trans hjr.symm)


private theorem take_ofFn_prefix {n : Nat} (rows : Fin n → α) (i : Fin n) :
    (List.ofFn rows).take i.val =
      (List.finRange i.val).map (fun j => rows ⟨j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp [Nat.le_of_lt i.isLt]
  · intro k hk hk'
    simp only [List.getElem_take, List.getElem_ofFn, List.getElem_map,
      List.getElem_finRange]
    rfl

@[expose] public def Slots.rank (slots : Slots α) (i : Fin slots.size) : Nat :=
  ((List.finRange i.val).map fun j =>
    (slots.get ⟨j.val, by omega⟩).isSome.toNat).sum

private theorem rows_toList (slots : Slots α) :
    (List.ofFn slots.get).filterMap id = slots.toList := by
  rw [List.ofFn_eq_map, List.filterMap_map]
  rfl

private theorem countRows (rows : List (Option α)) :
    (rows.filterMap id).length = (rows.map fun row => row.isSome.toNat).sum := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    simp only [id_eq] at ih ⊢
    cases head <;> simp [ih, Nat.add_comm]

private theorem rank_eq (slots : Slots α) (i : Fin slots.size) :
    Slots.rank slots i = rowRank (List.ofFn slots.get) i.val := by
  unfold Slots.rank rowRank
  rw [take_ofFn_prefix, countRows, List.map_map]
  rfl

@[expose] public def Slots.equal [DecidableEq α] (left right : Slots α) : Bool :=
  decide (left.toList.length = right.toList.length) &&
    (List.finRange left.size).all fun i =>
      (List.finRange right.size).all fun j =>
        (left.get i).all fun a => (right.get j).all fun b =>
          decide (Slots.rank left i = Slots.rank right j → a = b)

public theorem Slots.equal_correct [DecidableEq α] (left right : Slots α) :
    Slots.equal left right = true ↔ left.toList = right.toList := by
  rw [← rows_toList left, ← rows_toList right, equivalent]
  simp only [Slots.equal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, Option.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨by simpa only [rows_toList] using hl, ?_⟩
    intro i j a b hi hj hr
    obtain ⟨hi', hie⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', hje⟩ := List.getElem?_eq_some_iff.mp hj
    have hiBound : i < left.size := by simpa using hi'
    have hjBound : j < right.size := by simpa using hj'
    simp only [List.getElem_ofFn] at hie hje
    exact h ⟨i, hiBound⟩ ⟨j, hjBound⟩ a (by simpa using hie) b
      (by simpa using hje) (by simpa only [rank_eq] using hr)
  · rintro ⟨hl, h⟩
    refine ⟨by simpa only [rows_toList] using hl, ?_⟩
    intro i j a hi b hj hr
    apply h i.val j.val a b
    · exact List.getElem?_eq_some_iff.mpr ⟨by simpa using i.isLt,
        by simpa only [List.getElem_ofFn] using hi⟩
    · exact List.getElem?_eq_some_iff.mpr ⟨by simpa using j.isLt,
        by simpa only [List.getElem_ofFn] using hj⟩
    · simpa only [rank_eq] using hr

end Lynth.Finite
