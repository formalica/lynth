module

public import Lynth.Finite.SlotsEqual
import all Lynth.Finite.SlotsEqual
import Init.Data.List.Zip

/-! A predicate over a zip compares present rows at equal sequence ranks.
No default payload or intermediate optional indexed read is required. -/

namespace Lynth.Finite

private theorem at_rank (slots : Slots α) (i : Fin slots.size) (a : α)
    (present : slots.get i = some a) : slots.toList[slots.rank i]? = some a := by
  have row : (List.ofFn slots.get)[i.val]? = some (some a) :=
    List.getElem?_eq_some_iff.mpr ⟨by simpa using i.isLt,
      by simpa only [List.getElem_ofFn] using present⟩
  rw [rank_eq]
  simpa only [rows_toList] using position (List.ofFn slots.get) i.val a row

private theorem from_rank (slots : Slots α) (k : Nat) (a : α)
    (present : slots.toList[k]? = some a) :
    ∃ i : Fin slots.size, slots.get i = some a ∧ slots.rank i = k := by
  have row : ((List.ofFn slots.get).filterMap id)[k]? = some a := by
    simpa only [rows_toList] using present
  obtain ⟨i, hi, hr⟩ := coverage (List.ofFn slots.get) k a row
  obtain ⟨bounded, value⟩ := List.getElem?_eq_some_iff.mp hi
  have bound : i < slots.size := by simpa using bounded
  refine ⟨⟨i, bound⟩, ?_, ?_⟩
  · simpa only [List.getElem_ofFn] using value
  · simpa only [rank_eq] using hr

private theorem mem_zip (left : Slots α) (right : Slots β) (a : α) (b : β) :
    (a, b) ∈ left.toList.zip right.toList ↔
      ∃ i j, left.get i = some a ∧ right.get j = some b ∧ left.rank i = right.rank j := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, present⟩
    obtain ⟨hl, hr⟩ := List.getElem?_zip_eq_some.mp present
    obtain ⟨i, hi, hir⟩ := from_rank left k a hl
    obtain ⟨j, hj, hjr⟩ := from_rank right k b hr
    exact ⟨i, j, hi, hj, hir.trans hjr.symm⟩
  · rintro ⟨i, j, hi, hj, same⟩
    refine ⟨left.rank i, List.getElem?_zip_eq_some.mpr ⟨at_rank left i a hi, ?_⟩⟩
    rw [same]
    exact at_rank right j b hj

@[expose] public def Slots.allZip (left : Slots α) (right : Slots β)
    (predicate : α × β → Bool) : Bool :=
  (List.finRange left.size).all fun i =>
    (List.finRange right.size).all fun j =>
      bif left.rank i == right.rank j then
        (left.get i).all fun a => (right.get j).all fun b => predicate (a, b)
      else true

public theorem Slots.allZip_toList (left : Slots α) (right : Slots β)
    (predicate : α × β → Bool) :
    left.allZip right predicate = (left.toList.zip right.toList).all predicate := by
  apply Bool.eq_iff_iff.mpr
  simp only [Slots.allZip, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h pair member
    rcases pair with ⟨a, b⟩
    obtain ⟨i, j, hi, hj, same⟩ := (mem_zip left right a b).mp member
    have rows := h i j
    simp only [same, beq_self_eq_true, Bool.cond_true] at rows
    exact (Option.all_eq_true _ _).mp ((Option.all_eq_true _ _).mp rows a hi) b hj
  · intro h i j
    by_cases same : left.rank i = right.rank j
    · simp only [same, beq_self_eq_true, Bool.cond_true]
      exact (Option.all_eq_true _ _).mpr fun a ha =>
        (Option.all_eq_true _ _).mpr fun b hb =>
          h (a, b) ((mem_zip left right a b).mpr ⟨i, j, ha, hb, same⟩)
    · simp [same]

end Lynth.Finite
