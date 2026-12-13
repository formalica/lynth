module

public import Lynth.Finite.Slots
public import Lynth.Finite.Reflection
import Init.Data.List.Pairwise

/-! Pairwise list relations compare present rows in allocation order.
Filtering and repeated payloads retain their ordinary sequence semantics. -/

namespace Lynth.Finite

private theorem pairwise_finRange (relation : Fin n → Fin n → Prop) :
    (List.finRange n).Pairwise relation ↔
      ∀ i j, i.val < j.val → relation i j := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij
    simpa using
      h i.val j.val (by simpa using i.isLt) (by simpa using j.isLt) hij
  · intro h i j hi hj hij
    have hi' : i < n := by simpa using hi
    have hj' : j < n := by simpa using hj
    simpa using h ⟨i, hi'⟩ ⟨j, hj'⟩ hij

@[expose] public def Slots.pairwise (slots : Slots α) (relation : α → α → Bool) : Bool :=
  (List.finRange slots.size).all fun i =>
    (List.finRange slots.size).all fun j =>
      if i.val < j.val then
        (slots.get i).all fun a => (slots.get j).all fun b => relation a b
      else true

public theorem Slots.pairwise_toList (slots : Slots α) (relation : α → α → Bool) :
    slots.pairwise relation = Reflection.pairwise slots.toList relation := by
  apply Bool.eq_iff_iff.mpr
  rw [Reflection.pairwise_correct slots.toList (fun a b => relation a b = true) relation
    (fun _ _ => Iff.rfl)]
  rw [Slots.toList, List.pairwise_filterMap, pairwise_finRange]
  simp only [Slots.pairwise, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h i j hij a ha b hb
    have hp := h i j
    rw [ite_eq_left hij] at hp
    have hp' := (Option.all_eq_true _ _).mp hp a ha
    exact (Option.all_eq_true _ _).mp hp' b hb
  · intro h i j
    by_cases hij : i.val < j.val
    · rw [ite_eq_left hij]
      exact (Option.all_eq_true _ _).mpr fun a ha =>
        (Option.all_eq_true _ _).mpr fun b hb => h i j hij a ha b hb
    · simp only [ite_eq_right hij]

end Lynth.Finite
