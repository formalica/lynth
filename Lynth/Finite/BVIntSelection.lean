module

public import Lynth.Finite.BVSelection
public import Lynth.Finite.BVInt

/-! Exact signed selection folds. Sign extension preserves every row and
its fallback value at the maximum input width, including negative values. -/

namespace Lynth.Finite.BVIntFold
open Std.Tactic.BVDecide

open BVNatFold (selectionWidth)

private theorem width_le_fold {size : Nat} (widths : Fin size → Nat)
    (items : List (Fin size)) (i : Fin size) (hi : i ∈ items) :
    widths i ≤ items.foldr (fun i rest => max (widths i) rest) 0 := by
  induction items with
  | nil => simp at hi
  | cons head tail ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hi) (Nat.le_max_right _ _)

@[expose] public def selection (size : Nat) (widths : Fin size → Nat)
    (conditions : Fin size → BVExpr 1) (rows : (i : Fin size) → BVExpr (widths i))
    (fallback : BVExpr w) : BVExpr (selectionWidth size widths w) :=
  let width := selectionWidth size widths w
  (List.finRange size).foldr (fun i rest =>
    BVWord.select (conditions i) (BVInt.signResize width (rows i)) rest)
    (BVInt.signResize width fallback)

private theorem eval_selectionFold {size width : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (conditions : Fin size → BVExpr 1)
    (rows : (i : Fin size) → BVExpr (widths i)) (items : List (Fin size))
    (initial : BVExpr width) (value : Int) (present : Fin size → Bool)
    (values : Fin size → Int)
    (bound : ∀ i, widths i ≤ width)
    (hp : ∀ i, (conditions i).eval assign = BitVec.ofBool (present i))
    (hv : ∀ i, ((rows i).eval assign).toInt = values i)
    (hi : (initial.eval assign).toInt = value) :
    ((items.foldr (fun i rest =>
      BVWord.select (conditions i) (BVInt.signResize width (rows i)) rest) initial).eval assign).toInt =
      items.foldr (fun i rest => bif present i then values i else rest) value := by
  induction items with
  | nil => exact hi
  | cons head tail ih =>
    simp only [List.foldr_cons, BVWord.eval_select, hp, BitVec.getLsbD_ofBool]
    cases present head
    · exact ih
    · simp only [decide_true, Bool.true_and, Bool.cond_true]
      rw [BVInt.eval_signResize, BitVec.toInt_signExtend_of_le (bound head), hv]

public theorem eval_selection {size w : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (conditions : Fin size → BVExpr 1)
    (rows : (i : Fin size) → BVExpr (widths i)) (fallback : BVExpr w)
    (present : Fin size → Bool) (values : Fin size → Int) (default : Int)
    (hp : ∀ i, (conditions i).eval assign = BitVec.ofBool (present i))
    (hv : ∀ i, ((rows i).eval assign).toInt = values i)
    (hd : (fallback.eval assign).toInt = default) :
    ((selection size widths conditions rows fallback).eval assign).toInt =
      (List.finRange size).foldr (fun i rest => bif present i then values i else rest) default := by
  apply eval_selectionFold assign widths conditions rows (List.finRange size)
  · intro i
    exact Nat.le_trans (width_le_fold widths _ i (List.mem_finRange i)) (Nat.le_max_right _ _)
  · exact hp
  · exact hv
  · have hbound : w ≤ selectionWidth size widths w := Nat.le_max_left _ _
    rw [BVInt.eval_signResize, BitVec.toInt_signExtend_of_le hbound, hd]

end Lynth.Finite.BVIntFold

