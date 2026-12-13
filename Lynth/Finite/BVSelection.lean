module

public import Lynth.Finite.BVFold
public import Lynth.Finite.BVNatFold

/-! Verified selection folds. Heterogeneous natural rows are widened once
and selected without overflow; fixed-width rows keep their original width. -/

namespace Lynth.Finite.BVNatFold
open Std.Tactic.BVDecide

@[expose] public def selectionWidth (size : Nat) (widths : Fin size → Nat)
    (fallbackWidth : Nat) : Nat :=
  max fallbackWidth ((List.finRange size).foldr (fun i rest => max (widths i) rest) 0)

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
    BVWord.select (conditions i) (BVWord.resize width (rows i)) rest)
    (BVWord.resize width fallback)

private theorem eval_selectionFold {size width : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (conditions : Fin size → BVExpr 1)
    (rows : (i : Fin size) → BVExpr (widths i)) (items : List (Fin size))
    (initial : BVExpr width) (value : Nat) (present : Fin size → Bool)
    (values : Fin size → Nat)
    (bound : ∀ i, widths i ≤ width)
    (hp : ∀ i, (conditions i).eval assign = BitVec.ofBool (present i))
    (hv : ∀ i, ((rows i).eval assign).toNat = values i)
    (hi : (initial.eval assign).toNat = value) :
    ((items.foldr (fun i rest =>
      BVWord.select (conditions i) (BVWord.resize width (rows i)) rest) initial).eval assign).toNat =
      items.foldr (fun i rest => bif present i then values i else rest) value := by
  induction items with
  | nil => exact hi
  | cons head tail ih =>
    simp only [List.foldr_cons, BVWord.eval_select, hp, BitVec.getLsbD_ofBool]
    cases present head
    · exact ih
    · simp only [decide_true, Bool.true_and, Bool.cond_true]
      rw [BVWord.eval_resize, BitVec.toNat_setWidth_of_le (bound head), hv]

public theorem eval_selection {size w : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (conditions : Fin size → BVExpr 1)
    (rows : (i : Fin size) → BVExpr (widths i)) (fallback : BVExpr w)
    (present : Fin size → Bool) (values : Fin size → Nat) (default : Nat)
    (hp : ∀ i, (conditions i).eval assign = BitVec.ofBool (present i))
    (hv : ∀ i, ((rows i).eval assign).toNat = values i)
    (hd : (fallback.eval assign).toNat = default) :
    ((selection size widths conditions rows fallback).eval assign).toNat =
      (List.finRange size).foldr (fun i rest => bif present i then values i else rest) default := by
  apply eval_selectionFold assign widths conditions rows (List.finRange size)
  · intro i
    exact Nat.le_trans (width_le_fold widths _ i (List.mem_finRange i)) (Nat.le_max_right _ _)
  · exact hp
  · exact hv
  · have hbound : w ≤ selectionWidth size widths w := Nat.le_max_left _ _
    rw [BVWord.eval_resize, BitVec.toNat_setWidth_of_le hbound, hd]

end Lynth.Finite.BVNatFold

namespace Lynth.Finite.BVFold
open Std.Tactic.BVDecide

@[expose] public def selectionList (items : List ι) (conditions : ι → BVExpr 1)
    (rows : ι → BVExpr w) (fallback : BVExpr w) : BVExpr w :=
  items.foldr (fun i rest => BVWord.select (conditions i) (rows i) rest) fallback

public theorem eval_selectionList (assign : BVExpr.Assignment)
    (items : List ι) (conditions : ι → BVExpr 1) (rows : ι → BVExpr w)
    (fallback : BVExpr w) (present : ι → Bool) (values : ι → BitVec w)
    (default : BitVec w)
    (hp : ∀ i, (conditions i).eval assign = BitVec.ofBool (present i))
    (hv : ∀ i, (rows i).eval assign = values i)
    (hd : fallback.eval assign = default) :
    (selectionList items conditions rows fallback).eval assign =
      items.foldr (fun i rest => bif present i then values i else rest) default := by
  induction items with
  | nil => exact hd
  | cons head tail ih =>
    simp only [selectionList, List.foldr_cons, BVWord.eval_select, hp,
      BitVec.getLsbD_ofBool, hv] at *
    cases present head
    · exact ih
    · rfl

public theorem eval_selectionBool (assign : BVExpr.Assignment)
    (items : List ι) (conditions rows : ι → BVExpr 1)
    (fallback : BVExpr 1) (present values : ι → Bool) (default : Bool)
    (hp : ∀ i, (conditions i).eval assign = BitVec.ofBool (present i))
    (hv : ∀ i, (rows i).eval assign = BitVec.ofBool (values i))
    (hd : fallback.eval assign = BitVec.ofBool default) :
    (selectionList items conditions rows fallback).eval assign = BitVec.ofBool
      (items.foldr (fun i rest => bif present i then values i else rest) default) := by
  induction items with
  | nil => exact hd
  | cons head tail ih =>
    simp only [selectionList, List.foldr_cons, BVWord.eval_select, hp,
      BitVec.getLsbD_ofBool, hv] at *
    cases present head
    · exact ih
    · rfl

end Lynth.Finite.BVFold
