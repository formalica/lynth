module

public import Lynth.Finite.BVWord

/-! Circuit folds over finite metadata containers. The generated encoder
traverses the container at runtime and composes primitive circuit semantics. -/

namespace Lynth.Finite.BVFold

open Std.Tactic.BVDecide

@[expose] public def allList {α : Type} (values : List α) (row : α → BVExpr 1) : BVExpr 1 :=
  values.foldr (fun value rest => .bin (row value) .and rest) (.const 1)

public theorem eval_allList {α : Type} (assign : BVExpr.Assignment)
    (values : List α) (row : α → BVExpr 1) (predicate : α → Bool)
    (h : ∀ value, (row value).eval assign = BitVec.ofBool (predicate value)) :
    (allList values row).eval assign = BitVec.ofBool (values.all predicate) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    simp only [allList, List.foldr_cons, BVExpr.eval_bin, BVBinOp.eval_and] at *
    rw [h, ih]
    exact BitVec.ofBool_and_ofBool

@[expose] public def anyList {α : Type} (values : List α) (row : α → BVExpr 1) : BVExpr 1 :=
  values.foldr (fun value rest => .bin (row value) .or rest) (.const 0)

public theorem eval_anyList {α : Type} (assign : BVExpr.Assignment)
    (values : List α) (row : α → BVExpr 1) (predicate : α → Bool)
    (h : ∀ value, (row value).eval assign = BitVec.ofBool (predicate value)) :
    (anyList values row).eval assign = BitVec.ofBool (values.any predicate) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    simp only [anyList, List.foldr_cons, BVExpr.eval_bin, BVBinOp.eval_or] at *
    rw [h, ih]
    exact BitVec.ofBool_or_ofBool

/-- Every Boolean accumulator step is a two-row table. Its rows may contain
arbitrary composed symbolic computations; they are not independent atoms. -/
@[expose] public def foldList {α : Type} (values : List α)
    (whenFalse whenTrue : α → BVExpr 1) (initial : BVExpr 1) : BVExpr 1 :=
  values.foldl (fun accumulator value =>
    BVWord.select accumulator (whenTrue value) (whenFalse value)) initial

public theorem eval_foldList {α : Type} (assign : BVExpr.Assignment)
    (values : List α) (whenFalse whenTrue : α → BVExpr 1) (initial : BVExpr 1)
    (step : Bool → α → Bool) (value : Bool)
    (hf : ∀ item, (whenFalse item).eval assign = BitVec.ofBool (step false item))
    (ht : ∀ item, (whenTrue item).eval assign = BitVec.ofBool (step true item))
    (hi : initial.eval assign = BitVec.ofBool value) :
    (foldList values whenFalse whenTrue initial).eval assign =
      BitVec.ofBool (values.foldl step value) := by
  induction values generalizing initial value with
  | nil => exact hi
  | cons head tail ih =>
    apply ih
    have h := BVWord.eval_booleanSelect assign initial (whenTrue head) (whenFalse head)
      value (step true head) (step false head) hi (ht head) (hf head)
    cases value <;> exact h

end Lynth.Finite.BVFold
