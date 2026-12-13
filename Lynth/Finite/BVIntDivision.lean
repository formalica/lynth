module

public import Lynth.Finite.BVInt
import all Lynth.Arith.Shared.IntSemantics

/-! Compositional Euclidean division. Each operator consumes existing syntax
words and has one reusable semantic theorem, so nesting does not expand the
source operands again. Lean's remainder and divisor-zero conventions are
preserved. -/

namespace Lynth.Finite.BVInt

open Std.Tactic.BVDecide Lynth.Arith.Shared

private theorem eval_ifZero {w wy wn : Nat} (assign : BVExpr.Assignment) (source : BVExpr w)
    (yes : BVExpr wy) (no : BVExpr wn) :
    ((select (equal source (fromNat (BVWord.natural 0))) yes no).eval assign).toInt =
      if (source.eval assign).toInt = 0 then (yes.eval assign).toInt
      else (no.eval assign).toInt := by
  rw [eval_select assign _ _ _ (decide ((source.eval assign).toInt = 0))
    (eval_equal assign source _ _ 0 rfl (by rw [eval_fromNat, BVWord.eval_natural]; rfl))]
  simp only [Bool.cond_eq_ite, decide_eq_true_eq]

private theorem eval_ifNegative {w wy wn : Nat} (assign : BVExpr.Assignment) (source : BVExpr w)
    (yes : BVExpr wy) (no : BVExpr wn) :
    ((select (less source (fromNat (BVWord.natural 0))) yes no).eval assign).toInt =
      if (source.eval assign).toInt < 0 then (yes.eval assign).toInt
      else (no.eval assign).toInt := by
  rw [eval_select assign _ _ _ (decide ((source.eval assign).toInt < 0))
    (eval_less assign source _ _ 0 rfl (by rw [eval_fromNat, BVWord.eval_natural]; rfl))]
  simp only [Bool.cond_eq_ite, decide_eq_true_eq]

private theorem eval_naturalIfNegative {w wy wn : Nat} (assign : BVExpr.Assignment)
    (source : BVExpr w) (yes : BVExpr wy) (no : BVExpr wn) :
    ((BVWord.natSelect (less source (fromNat (BVWord.natural 0))) yes no).eval assign).toNat =
      if (source.eval assign).toInt < 0 then (yes.eval assign).toNat
      else (no.eval assign).toNat := by
  rw [BVWord.eval_natSelect assign _ _ _ (decide ((source.eval assign).toInt < 0))
    (eval_less assign source _ _ 0 rfl (by rw [eval_fromNat, BVWord.eval_natural]; rfl))]
  simp only [Bool.cond_eq_ite, decide_eq_true_eq]

@[expose] public def ediv {wa wb : Nat} (a : BVExpr wa) (b : BVExpr wb) :=
  let zero := fromNat (BVWord.natural 0)
  let one := fromNat (BVWord.natural 1)
  let denominator := natAbs b
  let belowZero := toNat (binary .sub (negative a) one)
  let numerator := BVWord.natSelect (less a zero) belowZero (toNat a)
  let divided := BVWord.natBinary .div numerator denominator
  let magnitude := fromNat (BVWord.natSelect (less a zero)
    (BVWord.natBinary .add divided (BVWord.natural 1)) divided)
  select (equal b zero) zero
    (select (less a zero)
      (select (less b zero) magnitude (negative magnitude))
      (select (less b zero) (negative magnitude) magnitude))

public theorem eval_ediv {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) :
    ((ediv a b).eval assign).toInt = (a.eval assign).toInt / (b.eval assign).toInt := by
  rw [← edivExpansion_eq]
  simp only [ediv, edivExpansion, eval_ifZero, eval_ifNegative,
    eval_negative, eval_fromNat, eval_toNat,
    eval_natAbs, eval_binary, BVWord.eval_natBinary, BVWord.eval_natural,
    eval_naturalIfNegative, IntBinOp.eval, NatBinOp.eval]
  by_cases negativeA : (a.eval assign).toInt < 0 <;> simp only [negativeA, ↓reduceIte] <;> rfl

@[expose] public def emod {wa wb : Nat} (a : BVExpr wa) (b : BVExpr wb) :=
  let zero := fromNat (BVWord.natural 0)
  let one := fromNat (BVWord.natural 1)
  let denominator := natAbs b
  let belowZero := toNat (binary .sub (negative a) one)
  let numerator := BVWord.natSelect (less a zero) belowZero (toNat a)
  let remainder := BVWord.natBinary .mod numerator denominator
  select (less a zero)
    (binary .sub (fromNat denominator)
      (fromNat (BVWord.natBinary .add remainder (BVWord.natural 1))))
    (fromNat remainder)

public theorem eval_emod {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) :
    ((emod a b).eval assign).toInt = (a.eval assign).toInt % (b.eval assign).toInt := by
  rw [← emodExpansion_eq]
  simp only [emod, emodExpansion, eval_ifNegative, eval_fromNat, eval_binary, BVWord.eval_natBinary,
    eval_toNat, eval_negative, eval_natAbs, BVWord.eval_natural, eval_naturalIfNegative,
    IntBinOp.eval, NatBinOp.eval]
  by_cases negativeA : (a.eval assign).toInt < 0 <;> simp only [negativeA, ↓reduceIte] <;> rfl

end Lynth.Finite.BVInt
