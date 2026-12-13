module

public import Lynth.Finite.BVWord
public import Lynth.Arith.Shared.IntWord
import Lean.Elab.Tactic.Omega

/-! Signed word operations in Std's verified bitblaster language. -/

namespace Lynth.Finite.BVInt

open Std.Tactic.BVDecide Lynth.Arith.Shared

@[expose] public def signResize (k : Nat) (a : BVExpr w) : BVExpr k :=
  BVWord.select (BVWord.bit (w - 1) a)
    (.un .not (BVWord.resize k (.un .not a))) (BVWord.resize k a)

public theorem eval_signResize (assign : BVExpr.Assignment) (k : Nat) (a : BVExpr w) :
    (signResize k a).eval assign = (a.eval assign).signExtend k := by
  rw [signResize, BVWord.eval_select, BVWord.eval_bit]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  rw [← BitVec.msb_eq_getLsbD_last]
  cases hs : (a.eval assign).msb
  · simp only [Bool.cond_false, BVWord.eval_resize]
    exact (BitVec.signExtend_eq_setWidth_of_msb_false hs).symm
  · simp only [Bool.cond_true, BVExpr.eval_un, BVUnOp.eval_not, BVWord.eval_resize]
    exact (BitVec.signExtend_eq_not_setWidth_not_of_msb_true hs).symm

@[expose] public def fromNat (a : BVExpr w) : BVExpr (w + 1) := BVWord.resize (w + 1) a

public theorem eval_fromNat (assign : BVExpr.Assignment) (a : BVExpr w) :
    ((fromNat a).eval assign).toInt = ((a.eval assign).toNat : Int) := by
  rw [fromNat, BVWord.eval_resize]
  exact IntWord.value_ofNat ⟨w, a.eval assign⟩

@[expose] public def negative (a : BVExpr w) : BVExpr (w + 1) :=
  BVWord.subtract (.const 0) (signResize (w + 1) a)

public theorem eval_negative (assign : BVExpr.Assignment) (a : BVExpr w) :
    ((negative a).eval assign).toInt = -(a.eval assign).toInt := by
  rw [negative, BVWord.eval_subtract, BVExpr.eval_const, eval_signResize]
  exact (congrArg BitVec.toInt (BitVec.zero_sub (x := (a.eval assign).signExtend (w + 1)))).trans
    (IntWord.value_neg ⟨w, a.eval assign⟩)

@[expose] public def width (op : IntBinOp) (a b : Nat) : Nat :=
  match op with
  | .add | .sub => max a b + 1
  | .mul => a + b + 2

@[expose] public def binary {wa wb : Nat} (op : IntBinOp) (a : BVExpr wa) (b : BVExpr wb) :
    BVExpr (width op wa wb) :=
  match op with
  | .add => .bin (signResize (max wa wb + 1) a) .add (signResize (max wa wb + 1) b)
  | .sub => BVWord.subtract (signResize (max wa wb + 1) a) (signResize (max wa wb + 1) b)
  | .mul => .bin (signResize (wa + wb + 2) a) .mul (signResize (wa + wb + 2) b)

public theorem eval_binary {wa wb : Nat} (assign : BVExpr.Assignment)
    (op : IntBinOp) (a : BVExpr wa) (b : BVExpr wb) :
    ((binary op a b).eval assign).toInt = op.eval (a.eval assign).toInt (b.eval assign).toInt := by
  let x : IntWord := ⟨wa, a.eval assign⟩
  let y : IntWord := ⟨wb, b.eval assign⟩
  have h := IntWord.value_binary op x y
  cases op
  · simpa only [binary, width, BVExpr.eval_bin, BVBinOp.eval_add, eval_signResize,
      IntWord.binary, IntWord.add, IntWord.value, x, y] using h
  · simpa only [binary, width, BVWord.eval_subtract, eval_signResize,
      IntWord.binary, IntWord.sub, IntWord.value, x, y] using h
  · simpa only [binary, width, BVExpr.eval_bin, BVBinOp.eval_mul, eval_signResize,
      IntWord.binary, IntWord.mul, IntWord.value, x, y] using h

@[expose] public def select {wa wb : Nat} (condition : BVExpr 1)
    (a : BVExpr wa) (b : BVExpr wb) : BVExpr (max wa wb) :=
  BVWord.select condition (signResize (max wa wb) a) (signResize (max wa wb) b)

public theorem eval_select {wa wb : Nat} (assign : BVExpr.Assignment) (condition : BVExpr 1)
    (a : BVExpr wa) (b : BVExpr wb) (value : Bool)
    (h : condition.eval assign = BitVec.ofBool value) :
    ((select condition a b).eval assign).toInt =
      (bif value then (a.eval assign).toInt else (b.eval assign).toInt) := by
  rw [select, BVWord.eval_select, h]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  cases value
  · simpa only [Bool.cond_false, eval_signResize] using
      (BitVec.toInt_signExtend_of_le (x := b.eval assign) (Nat.le_max_right wa wb))
  · simpa only [Bool.cond_true, eval_signResize] using
      (BitVec.toInt_signExtend_of_le (x := a.eval assign) (Nat.le_max_left wa wb))

@[expose] public def equal {wa wb : Nat} (a : BVExpr wa) (b : BVExpr wb) : BVExpr 1 :=
  BVWord.equal (signResize (max wa wb) a) (signResize (max wa wb) b)

public theorem eval_equal {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Int)
    (ha : (a.eval assign).toInt = x) (hb : (b.eval assign).toInt = y) :
    (equal a b).eval assign = BitVec.ofBool (decide (x = y)) := by
  rw [equal, BVWord.eval_equal]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toInt_inj, eval_signResize,
    BitVec.toInt_signExtend_of_le (Nat.le_max_left wa wb),
    BitVec.toInt_signExtend_of_le (Nat.le_max_right wa wb), ha, hb, decide_eq_true_eq]

private theorem signed_order (a b : BitVec w) :
    (bif (a.msb ^^ b.msb) then a.msb else decide (a.toNat < b.toNat)) =
      decide (a.toInt < b.toInt) := by
  change _ = a.slt b
  by_cases h : a.msb = b.msb
  · rw [BitVec.slt_eq_ult_of_msb_eq h]
    simp [h, BitVec.ult]
  · rw [BitVec.slt_eq_not_ult_of_msb_neq h, BitVec.ult_eq_msb_of_msb_neq h]
    cases hsa : a.msb <;> cases hsb : b.msb <;> simp_all

@[expose] public def signedLess (a b : BVExpr w) : BVExpr 1 :=
  let sa := BVWord.bit (w - 1) a
  let sb := BVWord.bit (w - 1) b
  BVWord.select (.bin sa .xor sb) sa (BVWord.less a b)

public theorem eval_signedLess (assign : BVExpr.Assignment) (a b : BVExpr w) :
    (signedLess a b).eval assign = BitVec.ofBool (decide ((a.eval assign).toInt < (b.eval assign).toInt)) := by
  let sa := BVWord.bit (w - 1) a
  let sb := BVWord.bit (w - 1) b
  let x := (a.eval assign).getLsbD (w - 1)
  let y := (b.eval assign).getLsbD (w - 1)
  have ha : sa.eval assign = BitVec.ofBool x := BVWord.eval_bit assign _ a
  have hb : sb.eval assign = BitVec.ofBool y := BVWord.eval_bit assign _ b
  have hx : (BVExpr.bin sa .xor sb).eval assign = BitVec.ofBool (x ^^ y) :=
    (congrArg₂ (fun x y : BitVec 1 => x ^^^ y) ha hb).trans BitVec.ofBool_xor_ofBool
  have hs := BVWord.eval_booleanSelect assign (.bin sa .xor sb) sa (BVWord.less a b)
    (x ^^ y) x (decide ((a.eval assign).toNat < (b.eval assign).toNat)) hx ha
    (BVWord.eval_less assign a b)
  have ho : (bif x ^^ y then x else decide ((a.eval assign).toNat < (b.eval assign).toNat)) =
      decide ((a.eval assign).toInt < (b.eval assign).toInt) := by
    simpa only [BitVec.msb_eq_getLsbD_last] using signed_order (a.eval assign) (b.eval assign)
  exact hs.trans (congrArg BitVec.ofBool ho)

@[expose] public def less {wa wb : Nat} (a : BVExpr wa) (b : BVExpr wb) : BVExpr 1 :=
  signedLess (signResize (max wa wb) a) (signResize (max wa wb) b)

public theorem eval_less {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Int)
    (ha : (a.eval assign).toInt = x) (hb : (b.eval assign).toInt = y) :
    (less a b).eval assign = BitVec.ofBool (decide (x < y)) := by
  rw [less, eval_signedLess, eval_signResize, eval_signResize,
    BitVec.toInt_signExtend_of_le (Nat.le_max_left wa wb),
    BitVec.toInt_signExtend_of_le (Nat.le_max_right wa wb), ha, hb]

@[expose] public def lessEqual {wa wb : Nat} (a : BVExpr wa) (b : BVExpr wb) : BVExpr 1 :=
  .un .not (less b a)

public theorem eval_lessEqual {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Int)
    (ha : (a.eval assign).toInt = x) (hb : (b.eval assign).toInt = y) :
    (lessEqual a b).eval assign = BitVec.ofBool (decide (x ≤ y)) := by
  rw [lessEqual, BVExpr.eval_un, BVUnOp.eval_not, eval_less assign b a y x hb ha]
  have h : Bool.not (decide (y < x)) = decide (x ≤ y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact Int.not_lt
  exact (BitVec.not_ofBool (b := decide (y < x))).trans (congrArg BitVec.ofBool h)

@[expose] public def toNat (a : BVExpr w) : BVExpr w :=
  BVWord.select (BVWord.bit (w - 1) a) (.const 0) a

public theorem eval_toNat (assign : BVExpr.Assignment) (a : BVExpr w) :
    ((toNat a).eval assign).toNat = (a.eval assign).toInt.toNat := by
  rw [toNat, BVWord.eval_select, BVWord.eval_bit]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  rw [← BitVec.msb_eq_getLsbD_last]
  cases hs : (a.eval assign).msb
  · exact (BitVec.toNat_toInt_of_msb _ hs).symm
  · have h := BitVec.slt_zero_iff_msb_cond.mpr hs
    simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq] at h
    exact (Int.toNat_of_nonpos (Int.le_of_lt h)).symm

@[expose] public def natAbs (a : BVExpr w) : BVExpr (BVWord.natWidth .add w (w + 1)) :=
  BVWord.natBinary .add (toNat a) (toNat (negative a))

public theorem eval_natAbs (assign : BVExpr.Assignment) (a : BVExpr w) :
    ((natAbs a).eval assign).toNat = (a.eval assign).toInt.natAbs := by
  rw [natAbs, BVWord.eval_natBinary, eval_toNat, eval_toNat, eval_negative]
  exact Int.toNat_add_toNat_neg_eq_natAbs _

end Lynth.Finite.BVInt
