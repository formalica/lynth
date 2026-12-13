module

public import Lynth.Finite.BVWord
public import Lynth.Finite.BVInt

/-! Scalar/word boundaries preserve the exact Lean primitive semantics,
including truncating construction and out-of-range bit reads. -/

namespace Lynth.Finite.BVWord

open Std.Tactic.BVDecide

public theorem eval_ofNat (assign : BVExpr.Assignment) (width : Nat)
    (word : BVExpr w) (value : Nat) (h : (word.eval assign).toNat = value) :
    (resize width word).eval assign = BitVec.ofNat width value := by
  rw [eval_resize]
  apply BitVec.eq_of_toNat_eq
  simp [h]

public theorem eval_ofFin {w width : Nat} (assign : BVExpr.Assignment)
    (word : BVExpr w) (value : Fin (2 ^ width)) (h : (word.eval assign).toNat = value.val) :
    (resize width word).eval assign = BitVec.ofFin value := by
  rw [eval_resize]
  apply BitVec.eq_of_toNat_eq
  simp [h, Nat.mod_eq_of_lt value.isLt]

public theorem vector_equal {width : Nat} (assign : BVExpr.Assignment)
    (a b : BVExpr width) (x y : BitVec width) (decision : Decidable (x = y))
    (ha : a.eval assign = x) (hb : b.eval assign = y) :
    (equal a b).eval assign = BitVec.ofBool (@decide (x = y) decision) := by
  rw [eval_equal, ha, hb]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]

public theorem eval_ofInt (assign : BVExpr.Assignment) (width : Nat)
    (word : BVExpr w) (value : Int) (h : (word.eval assign).toInt = value) :
    (BVInt.signResize width word).eval assign = BitVec.ofInt width value := by
  rw [BVInt.eval_signResize, BitVec.signExtend, h]

@[expose] public def readBit (word : BVExpr w) (index : BVExpr k) : BVExpr 1 :=
  bit 0 (.shiftRight word index)

public theorem eval_readBit (assign : BVExpr.Assignment)
    (word : BVExpr w) (index : BVExpr k) (value : BitVec w) (position : Nat)
    (hw : word.eval assign = value) (hi : (index.eval assign).toNat = position) :
    (readBit word index).eval assign = BitVec.ofBool (value.getLsbD position) := by
  rw [readBit, eval_bit]
  congr 1
  simp only [BVExpr.eval_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, Nat.add_zero, hw, hi]

public theorem eval_natBit (assign : BVExpr.Assignment)
    (word : BVExpr w) (index : BVExpr k) (value position : Nat)
    (hw : (word.eval assign).toNat = value) (hi : (index.eval assign).toNat = position) :
    (readBit word index).eval assign = BitVec.ofBool (value.testBit position) := by
  simpa only [BitVec.getLsbD, hw] using
    eval_readBit assign word index (word.eval assign) position rfl hi

end Lynth.Finite.BVWord
