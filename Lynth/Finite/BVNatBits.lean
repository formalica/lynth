module

public import Lynth.Finite.BVWord
public import Lynth.Arith.Shared.NatBitsOp

/-! Natural bitwise primitives use zero extension. Right shifts retain
their input bound; left shifts use the existing exact power/multiplication rules. -/

namespace Lynth.Finite.BVNatBits

open Std.Tactic.BVDecide Lynth.Arith.Shared

@[expose] public def width (operation : NatBitsOp) (a b : Nat) : Nat :=
  match operation with
  | .bitAnd | .bitOr | .bitXor => max a b
  | .shiftRight => a
  | .shiftLeft => BVWord.natWidth .mul a (3 * 2 ^ b)

@[expose] public def binary {wa wb : Nat} (operation : NatBitsOp)
    (a : BVExpr wa) (b : BVExpr wb) : BVExpr (width operation wa wb) :=
  match operation with
  | .bitAnd => .bin (BVWord.resize (max wa wb) a) .and (BVWord.resize (max wa wb) b)
  | .bitOr => .bin (BVWord.resize (max wa wb) a) .or (BVWord.resize (max wa wb) b)
  | .bitXor => .bin (BVWord.resize (max wa wb) a) .xor (BVWord.resize (max wa wb) b)
  | .shiftRight => .shiftRight a b
  | .shiftLeft => BVWord.natBinary .mul a (BVWord.natPower (BVWord.natural 2) b)

public theorem eval_binary {wa wb : Nat} (assign : BVExpr.Assignment)
    (operation : NatBitsOp) (a : BVExpr wa) (b : BVExpr wb) :
    ((binary operation a b).eval assign).toNat =
      operation.eval (a.eval assign).toNat (b.eval assign).toNat := by
  cases operation with
  | bitAnd =>
    simp only [binary, width, BVExpr.eval_bin, BVBinOp.eval_and, BVWord.eval_resize,
      BitVec.toNat_and, BitVec.toNat_setWidth_of_le (Nat.le_max_left wa wb),
      BitVec.toNat_setWidth_of_le (Nat.le_max_right wa wb), NatBitsOp.eval, Nat.land_eq]
  | bitOr =>
    simp only [binary, width, BVExpr.eval_bin, BVBinOp.eval_or, BVWord.eval_resize,
      BitVec.toNat_or, BitVec.toNat_setWidth_of_le (Nat.le_max_left wa wb),
      BitVec.toNat_setWidth_of_le (Nat.le_max_right wa wb), NatBitsOp.eval, Nat.lor_eq]
  | bitXor =>
    simp only [binary, width, BVExpr.eval_bin, BVBinOp.eval_xor, BVWord.eval_resize,
      BitVec.toNat_xor, BitVec.toNat_setWidth_of_le (Nat.le_max_left wa wb),
      BitVec.toNat_setWidth_of_le (Nat.le_max_right wa wb), NatBitsOp.eval, Nat.xor_eq]
  | shiftRight =>
    simp only [binary, width, BVExpr.eval_shiftRight, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight, NatBitsOp.eval, Nat.shiftRight_eq']
  | shiftLeft =>
    rw [NatBitsOp.eval, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    have h := BVWord.eval_natBinary assign .mul a (BVWord.natPower (BVWord.natural 2) b)
    rw [BVWord.eval_natPower, BVWord.eval_natural, NatBinOp.eval, Nat.mul_eq] at h
    exact h

end Lynth.Finite.BVNatBits
