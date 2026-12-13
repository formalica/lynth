module

public import Lynth.Finite.BVWord
import Lean.Elab.Tactic.Omega

/-! Exact sums of heterogeneous natural words. A common width comes from
the sum of their representable upper bounds, rather than repeated widening. -/

namespace Lynth.Finite.BVNatFold

open Std.Tactic.BVDecide Lynth.Arith.Shared

@[expose] public def capacity (size : Nat) (widths : Fin size → Nat) : Nat :=
  (((List.finRange size).map fun i => 2 ^ widths i - 1).sum).log2 + 1

@[expose] public def sum (size : Nat) (widths : Fin size → Nat)
    (rows : (i : Fin size) → BVExpr (widths i)) : BVExpr (capacity size widths) :=
  let width := capacity size widths
  (List.finRange size).foldl (fun (accumulator : BVExpr width) i =>
    .bin accumulator .add (BVWord.resize width (rows i))) (.const 0)

private theorem resize_ofNat (value : BitVec v) (width : Nat) :
    value.setWidth width = BitVec.ofNat width value.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem eval_fold {size width : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (rows : (i : Fin size) → BVExpr (widths i))
    (items : List (Fin size)) (initial : BVExpr width) (value : Nat)
    (hi : initial.eval assign = BitVec.ofNat width value) :
    (items.foldl (fun accumulator i =>
      BVExpr.bin accumulator .add (BVWord.resize width (rows i))) initial).eval assign =
      BitVec.ofNat width (value + (items.map fun i => (rows i).eval assign |>.toNat).sum) := by
  induction items generalizing initial value with
  | nil => simpa using hi
  | cons head tail ih =>
    let next := BVExpr.bin initial .add (BVWord.resize width (rows head))
    have hn : next.eval assign = BitVec.ofNat width (value + ((rows head).eval assign).toNat) := by
      change (BVExpr.bin initial .add (BVWord.resize width (rows head))).eval assign = _
      rw [BVExpr.eval_bin, BVBinOp.eval_add, hi, BVWord.eval_resize, resize_ofNat]
      exact BitVec.ofNat_add_ofNat _ _
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using
      ih next (value + ((rows head).eval assign).toNat) hn

private theorem sum_bound {size : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (rows : (i : Fin size) → BVExpr (widths i))
    (items : List (Fin size)) :
    (items.map fun i => ((rows i).eval assign).toNat).sum ≤
      (items.map fun i => 2 ^ widths i - 1).sum := by
  induction items with
  | nil => exact Nat.le_refl 0
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    have h := ((rows head).eval assign).isLt
    have hp := Nat.two_pow_pos (widths head)
    omega

public theorem eval_sum {size : Nat} (assign : BVExpr.Assignment)
    (widths : Fin size → Nat) (rows : (i : Fin size) → BVExpr (widths i))
    (values : Fin size → Nat)
    (h : ∀ i, ((rows i).eval assign).toNat = values i) :
    ((sum size widths rows).eval assign).toNat = ((List.finRange size).map values).sum := by
  have hb := sum_bound assign widths rows (List.finRange size)
  have hp : ((List.finRange size).map fun i => 2 ^ widths i - 1).sum <
      2 ^ capacity size widths := by
    let bound := ((List.finRange size).map fun i => 2 ^ widths i - 1).sum
    have hbound := (NatWord.ofNat bound).word.isLt
    change (NatWord.ofNat bound).value < 2 ^ capacity size widths at hbound
    rw [NatWord.value_ofNat] at hbound
    exact hbound
  have he := eval_fold assign widths rows (List.finRange size)
    (BVExpr.const (0 : BitVec (capacity size widths))) 0 (by rfl)
  simp only [Nat.zero_add] at he
  change ((sum size widths rows).eval assign).toNat = _
  rw [sum, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb hp)]
  congr 1
  apply List.map_congr_left
  intro i _
  exact h i

end Lynth.Finite.BVNatFold
