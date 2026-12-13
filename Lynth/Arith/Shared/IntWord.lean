module

public import Lynth.Arith.Shared.NatWord
public import Lynth.Arith.Shared.IntOp
public import Init.Data.Int.DivMod.Lemmas
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Exact signed arithmetic with widening two's-complement representations. -/

namespace Lynth.Arith.Shared

public structure IntWord where
  width : Nat
  word : BitVec width

@[expose] public def IntWord.value (a : IntWord) : Int := a.word.toInt

private theorem lower (a : IntWord) : -(2 : Int) ^ a.width ≤ 2 * a.value :=
  BitVec.le_two_mul_toInt

private theorem upper (a : IntWord) : 2 * a.value < (2 : Int) ^ a.width :=
  BitVec.two_mul_toInt_lt

private theorem width_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem fit (value : Int) (width : Nat)
    (lo : -(2 : Int) ^ width ≤ value * 2) (hi : value * 2 < (2 : Int) ^ width) :
    value.bmod (2 ^ width) = value := by
  apply Int.bmod_eq_of_le_mul_two
  · simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using lo
  · simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using hi

@[expose] public def IntWord.ofNat (a : NatWord) : IntWord :=
  ⟨a.width + 1, a.word.setWidth (a.width + 1)⟩

public theorem IntWord.value_ofNat (a : NatWord) : (IntWord.ofNat a).value = (a.value : Int) := by
  change (a.word.setWidth (a.width + 1)).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth_of_le (Nat.le_succ a.width)]
  apply fit
  all_goals
    have ha : (a.word.toNat : Int) < (2 : Int) ^ a.width := by exact_mod_cast a.word.isLt
    have hp : 0 < (2 : Int) ^ a.width := pow_pos (by decide) _
    rw [pow_succ]
    omega

@[expose] public def IntWord.add (a b : IntWord) : IntWord :=
  let w := max a.width b.width + 1
  ⟨w, a.word.signExtend w + b.word.signExtend w⟩

public theorem IntWord.value_add (a b : IntWord) : (a.add b).value = a.value + b.value := by
  let k := max a.width b.width
  change (a.word.signExtend (k + 1) + b.word.signExtend (k + 1)).toInt = _
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  apply fit
  all_goals
    have ha := lower a
    have hb := lower b
    have hax := upper a
    have hbx := upper b
    have hpa := width_mono (Nat.le_max_left a.width b.width)
    have hpb := width_mono (Nat.le_max_right a.width b.width)
    dsimp only [k, IntWord.value] at *
    rw [pow_succ]
    omega

@[expose] public def IntWord.neg (a : IntWord) : IntWord :=
  let w := a.width + 1
  ⟨w, -a.word.signExtend w⟩

public theorem IntWord.value_neg (a : IntWord) : a.neg.value = -a.value := by
  change (-a.word.signExtend (a.width + 1)).toInt = _
  rw [BitVec.toInt_neg, BitVec.toInt_signExtend_of_le (Nat.le_succ a.width)]
  apply fit
  all_goals
    have ha := lower a
    have hax := upper a
    have hp : 0 < (2 : Int) ^ a.width := pow_pos (by decide) _
    dsimp only [IntWord.value] at *
    rw [pow_succ]
    omega

@[expose] public def IntWord.sub (a b : IntWord) : IntWord :=
  let w := max a.width b.width + 1
  ⟨w, a.word.signExtend w - b.word.signExtend w⟩

public theorem IntWord.value_sub (a b : IntWord) : (a.sub b).value = a.value - b.value := by
  let k := max a.width b.width
  change (a.word.signExtend (k + 1) - b.word.signExtend (k + 1)).toInt = _
  rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  apply fit
  all_goals
    have ha := lower a
    have hb := lower b
    have hax := upper a
    have hbx := upper b
    have hpa := width_mono (Nat.le_max_left a.width b.width)
    have hpb := width_mono (Nat.le_max_right a.width b.width)
    dsimp only [k, IntWord.value] at *
    rw [pow_succ]
    omega

@[expose] public def IntWord.mul (a b : IntWord) : IntWord :=
  let w := a.width + b.width + 2
  ⟨w, a.word.signExtend w * b.word.signExtend w⟩

public theorem IntWord.value_mul (a b : IntWord) : (a.mul b).value = a.value * b.value := by
  change (a.word.signExtend (a.width + b.width + 2) *
    b.word.signExtend (a.width + b.width + 2)).toInt = _
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have hpa : 0 < (2 : Int) ^ a.width := pow_pos (by decide) _
  have hpb : 0 < (2 : Int) ^ b.width := pow_pos (by decide) _
  have ha : |a.value| ≤ (2 : Int) ^ a.width := by
    apply abs_le.mpr
    have h := lower a
    have hx := upper a
    constructor <;> omega
  have hb : |b.value| ≤ (2 : Int) ^ b.width := by
    apply abs_le.mpr
    have h := lower b
    have hx := upper b
    constructor <;> omega
  have hab : |a.value * b.value| ≤ (2 : Int) ^ a.width * 2 ^ b.width := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (le_of_lt hpa)
  have hlo := (abs_le.mp hab).1
  have hhi := (abs_le.mp hab).2
  have hp := mul_pos hpa hpb
  apply fit
  all_goals
    dsimp only [IntWord.value] at *
    rw [pow_add, pow_add]
    norm_num
    nlinarith

@[expose] public def IntWord.select (condition : Bool) (a b : IntWord) : IntWord :=
  let w := max a.width b.width
  ⟨w, bif condition then a.word.signExtend w else b.word.signExtend w⟩

public theorem IntWord.value_select (condition : Bool) (a b : IntWord) :
    (IntWord.select condition a b).value = (bif condition then a.value else b.value) := by
  cases condition
  · exact BitVec.toInt_signExtend_of_le (Nat.le_max_right ..)
  · exact BitVec.toInt_signExtend_of_le (Nat.le_max_left ..)

@[expose] public def IntWord.binary : IntBinOp → IntWord → IntWord → IntWord
  | .add => .add
  | .sub => .sub
  | .mul => .mul

public theorem IntWord.value_binary (op : IntBinOp) (a b : IntWord) :
    (IntWord.binary op a b).value = op.eval a.value b.value := by
  cases op
  · exact value_add a b
  · exact value_sub a b
  · exact value_mul a b

end Lynth.Arith.Shared
