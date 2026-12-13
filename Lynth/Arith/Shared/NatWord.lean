module

public import Lynth.Arith.Shared.NatOp
public import Init.Data.BitVec.Lemmas
public import Init.Data.Nat.Log2
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

/-!
Exact bounded-natural arithmetic using Lean's existing BitVec operations.
Widths grow from the operand widths, so addition and multiplication cannot
silently wrap. Nat subtraction and division-by-zero retain their semantics.
-/

namespace Lynth.Arith.Shared

public structure NatWord where
  width : Nat
  word : BitVec width

@[expose] public def NatWord.value (a : NatWord) : Nat := a.word.toNat

@[expose] public def NatWord.ofNat (n : Nat) : NatWord :=
  ⟨n.log2 + 1, BitVec.ofNat (n.log2 + 1) n⟩

public theorem NatWord.value_ofNat (n : Nat) : (NatWord.ofNat n).value = n := by
  have hn : n < 2 ^ (n.log2 + 1) := by
    simpa only [Nat.log2_eq_log_two, Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  exact Nat.mod_eq_of_lt hn

/-- An input bound is supplied by its representation, rather than guessed
from the arithmetic expression that happens to use it. -/
@[expose] public def NatWord.ofBounded (width n : Nat) (_h : n < 2 ^ width) : NatWord :=
  ⟨width, BitVec.ofNat width n⟩

public theorem NatWord.value_ofBounded (width n : Nat) (h : n < 2 ^ width) :
    (NatWord.ofBounded width n h).value = n :=
  Nat.mod_eq_of_lt h

@[expose] public def NatWord.finWidth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

public theorem NatWord.fin_bound {n : Nat} (a : Fin n) : a.val < 2 ^ NatWord.finWidth n := by
  by_cases h : n ≤ 1
  · simp only [finWidth, ite_eq_left h, Nat.pow_zero]
    have := a.isLt
    omega
  · simp only [finWidth, ite_eq_right h]
    have hn : n - 1 < 2 ^ ((n - 1).log2 + 1) := by
      simpa only [Nat.log2_eq_log_two, Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
    have ha : a.val ≤ n - 1 := by have := a.isLt; omega
    exact Nat.lt_of_le_of_lt ha hn

/-- Its width depends on the finite type's bound. -/
@[expose] public def NatWord.ofFin {n : Nat} (a : Fin n) : NatWord :=
  ⟨finWidth n, BitVec.ofNat (finWidth n) a.val⟩

public theorem NatWord.value_ofFin {n : Nat} (a : Fin n) : (NatWord.ofFin a).value = a.val := by
  exact Nat.mod_eq_of_lt (fin_bound a)

private theorem width_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

@[expose] public def NatWord.add (a b : NatWord) : NatWord :=
  let w := max a.width b.width + 1
  ⟨w, a.word.setWidth w + b.word.setWidth w⟩

public theorem NatWord.value_add (a b : NatWord) : (a.add b).value = a.value + b.value := by
  let k := max a.width b.width
  have ha : (a.word.setWidth (k + 1)).toNat = a.value :=
    BitVec.toNat_setWidth_of_le (by omega)
  have hb : (b.word.setWidth (k + 1)).toNat = b.value :=
    BitVec.toNat_setWidth_of_le (by omega)
  have hla : a.value < 2 ^ k := Nat.lt_of_lt_of_le a.word.isLt (width_mono (Nat.le_max_left ..))
  have hlb : b.value < 2 ^ k := Nat.lt_of_lt_of_le b.word.isLt (width_mono (Nat.le_max_right ..))
  change (a.word.setWidth (k + 1) + b.word.setWidth (k + 1)).toNat = _
  rw [BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt]
  rw [Nat.pow_succ]
  omega

@[expose] public def NatWord.mul (a b : NatWord) : NatWord :=
  let w := a.width + b.width
  ⟨w, a.word.setWidth w * b.word.setWidth w⟩

public theorem NatWord.value_mul (a b : NatWord) : (a.mul b).value = a.value * b.value := by
  have ha : (a.word.setWidth (a.width + b.width)).toNat = a.value :=
    BitVec.toNat_setWidth_of_le (by omega)
  have hb : (b.word.setWidth (a.width + b.width)).toNat = b.value :=
    BitVec.toNat_setWidth_of_le (by omega)
  change (a.word.setWidth (a.width + b.width) * b.word.setWidth (a.width + b.width)).toNat = _
  rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt]
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt a.word.isLt b.word.isLt

@[expose] public def NatWord.sub (a b : NatWord) : NatWord :=
  let w := max a.width b.width
  let x := a.word.setWidth w
  let y := b.word.setWidth w
  ⟨w, if x < y then 0 else x - y⟩

public theorem NatWord.value_sub (a b : NatWord) : (a.sub b).value = a.value - b.value := by
  let w := max a.width b.width
  have ha : (a.word.setWidth w).toNat = a.value := BitVec.toNat_setWidth_of_le (Nat.le_max_left ..)
  have hb : (b.word.setWidth w).toNat = b.value := BitVec.toNat_setWidth_of_le (Nat.le_max_right ..)
  change (if a.word.setWidth w < b.word.setWidth w then 0 else
    a.word.setWidth w - b.word.setWidth w).toNat = _
  by_cases h : a.value < b.value
  · have hv : a.word.setWidth w < b.word.setWidth w := by simpa only [BitVec.lt_def, ha, hb] using h
    rw [ite_eq_left hv, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    rfl
  · have hv : ¬a.word.setWidth w < b.word.setWidth w := by
      simpa only [BitVec.lt_def, ha, hb] using h
    have hle : b.word.setWidth w ≤ a.word.setWidth w := by
      simpa only [BitVec.le_def, ha, hb] using Nat.le_of_not_gt h
    rw [ite_eq_right hv, BitVec.toNat_sub_of_le hle, ha, hb]

@[expose] public def NatWord.div (a b : NatWord) : NatWord :=
  let w := max a.width b.width
  ⟨w, a.word.setWidth w / b.word.setWidth w⟩

public theorem NatWord.value_div (a b : NatWord) : (a.div b).value = a.value / b.value := by
  let w := max a.width b.width
  have ha : (a.word.setWidth w).toNat = a.value := BitVec.toNat_setWidth_of_le (Nat.le_max_left ..)
  have hb : (b.word.setWidth w).toNat = b.value := BitVec.toNat_setWidth_of_le (Nat.le_max_right ..)
  exact congrArg₂ Nat.div ha hb

@[expose] public def NatWord.mod (a b : NatWord) : NatWord :=
  let w := max a.width b.width
  ⟨w, a.word.setWidth w % b.word.setWidth w⟩

public theorem NatWord.value_mod (a b : NatWord) : (a.mod b).value = a.value % b.value := by
  have ha : (a.word.setWidth (max a.width b.width)).toNat = a.value :=
    BitVec.toNat_setWidth_of_le (Nat.le_max_left ..)
  have hb : (b.word.setWidth (max a.width b.width)).toNat = b.value :=
    BitVec.toNat_setWidth_of_le (Nat.le_max_right ..)
  exact congrArg₂ Nat.mod ha hb

@[expose] public def NatWord.pow (a : NatWord) : Nat → NatWord
  | 0 => .ofNat 1
  | n + 1 => (a.pow n).mul a

public theorem NatWord.value_pow (a : NatWord) (n : Nat) : (a.pow n).value = a.value ^ n := by
  induction n with
  | zero => exact NatWord.value_ofNat 1
  | succ n ih => simp only [NatWord.pow, NatWord.value_mul, ih, Nat.pow_succ]

private theorem pow_bound (a b : NatWord) :
    a.value ^ b.value < 2 ^ ((a.width + 1) * 2 ^ b.width) := by
  have hbase := Nat.pow_le_pow_left (Nat.le_of_lt a.word.isLt) b.value
  have he : a.width * b.value ≤ a.width * 2 ^ b.width :=
    Nat.mul_le_mul_left a.width (Nat.le_of_lt b.word.isLt)
  have hp : 0 < 2 ^ b.width := Nat.two_pow_pos b.width
  have hpow : a.width * b.value < (a.width + 1) * 2 ^ b.width := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [← Nat.pow_mul] at hbase
  exact Nat.lt_of_le_of_lt hbase (Nat.pow_lt_pow_right (by decide) hpow)

private theorem toNat_pow (x : BitVec w) (n : Nat) :
    (x ^ n).toNat = x.toNat ^ n % 2 ^ w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((x ^ n) * x).toNat = _
    rw [BitVec.toNat_mul, ih, Nat.pow_succ]
    simp only [Nat.mul_mod, Nat.mod_mod]

/-- A symbolic bounded exponent. The capacity is fixed by operand widths,
including for exponent zero and a zero-width base. It can be exponentially
large; a backend must check its resource budget before allocating wires. -/
@[expose] public def NatWord.powBounded (a b : NatWord) : NatWord :=
  let w := (a.width + 1) * 2 ^ b.width
  ⟨w, a.word.setWidth w ^ b.value⟩

public theorem NatWord.value_powBounded (a b : NatWord) :
    (a.powBounded b).value = a.value ^ b.value := by
  have hp : 0 < 2 ^ b.width := Nat.two_pow_pos b.width
  have he := Nat.mul_le_mul_left (a.width + 1) (show 1 ≤ 2 ^ b.width by omega)
  simp only [Nat.mul_one] at he
  have hw : a.width ≤ (a.width + 1) * 2 ^ b.width := by omega
  change (a.word.setWidth ((a.width + 1) * 2 ^ b.width) ^ b.value).toNat = _
  rw [toNat_pow, BitVec.toNat_setWidth_of_le hw]
  exact Nat.mod_eq_of_lt (pow_bound a b)

@[expose] public def NatWord.select (c : Bool) (a b : NatWord) : NatWord :=
  let w := max a.width b.width
  ⟨w, bif c then a.word.setWidth w else b.word.setWidth w⟩

public theorem NatWord.value_select (c : Bool) (a b : NatWord) :
    (NatWord.select c a b).value = (bif c then a.value else b.value) := by
  cases c
  · exact BitVec.toNat_setWidth_of_le (Nat.le_max_right ..)
  · exact BitVec.toNat_setWidth_of_le (Nat.le_max_left ..)

@[expose] public def NatWord.ite (p : Prop) [Decidable p] (a b : NatWord) : NatWord :=
  .select (decide p) a b

public theorem NatWord.value_ite (p : Prop) [Decidable p] (a b : NatWord) :
    (NatWord.ite p a b).value = (if p then a.value else b.value) := by
  by_cases h : p <;> simp [NatWord.ite, NatWord.value_select, h]

@[expose] public def NatWord.binary : NatBinOp → NatWord → NatWord → NatWord
  | .add => .add
  | .mul => .mul
  | .sub => .sub
  | .div => .div
  | .mod => .mod

public theorem NatWord.value_binary (op : NatBinOp) (a b : NatWord) :
    (NatWord.binary op a b).value = op.eval a.value b.value := by
  cases op
  · exact value_add a b
  · exact value_mul a b
  · exact value_sub a b
  · exact value_div a b
  · exact value_mod a b

end Lynth.Arith.Shared
