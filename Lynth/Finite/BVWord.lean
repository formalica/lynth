module

public import Lynth.Finite.BVInput
public import Lynth.Arith.Shared.NatWord
public import Lynth.Finite.Index
import all Lynth.Arith.Shared.NatWord
import Lean.Elab.Tactic.Omega

/-! Word combinators on Std's verified bitblaster language. Boolean results
are one-bit words, so conditions and comparisons compose inside arithmetic
without expanding a decision tree over combinations of conditions. -/

namespace Lynth.Finite.BVWord

open Std.Tactic.BVDecide

@[expose] public def resize (k : Nat) (a : BVExpr w) : BVExpr k := .extract 0 k a

public theorem eval_resize (assign : BVExpr.Assignment) (k : Nat) (a : BVExpr w) :
    (resize k a).eval assign = (a.eval assign).setWidth k := by
  apply BitVec.eq_of_toNat_eq
  simp [resize, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]

@[expose] public def bit (i : Nat) (a : BVExpr w) : BVExpr 1 := .extract i 1 a

public theorem eval_bit (assign : BVExpr.Assignment) (i : Nat) (a : BVExpr w) :
    (bit i a).eval assign = BitVec.ofBool ((a.eval assign).getLsbD i) := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hj : j = 0 := by omega
  subst j
  simp [bit, BVExpr.eval, BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem]

@[expose] public def select (c : BVExpr 1) (yes no : BVExpr w) : BVExpr w :=
  let mask : BVExpr w := resize w (.replicate w c rfl)
  .bin (.bin mask .and yes) .or (.bin (.un .not mask) .and no)

private theorem mask_bit (c : BitVec 1) (w i : Nat) (hi : i < w) :
    ((c.replicate w).setWidth w).getLsbD i = c.getLsbD 0 := by
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate, hi, Nat.one_mul, Nat.mod_one]

public theorem eval_select (assign : BVExpr.Assignment) (c : BVExpr 1) (yes no : BVExpr w) :
    (select c yes no).eval assign =
      (bif (c.eval assign).getLsbD 0 then yes.eval assign else no.eval assign) := by
  have hm : (resize w (.replicate w c rfl)).eval assign =
      ((c.eval assign).replicate w).setWidth w := by
    rw [eval_resize]
    rfl
  change ((_ &&& _) ||| ((~~~_) &&& _)) = _
  rw [hm]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hb := mask_bit (c.eval assign) w i hi
  rw [BitVec.getLsbD_eq_getElem hi] at hb
  cases hc : (c.eval assign).getLsbD 0 <;>
    simp only [hc, Bool.false_eq_true, Bool.cond_false, Bool.cond_true,
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, hb,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true]

public theorem eval_valueSelect (assign : BVExpr.Assignment) (condition : BVExpr 1)
    (yes no : BVExpr w) (value : Bool) (a b : BitVec w)
    (hc : condition.eval assign = BitVec.ofBool value)
    (ha : yes.eval assign = a) (hb : no.eval assign = b) :
    (select condition yes no).eval assign = (bif value then a else b) := by
  rw [eval_select, hc, ha, hb]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]

@[expose] public def equalPrefix (a b : BVExpr w) : Nat → BVExpr 1
  | 0 => .const 1
  | n + 1 => .bin (equalPrefix a b n) .and (.un .not (.bin (bit n a) .xor (bit n b)))

private theorem eval_equalPrefix (assign : BVExpr.Assignment) (a b : BVExpr w) (n : Nat) :
    (equalPrefix a b n).eval assign =
      BitVec.ofBool (decide (∀ i, i < n → (a.eval assign).getLsbD i = (b.eval assign).getLsbD i)) := by
  induction n with
  | zero => simp [equalPrefix, BVExpr.eval]
  | succ n ih =>
    have he : (∀ i, i < n + 1 → (a.eval assign).getLsbD i = (b.eval assign).getLsbD i) ↔
        (∀ i, i < n → (a.eval assign).getLsbD i = (b.eval assign).getLsbD i) ∧
          (a.eval assign).getLsbD n = (b.eval assign).getLsbD n := by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h, hn⟩ i hi
        by_cases hni : i < n
        · exact h i hni
        · have heq : i = n := by omega
          simpa only [heq] using hn
    simp only [equalPrefix, BVExpr.eval_bin, BVExpr.eval_un, BVBinOp.eval_and,
      BVBinOp.eval_xor, BVUnOp.eval_not, eval_bit, ih, BitVec.ofBool_xor_ofBool,
      BitVec.not_ofBool, BitVec.ofBool_and_ofBool]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, he]
    cases (a.eval assign).getLsbD n <;> cases (b.eval assign).getLsbD n <;> simp

@[expose] public def equal (a b : BVExpr w) : BVExpr 1 := equalPrefix a b w

public theorem eval_equal (assign : BVExpr.Assignment) (a b : BVExpr w) :
    (equal a b).eval assign = BitVec.ofBool (a.eval assign == b.eval assign) := by
  rw [equal, eval_equalPrefix]
  have he : (∀ i, i < w → (a.eval assign).getLsbD i = (b.eval assign).getLsbD i) ↔
      a.eval assign = b.eval assign := by
    constructor
    · intro h
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [BitVec.getLsbD_eq_getElem hi] using h i hi
    · intro h
      simp [h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq, he]

@[expose] public def subtract (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const 1))

public theorem eval_subtract (assign : BVExpr.Assignment) (a b : BVExpr w) :
    (subtract a b).eval assign = a.eval assign - b.eval assign := by
  change a.eval assign + (~~~b.eval assign + 1) = a.eval assign - b.eval assign
  exact (congrArg (fun x => a.eval assign + x) (BitVec.neg_eq_not_add (b.eval assign))).symm.trans
    (BitVec.add_neg_eq_sub ..)

@[expose] public def less (a b : BVExpr w) : BVExpr 1 :=
  let x := resize (w + 1) a
  let y := resize (w + 1) b
  bit w (subtract x y)

public theorem eval_less (assign : BVExpr.Assignment) (a b : BVExpr w) :
    (less a b).eval assign = BitVec.ofBool (decide ((a.eval assign).toNat < (b.eval assign).toNat)) := by
  rw [less, eval_bit, eval_subtract, eval_resize, eval_resize]
  congr 1
  let difference := (a.eval assign).setWidth (w + 1) - (b.eval assign).setWidth (w + 1)
  have hm := BitVec.msb_eq_getLsbD_last difference
  simp only [Nat.add_one_sub_one] at hm
  change difference.getLsbD w = _
  rw [← hm]
  simp only [BitVec.msb_eq_decide, Nat.add_one_sub_one]
  congr 1
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth_of_le (Nat.le_succ w),
    BitVec.toNat_setWidth_of_le (Nat.le_succ w), Nat.pow_succ]
  have ha := (a.eval assign).isLt
  have hb := (b.eval assign).isLt
  by_cases h : (a.eval assign).toNat < (b.eval assign).toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact propext ⟨fun _ => h, fun _ => by omega⟩
  · have he : (2 ^ w * 2 - (b.eval assign).toNat + (a.eval assign).toNat) % (2 ^ w * 2) =
        (a.eval assign).toNat - (b.eval assign).toNat := by
      have hn : (b.eval assign).toNat ≤ (a.eval assign).toNat := by omega
      have hh : 2 ^ w * 2 - (b.eval assign).toNat + (a.eval assign).toNat =
          2 ^ w * 2 + ((a.eval assign).toNat - (b.eval assign).toNat) := by omega
      rw [hh, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [he]
    exact propext ⟨fun hbad => by omega, fun hn => False.elim (h hn)⟩

open Lynth.Arith.Shared

@[expose] public def natWidth (op : NatBinOp) (a b : Nat) : Nat :=
  match op with
  | .add => max a b + 1
  | .mul => a + b
  | .sub => max a b
  | .div | .mod => a

@[expose] public def natBinary {wa wb : Nat} (op : NatBinOp) (a : BVExpr wa) (b : BVExpr wb) :
    BVExpr (natWidth op wa wb) :=
  match op with
  | .add => .bin (resize (max wa wb + 1) a) .add (resize (max wa wb + 1) b)
  | .mul => .bin (resize (wa + wb) a) .mul (resize (wa + wb) b)
  | .div => resize wa (.bin (resize (max wa wb) a) .udiv (resize (max wa wb) b))
  | .mod => resize wa (.bin (resize (max wa wb) a) .umod (resize (max wa wb) b))
  | .sub =>
    let x := resize (max wa wb) a
    let y := resize (max wa wb) b
    select (less x y) (.const 0) (subtract x y)

public theorem eval_natBinary {wa wb : Nat} (assign : BVExpr.Assignment) (op : NatBinOp)
    (a : BVExpr wa) (b : BVExpr wb) :
    ((natBinary op a b).eval assign).toNat =
      op.eval (a.eval assign).toNat (b.eval assign).toNat := by
  let x : NatWord := ⟨wa, a.eval assign⟩
  let y : NatWord := ⟨wb, b.eval assign⟩
  have he := NatWord.value_binary op x y
  cases op
  · simpa only [natBinary, natWidth, BVExpr.eval_bin, BVBinOp.eval_add, eval_resize,
      x, y, NatWord.binary, NatWord.add, NatWord.value] using he
  · simpa only [natBinary, natWidth, BVExpr.eval_bin, BVBinOp.eval_mul, eval_resize,
      x, y, NatWord.binary, NatWord.mul, NatWord.value] using he
  · simp only [natBinary, natWidth, eval_select, eval_less, BitVec.getLsbD_ofBool,
      decide_true, Bool.true_and, eval_subtract, eval_resize, BVExpr.eval_const,
      Bool.cond_eq_ite, decide_eq_true_eq]
    change (if ((a.eval assign).setWidth (max wa wb)).toNat <
        ((b.eval assign).setWidth (max wa wb)).toNat then (0 : BitVec (max wa wb)) else
        (a.eval assign).setWidth (max wa wb) - (b.eval assign).setWidth (max wa wb)).toNat = _
    simpa only [NatWord.binary, NatWord.sub, NatWord.value, BitVec.lt_def, Bool.cond_eq_ite,
      decide_eq_true_eq, x, y] using he
  · have wide : ((BVExpr.bin (resize (max wa wb) a) .udiv
        (resize (max wa wb) b)).eval assign).toNat =
        (a.eval assign).toNat / (b.eval assign).toNat := by
      simpa only [BVExpr.eval_bin, BVBinOp.eval_udiv, eval_resize,
        x, y, NatWord.div, NatWord.value] using (NatWord.value_div x y)
    simp only [natBinary, natWidth, eval_resize, BitVec.toNat_setWidth, wide, NatBinOp.eval]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (a.eval assign).isLt)
  · have wide : ((BVExpr.bin (resize (max wa wb) a) .umod
        (resize (max wa wb) b)).eval assign).toNat =
        (a.eval assign).toNat % (b.eval assign).toNat := by
      simpa only [BVExpr.eval_bin, BVBinOp.eval_umod, eval_resize,
        x, y, NatWord.mod, NatWord.value] using (NatWord.value_mod x y)
    simp only [natBinary, natWidth, eval_resize, BitVec.toNat_setWidth, wide, NatBinOp.eval]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mod_le ..) (a.eval assign).isLt)

@[expose] public def natural (n : Nat) : BVExpr (n.log2 + 1) :=
  .const (NatWord.ofNat n).word

public theorem eval_natural (assign : BVExpr.Assignment) (n : Nat) :
    ((natural n).eval assign).toNat = n := NatWord.value_ofNat n

@[expose] public def bool (b : Bool) : BVExpr 1 := .const (BitVec.ofBool b)

public theorem eval_bool (assign : BVExpr.Assignment) (b : Bool) :
    (bool b).eval assign = BitVec.ofBool b := rfl

@[expose] public def booleanBinary (op : Bool → Bool → Bool) (a b : BVExpr 1) : BVExpr 1 :=
  select a (select b (bool (op true true)) (bool (op true false)))
    (select b (bool (op false true)) (bool (op false false)))

public theorem eval_booleanBinary (assign : BVExpr.Assignment) (op : Bool → Bool → Bool)
    (a b : BVExpr 1) (x y : Bool)
    (ha : a.eval assign = BitVec.ofBool x) (hb : b.eval assign = BitVec.ofBool y) :
    (booleanBinary op a b).eval assign = BitVec.ofBool (op x y) := by
  simp only [booleanBinary, eval_select, ha, hb, BitVec.getLsbD_ofBool, decide_true,
    Bool.true_and]
  cases x <;> cases y <;> exact eval_bool assign _

@[expose] public def natSelect {wa wb : Nat} (c : BVExpr 1)
    (a : BVExpr wa) (b : BVExpr wb) : BVExpr (max wa wb) :=
  select c (resize (max wa wb) a) (resize (max wa wb) b)

public theorem eval_natSelect {wa wb : Nat} (assign : BVExpr.Assignment)
    (c : BVExpr 1) (a : BVExpr wa) (b : BVExpr wb) (condition : Bool)
    (hc : c.eval assign = BitVec.ofBool condition) :
    ((natSelect c a b).eval assign).toNat =
      (bif condition then (a.eval assign).toNat else (b.eval assign).toNat) := by
  rw [natSelect, eval_select, hc]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  cases condition
  · simpa only [Bool.cond_false, eval_resize] using
      (BitVec.toNat_setWidth_of_le (b := b.eval assign) (Nat.le_max_right wa wb))
  · simpa only [Bool.cond_true, eval_resize] using
      (BitVec.toNat_setWidth_of_le (b := a.eval assign) (Nat.le_max_left wa wb))

public theorem value_conditional {α : Sort u} (c : Bool) (p : Prop) [Decidable p]
    (yes no : α) (h : c = true ↔ p) :
    (bif c then yes else no) = (if p then yes else no) := by
  cases c <;> simp_all

public theorem boolean_cases {α : Sort u} (function : Bool → α) (value : Bool) :
    (bif value then function true else function false) = function value := by
  cases value <;> rfl

public theorem nat_equal {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Nat)
    (ha : (a.eval assign).toNat = x) (hb : (b.eval assign).toNat = y) :
    (equal (resize (max wa wb) a) (resize (max wa wb) b)).eval assign =
      BitVec.ofBool (decide (x = y)) := by
  rw [eval_equal]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, eval_resize,
    BitVec.toNat_setWidth_of_le (Nat.le_max_left wa wb),
    BitVec.toNat_setWidth_of_le (Nat.le_max_right wa wb), ha, hb, decide_eq_true_eq]

public theorem fin_decision_equal (a b : Fin n) :
    BitVec.ofBool (decide (a.val = b.val)) = BitVec.ofBool (decide (a = b)) := by
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Fin.ext_iff]

public theorem index_decision_equal {α : Type} (index : Index α) (a b : α)
    (decision : Decidable (a = b)) :
    BitVec.ofBool (decide ((index.find a).val = (index.find b).val)) =
      BitVec.ofBool (@decide (a = b) decision) := by
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ← Fin.ext_iff, ← index.eq_iff_find_eq]

public theorem nat_less {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Nat)
    (ha : (a.eval assign).toNat = x) (hb : (b.eval assign).toNat = y) :
    (less (resize (max wa wb) a) (resize (max wa wb) b)).eval assign =
      BitVec.ofBool (decide (x < y)) := by
  rw [eval_less, eval_resize, eval_resize,
    BitVec.toNat_setWidth_of_le (Nat.le_max_left wa wb),
    BitVec.toNat_setWidth_of_le (Nat.le_max_right wa wb), ha, hb]

@[expose] public def lessEqual (a b : BVExpr w) : BVExpr 1 := .un .not (less b a)

public theorem nat_lessEqual {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Nat)
    (ha : (a.eval assign).toNat = x) (hb : (b.eval assign).toNat = y) :
    (lessEqual (resize (max wa wb) a) (resize (max wa wb) b)).eval assign =
      BitVec.ofBool (decide (x ≤ y)) := by
  rw [lessEqual, BVExpr.eval_un, BVUnOp.eval_not, Nat.max_comm wa wb,
    nat_less assign b a y x hb ha]
  have hd : Bool.not (decide (y < x)) = decide (x ≤ y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact Nat.not_lt
  exact (BitVec.not_ofBool (b := decide (y < x))).trans (congrArg BitVec.ofBool hd)

public theorem eval_booleanSelect (assign : BVExpr.Assignment) (c a b : BVExpr 1)
    (condition yes no : Bool)
    (hc : c.eval assign = BitVec.ofBool condition)
    (ha : a.eval assign = BitVec.ofBool yes) (hb : b.eval assign = BitVec.ofBool no) :
    (select c a b).eval assign = BitVec.ofBool (bif condition then yes else no) := by
  rw [eval_select, hc]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  cases condition
  · exact hb
  · exact ha

public theorem nat_beq {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Nat)
    (ha : (a.eval assign).toNat = x) (hb : (b.eval assign).toNat = y) :
    (equal (resize (max wa wb) a) (resize (max wa wb) b)).eval assign =
      BitVec.ofBool (Nat.beq x y) := by
  have he : decide (x = y) = Nat.beq x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Nat.beq_eq]
  exact (nat_equal assign a b x y ha hb).trans (congrArg BitVec.ofBool he)

public theorem nat_ble {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Nat)
    (ha : (a.eval assign).toNat = x) (hb : (b.eval assign).toNat = y) :
    (lessEqual (resize (max wa wb) a) (resize (max wa wb) b)).eval assign =
      BitVec.ofBool (Nat.ble x y) := by
  have he : decide (x ≤ y) = Nat.ble x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Nat.ble_eq]
  exact (nat_lessEqual assign a b x y ha hb).trans (congrArg BitVec.ofBool he)

public theorem nat_blt {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) (x y : Nat)
    (ha : (a.eval assign).toNat = x) (hb : (b.eval assign).toNat = y) :
    (less (resize (max wa wb) a) (resize (max wa wb) b)).eval assign =
      BitVec.ofBool (Nat.blt x y) := by
  have he : decide (x < y) = Nat.blt x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Nat.blt_eq]
  exact (nat_less assign a b x y ha hb).trans (congrArg BitVec.ofBool he)

@[expose] public def read {k : Nat} (n : Nat) (index : BVExpr k) : BVExpr 1 :=
  bit 0 (.shiftRight (.var 0 : BVExpr n) index)

public theorem eval_read {n k : Nat} (bits : Fin n → Bool) (index : BVExpr k) (i : Fin n)
    (h : (index.eval (BVInput.assignment bits)).toNat = i.val) :
    (read n index).eval (BVInput.assignment bits) = BitVec.ofBool (bits i) := by
  rw [read, eval_bit]
  congr 1
  simp only [BVExpr.eval_shiftRight, BVInput.eval_input, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, Nat.zero_add, Nat.add_zero, h, BVInput.get_pack, dite_eq_left i.isLt]

public theorem output (bits : Fin n → Bool) (word : BVExpr 1) (value : Bool)
    (h : word.eval (BVInput.assignment bits) = BitVec.ofBool value) :
    BVLogicalExpr.eval (BVInput.assignment bits) (.literal (.getLsbD word 0)) = value := by
  change (word.eval (BVInput.assignment bits)).getLsbD 0 = value
  rw [h, BitVec.getLsbD_ofBool]
  rfl

private theorem one_bit (x : BitVec 1) : x = BitVec.ofBool (x.getLsbD 0) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have he : i = 0 := by omega
  subst i
  rw [BitVec.getElem_ofBool]
  exact (BitVec.getLsbD_eq_getElem (by decide)).symm

private theorem pack_snoc (bits : Fin (n + 1) → Bool) :
    BVInput.pack bits = BitVec.cons (bits (Fin.last n))
      (BVInput.pack (fun i => bits i.castSucc)) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
    BVInput.get_pack, dite_eq_left hi, BitVec.getLsbD_cons]
  by_cases he : i = n
  · subst i
    rw [ite_eq_left rfl]
    rfl
  · have hlt : i < n := by omega
    rw [ite_eq_right he, BVInput.get_pack, dite_eq_left hlt]
    apply congrArg bits
    apply Fin.ext
    simp only [Fin.val_castSucc]

@[expose] public def cons (high : BVExpr 1) (low : BVExpr n) : BVExpr (n + 1) :=
  resize (n + 1) (.append high low rfl)

public theorem eval_cons (assign : BVExpr.Assignment) (high : BVExpr 1) (low : BVExpr n) :
    (cons high low).eval assign =
      BitVec.cons ((high.eval assign).getLsbD 0) (low.eval assign) := by
  apply BitVec.eq_of_toNat_eq
  rw [cons, eval_resize, BVExpr.eval_append, BitVec.toNat_setWidth_of_le (by omega),
    one_bit (high.eval assign)]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  rfl

@[expose] public def assemble : (n : Nat) → (Fin n → BVExpr 1) → BVExpr n
  | 0, _ => .const 0
  | n + 1, terms => cons (terms (Fin.last n)) (assemble n (fun i => terms i.castSucc))

public theorem eval_assemble (assign : BVExpr.Assignment) (n : Nat) (terms : Fin n → BVExpr 1) :
    (assemble n terms).eval assign =
      BVInput.pack (fun i => (terms i |>.eval assign).getLsbD 0) := by
  induction n with
  | zero => apply BitVec.eq_of_getElem_eq; intro i hi; omega
  | succ n ih => rw [assemble, eval_cons, ih, pack_snoc]

public theorem assemble_correct (assign : BVExpr.Assignment) (terms : Fin n → BVExpr 1)
    (bits : Fin n → Bool) (h : ∀ i, (terms i).eval assign = BitVec.ofBool (bits i)) :
    (assemble n terms).eval assign = BVInput.pack bits := by
  rw [eval_assemble]
  congr 1
  funext i
  rw [h i, BitVec.getLsbD_ofBool]
  rfl

@[expose] public def table {n k : Nat} (rows : Fin n → BVExpr 1) (index : BVExpr k) : BVExpr 1 :=
  bit 0 (.shiftRight (assemble n rows) index)

public theorem eval_table {n k : Nat} (assign : BVExpr.Assignment)
    (rows : Fin n → BVExpr 1) (values : Fin n → Bool) (index : BVExpr k) (i : Fin n)
    (hi : (index.eval assign).toNat = i.val)
    (h : ∀ j, (rows j).eval assign = BitVec.ofBool (values j)) :
    (table rows index).eval assign = BitVec.ofBool (values i) := by
  rw [table, eval_bit]
  congr 1
  simp only [BVExpr.eval_shiftRight, assemble_correct assign rows values h,
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, Nat.add_zero, hi,
    BVInput.get_pack, dite_eq_left i.isLt]

/-- Binary exponentiation. Shared subterms are evaluated once while the
bitblaster's cache retains the resulting circuit sharing. -/
@[expose] public def power (a : BVExpr w) : {k : Nat} → BVExpr k → BVExpr w
  | 0, _ => .const 1
  | k + 1, b =>
    let high := power (.bin a .mul a) (.extract 1 k b)
    select (bit 0 b) (.bin a .mul high) high

private theorem power_step (a n : Nat) :
    a ^ n = if n % 2 = 1 then a * (a * a) ^ (n / 2) else (a * a) ^ (n / 2) := by
  calc
    a ^ n = a ^ (n % 2 + 2 * (n / 2)) := congrArg (fun k => a ^ k) (Nat.mod_add_div n 2).symm
    _ = a ^ (n % 2) * (a ^ 2) ^ (n / 2) := by rw [Nat.pow_add, Nat.pow_mul]
    _ = _ := by
      have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h with h | h <;> simp [h, Nat.pow_two]

public theorem eval_power (assign : BVExpr.Assignment) (a : BVExpr w) (b : BVExpr k) :
    (power a b).eval assign = a.eval assign ^ (b.eval assign).toNat := by
  induction k generalizing a with
  | zero =>
    have hb : (b.eval assign).toNat = 0 := BitVec.toNat_of_zero_length rfl _
    rw [hb]
    rfl
  | succ k ih =>
    let n := (b.eval assign).toNat
    let x := (a.eval assign).toNat
    have hn : n < 2 ^ k * 2 := by simpa only [Nat.pow_succ] using (b.eval assign).isLt
    have hhalf : ((BVExpr.extract 1 k b).eval assign).toNat = n / 2 := by
      simp only [BVExpr.eval_extract, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hn)
    have hbit : (b.eval assign).getLsbD 0 = decide (n % 2 = 1) := by
      exact Nat.testBit_zero n
    simp only [power, eval_select, eval_bit, BitVec.getLsbD_ofBool, decide_true, Bool.true_and,
      BVExpr.eval_bin, BVBinOp.eval_mul, ih, hhalf, hbit]
    apply BitVec.eq_of_toNat_eq
    have hhigh : ((a.eval assign * a.eval assign) ^ (n / 2)).toNat = (x * x) ^ (n / 2) % 2 ^ w := by
      rw [Lynth.Arith.Shared.toNat_pow, BitVec.toNat_mul, ← Nat.pow_mod]
    by_cases h : n % 2 = 1
    · simp only [h, decide_true, Bool.cond_true, BVExpr.eval_bin, BVBinOp.eval_mul]
      rw [BitVec.toNat_mul, hhigh, Lynth.Arith.Shared.toNat_pow, power_step x n, ite_eq_left h]
      simp only [Nat.mul_mod, Nat.mod_mod]
      rfl
    · simp only [h, decide_false, Bool.cond_false, BVExpr.eval_bin, BVBinOp.eval_mul]
      rw [hhigh, Lynth.Arith.Shared.toNat_pow, power_step x n, ite_eq_right h]

@[expose] public def natPower {wa wb : Nat} (a : BVExpr wa) (b : BVExpr wb) :
    BVExpr ((wa + 1) * 2 ^ wb) :=
  power (resize ((wa + 1) * 2 ^ wb) a) b

public theorem eval_natPower {wa wb : Nat} (assign : BVExpr.Assignment)
    (a : BVExpr wa) (b : BVExpr wb) :
    ((natPower a b).eval assign).toNat = (a.eval assign).toNat ^ (b.eval assign).toNat := by
  have hp : 0 < 2 ^ wb := Nat.two_pow_pos wb
  have hh := Nat.mul_le_mul_left (wa + 1) (show 1 ≤ 2 ^ wb by omega)
  simp only [Nat.mul_one] at hh
  have hw : wa ≤ (wa + 1) * 2 ^ wb := by omega
  rw [natPower, eval_power, Lynth.Arith.Shared.toNat_pow, eval_resize,
    BitVec.toNat_setWidth_of_le hw]
  exact Nat.mod_eq_of_lt (Lynth.Arith.Shared.pow_bound ⟨wa, a.eval assign⟩ ⟨wb, b.eval assign⟩)

end Lynth.Finite.BVWord
