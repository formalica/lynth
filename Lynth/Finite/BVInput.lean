module

public import Lynth.Finite.StdCNF
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas
public import Std.Sat.AIG.Relabel
public import Init.Data.BitVec.Lemmas

namespace Lynth.Finite.BVInput

open Std.Sat Std.Sat.AIG Std.Tactic.BVDecide

/-- Pack the primary inputs once. All reflected variables refer to this
one word; extracting fields retains the original sharing of input bits. -/
@[expose] public def pack {n : Nat} (bits : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

public theorem get_pack {n : Nat} (bits : Fin n → Bool) (i : Nat) :
    (pack bits).getLsbD i = if h : i < n then bits ⟨i, h⟩ else false := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < n
  · simp [h, List.getD, List.getElem?_ofFn]
  · simp [h, List.getD, List.getElem?_ofFn]

@[expose] public def assignment {n : Nat} (bits : Fin n → Bool) : BVExpr.Assignment :=
  .leaf ⟨pack bits⟩

public theorem eval_input {n : Nat} (bits : Fin n → Bool) :
    BVExpr.eval (assignment bits) (.var 0 : BVExpr n) = pack bits := by
  simp [BVExpr.eval, assignment, BVExpr.Assignment.get]

/-- Atom zero is reserved for a forced false value. This makes the
relabeling correct even for arbitrary widths/indices in BVBit: no atom
support assertion or unverified counterexample reconstruction is needed. -/
@[expose] public def label (n : Nat) (bit : BVBit) : Nat :=
  if bit.idx.val < n then bit.idx.val + 1 else 0

public theorem assignment_label {n : Nat} (assign : Nat → Bool) (hz : assign 0 = false) :
    (assignment (fun i : Fin n => assign (i.val + 1))).toAIGAssignment = assign ∘ label n := by
  funext bit
  change (pack (fun i : Fin n => assign (i.val + 1))).getLsbD bit.idx.val = _
  rw [get_pack]
  by_cases hi : bit.idx.val < n <;> simp [label, hi, hz]

@[expose] public def guard (entry : Entrypoint Nat) : Entrypoint Nat :=
  let zero := entry.aig.mkAtomCached 0
  let negative := zero.aig.mkNotCached zero.ref
  let old := entry.ref.cast (mkAtomCached_le_size entry.aig 0)
  negative.aig.mkAndCached ⟨old, negative.ref⟩

public theorem guard_denote (entry : Entrypoint Nat) (assign : Nat → Bool) :
    ⟦guard entry, assign⟧ = (⟦entry, assign⟧ && !assign 0) := by
  simp only [guard, denote_mkAndCached, denote_mkNotCached]
  congr 1
  · apply LawfulOperator.denote_cast_entry (f := mkAtomCached)
  · rw [denote_mkNotCached]
    simp

@[expose] public def compile {n : Nat} (_bits : Fin n → Bool)
    (expr : BVLogicalExpr) : Entrypoint Nat :=
  guard (expr.bitblast.relabel (label n))

public theorem compile_denote {n : Nat} (expr : BVLogicalExpr) (assign : Nat → Bool)
    (hz : assign 0 = false) :
    ⟦compile (fun _ : Fin n => false) expr, assign⟧ =
      expr.eval (assignment (fun i : Fin n => assign (i.val + 1))) := by
  rw [compile, guard_denote]
  simp only [hz, Bool.not_false, Bool.and_true]
  rw [Entrypoint.relabel, denote_relabel, ← assignment_label assign hz,
    BVLogicalExpr.denote_bitblast]

/-- Reserve the false sentinel while keeping the original result type. -/
@[expose] public def guardedCodec {α : Type} (c : Codec α) : Codec α where
  width := c.width + 1
  encode value := Fin.cases false (c.encode value)
  decode bits := if bits 0 then none else c.decode (fun i => bits i.succ)
  roundtrip value := by
    simp only [Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, Fin.cases_succ]
    exact c.roundtrip value

end Lynth.Finite.BVInput

namespace Lynth.Finite

open Std.Tactic.BVDecide Std.Sat.AIG

public structure ReifiedBV (α : Type) (P : α → Prop) where
  codec : Codec α
  expr : BVLogicalExpr
  correct : ∀ bits, expr.eval (BVInput.assignment bits) = true ↔
    ∃ value, codec.decode bits = some value ∧ P value

@[expose] public def ReifiedBV.ofTotal {α : Type} {P : α → Prop}
    (codec : Codec α) (decode : (Fin codec.width → Bool) → α)
    (hdecode : ∀ bits, codec.decode bits = some (decode bits)) (expr : BVLogicalExpr)
    (correct : ∀ bits, expr.eval (BVInput.assignment bits) = true ↔ P (decode bits)) :
    ReifiedBV α P where
  codec := codec
  expr := expr
  correct bits := by
    rw [correct bits, hdecode bits]
    constructor
    · intro hp
      exact ⟨decode bits, rfl, hp⟩
    · rintro ⟨value, he, hp⟩
      cases Option.some.inj he
      exact hp

@[expose] public def ReifiedBV.toAIG {α : Type} {P : α → Prop}
    (r : ReifiedBV α P) : ReifiedAIG α P where
  codec := BVInput.guardedCodec r.codec
  entry := BVInput.compile (fun _ : Fin r.codec.width => false) r.expr
  correct assign := by
    by_cases hz : assign 0 = false
    · rw [BVInput.compile_denote r.expr assign hz, r.correct]
      simp only [BVInput.guardedCodec, Fin.val_zero, hz, Bool.false_eq_true,
        ↓reduceIte, Fin.val_succ]
    · have ht : assign 0 = true := by cases h : assign 0 <;> simp_all
      simp only [BVInput.compile, BVInput.guard_denote, ht, Bool.not_true, Bool.and_false,
        BVInput.guardedCodec, Fin.val_zero, ht, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, false_and,
        exists_false]

@[expose] public def ReifiedBV.compiled {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (r : (i : I) → ReifiedBV (O i) (P i)) : Compiled I O P :=
  ReifiedAIG.compiled (fun i => (r i).toAIG)

end Lynth.Finite
