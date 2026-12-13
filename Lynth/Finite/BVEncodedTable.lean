module

public import Lynth.Finite.BVTable

/-! Finite application through encoded equality. Partial source decoders are
allowed: encoder injectivity follows from their roundtrip law. No evaluation
of a source value's semantic ordinal is needed. -/

namespace Lynth.Finite.BVEncodedTable

open Std.Tactic.BVDecide

@[expose] public def word (codec : Codec α) (value : α) : BitVec codec.width :=
  BVInput.pack (codec.encode value)

private theorem word_injective (codec : Codec α) : Function.Injective (word codec) := by
  intro a b equal
  have codes : codec.encode a = codec.encode b := by
    funext i
    have bit := congrArg (fun value : BitVec codec.width => value.getLsbD i.val) equal
    simpa only [word, BVInput.get_pack, dite_eq_left i.isLt] using bit
  have decoded := congrArg codec.decode codes
  rw [codec.roundtrip, codec.roundtrip] at decoded
  exact Option.some.inj decoded

private theorem select_value (items : List ι) (conditions : ι → Bool) (values : ι → β)
    (target fallback : β) (agree : ∀ i, conditions i = true → values i = target)
    (hit : ∃ i ∈ items, conditions i = true) :
    items.foldr (fun i rest => bif conditions i then values i else rest) fallback = target := by
  revert hit
  induction items with
  | nil => rintro ⟨i, impossible, _⟩; cases impossible
  | cons head tail ih =>
    intro hit
    by_cases present : conditions head = true
    · simp only [List.foldr_cons, present, Bool.cond_true]
      exact agree head present
    · have absent : conditions head = false := Bool.eq_false_of_not_eq_true present
      simp only [List.foldr_cons, absent, Bool.cond_false]
      apply ih
      rcases hit with ⟨i, member, truth⟩
      rcases List.mem_cons.mp member with equal | member
      · subst i
        exact False.elim (present truth)
      · exact ⟨i, member, truth⟩

private theorem lookup (codec : Codec α) (index : Index α) (function : α → β)
    (source : α) (fallback : β) :
    (List.finRange index.size).foldr (fun i rest =>
      bif word codec source == word codec (index.get i) then function (index.get i) else rest)
      fallback = function source := by
  apply select_value
  · intro i equal
    have same : source = index.get i := word_injective codec (beq_iff_eq.mp equal)
    exact congrArg function same.symm
  · refine ⟨index.find source, List.mem_finRange _, ?_⟩
    rw [index.inverse]
    exact beq_self_eq_true _

@[expose] public def conditions (codec : Codec α) (index : Index α)
    (source : BVExpr codec.width) : Fin index.size → BVExpr 1 :=
  fun i => BVWord.equal source (.const (word codec (index.get i)))

private theorem eval_conditions (assign : BVExpr.Assignment) (codec : Codec α) (index : Index α)
    (encoded : BVExpr codec.width) (source : α)
    (correct : encoded.eval assign = word codec source) (i : Fin index.size) :
    (conditions codec index encoded i).eval assign =
      BitVec.ofBool (word codec source == word codec (index.get i)) := by
  rw [conditions, BVWord.eval_equal, correct, BVExpr.eval_const]

@[expose] public def boolean (codec : Codec α) (index : Index α)
    (source : BVExpr codec.width) (rows : Fin index.size → BVExpr 1) : BVExpr 1 :=
  BVFold.selectionList (List.finRange index.size) (conditions codec index source) rows (.const 0)

public theorem eval_boolean (assign : BVExpr.Assignment) (codec : Codec α) (index : Index α)
    (encoded : BVExpr codec.width) (source : α) (rows : Fin index.size → BVExpr 1)
    (function : α → Bool) (hc : encoded.eval assign = word codec source)
    (hr : ∀ i, (rows i).eval assign = BitVec.ofBool (function (index.get i))) :
    (boolean codec index encoded rows).eval assign = BitVec.ofBool (function source) := by
  rw [boolean, BVFold.eval_selectionBool assign _ _ rows (.const 0)
    (fun i => word codec source == word codec (index.get i))
    (fun i => function (index.get i)) false (eval_conditions assign codec index encoded source hc)
    hr rfl, lookup]

@[expose] public def natural (codec : Codec α) (index : Index α)
    (source : BVExpr codec.width) (widths : Fin index.size → Nat)
    (rows : (i : Fin index.size) → BVExpr (widths i)) :
    BVExpr (BVNatFold.selectionWidth index.size widths 0) :=
  BVNatFold.selection index.size widths (conditions codec index source) rows (.const 0)

public theorem eval_natural (assign : BVExpr.Assignment) (codec : Codec α) (index : Index α)
    (encoded : BVExpr codec.width) (source : α) (widths : Fin index.size → Nat)
    (rows : (i : Fin index.size) → BVExpr (widths i)) (function : α → Nat)
    (hc : encoded.eval assign = word codec source)
    (hr : ∀ i, ((rows i).eval assign).toNat = function (index.get i)) :
    ((natural codec index encoded widths rows).eval assign).toNat = function source := by
  rw [natural, BVNatFold.eval_selection assign widths _ rows (.const 0)
    (fun i => word codec source == word codec (index.get i))
    (fun i => function (index.get i)) 0 (eval_conditions assign codec index encoded source hc)
    hr rfl, lookup]

@[expose] public def integer (codec : Codec α) (index : Index α)
    (source : BVExpr codec.width) (widths : Fin index.size → Nat)
    (rows : (i : Fin index.size) → BVExpr (widths i)) :
    BVExpr (BVNatFold.selectionWidth index.size widths 0) :=
  BVIntFold.selection index.size widths (conditions codec index source) rows (.const 0)

public theorem eval_integer (assign : BVExpr.Assignment) (codec : Codec α) (index : Index α)
    (encoded : BVExpr codec.width) (source : α) (widths : Fin index.size → Nat)
    (rows : (i : Fin index.size) → BVExpr (widths i)) (function : α → Int)
    (hc : encoded.eval assign = word codec source)
    (hr : ∀ i, ((rows i).eval assign).toInt = function (index.get i)) :
    ((integer codec index encoded widths rows).eval assign).toInt = function source := by
  rw [integer, BVIntFold.eval_selection assign widths _ rows (.const 0)
    (fun i => word codec source == word codec (index.get i))
    (fun i => function (index.get i)) 0 (eval_conditions assign codec index encoded source hc)
    hr rfl, lookup]

@[expose] public def vector (codec : Codec α) (index : Index α)
    (source : BVExpr codec.width) (rows : Fin index.size → BVExpr w) : BVExpr w :=
  BVFold.selectionList (List.finRange index.size) (conditions codec index source) rows (.const 0)

public theorem eval_vector (assign : BVExpr.Assignment) (codec : Codec α) (index : Index α)
    (encoded : BVExpr codec.width) (source : α) (rows : Fin index.size → BVExpr w)
    (function : α → BitVec w) (hc : encoded.eval assign = word codec source)
    (hr : ∀ i, (rows i).eval assign = function (index.get i)) :
    (vector codec index encoded rows).eval assign = function source := by
  rw [vector, BVFold.eval_selectionList assign _ _ rows (.const 0)
    (fun i => word codec source == word codec (index.get i))
    (fun i => function (index.get i)) 0 (eval_conditions assign codec index encoded source hc)
    hr rfl, lookup]

end Lynth.Finite.BVEncodedTable
