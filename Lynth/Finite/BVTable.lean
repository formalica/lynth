module

public import Lynth.Finite.BVIntSelection

/-! Finite application with scalar results. The index is an exact natural
ordinal; row widths are combined before selection, without truncating natural
or signed results. No inhabitant of the source argument type is required. -/

namespace Lynth.Finite.BVTable

open Std.Tactic.BVDecide Lynth.Arith.Shared

@[expose] public def condition (index : BVExpr k) (row : Nat) : BVExpr 1 :=
  let literal := NatWord.ofNat row
  let width := max k literal.width
  BVWord.equal (BVWord.resize width index) (BVWord.resize width (.const literal.word))

private theorem eval_condition (assign : BVExpr.Assignment) (index : BVExpr k) (row : Nat) :
    (condition index row).eval assign =
      BitVec.ofBool (decide ((index.eval assign).toNat = row)) := by
  exact BVWord.nat_equal assign index (.const (NatWord.ofNat row).word) _ row
    rfl (NatWord.value_ofNat row)

private theorem lookup_fold (items : List (Fin n)) (values : Fin n → α)
    (fallback : α) (chosen : Fin n) (member : chosen ∈ items) :
    items.foldr (fun row rest =>
      bif decide (chosen.val = row.val) then values row else rest) fallback = values chosen := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
    by_cases equal : chosen = head
    · subst head
      simp only [List.foldr_cons, decide_true, Bool.cond_true]
    · have different : chosen.val ≠ head.val := fun h => equal (Fin.ext h)
      simp only [List.foldr_cons, different, decide_false, Bool.cond_false]
      apply ih
      simpa only [List.mem_cons, equal, false_or] using member

@[expose] public def natural (widths : Fin n → Nat)
    (rows : (i : Fin n) → BVExpr (widths i)) (index : BVExpr k) :
    BVExpr (BVNatFold.selectionWidth n widths 0) :=
  BVNatFold.selection n widths (fun i => condition index i.val) rows (.const 0)

public theorem eval_natural (assign : BVExpr.Assignment) (widths : Fin n → Nat)
    (rows : (i : Fin n) → BVExpr (widths i)) (values : Fin n → Nat)
    (index : BVExpr k) (chosen : Fin n)
    (hi : (index.eval assign).toNat = chosen.val)
    (h : ∀ i, ((rows i).eval assign).toNat = values i) :
    ((natural widths rows index).eval assign).toNat = values chosen := by
  rw [natural, BVNatFold.eval_selection assign widths _ rows (.const 0)
    (fun i => decide (chosen.val = i.val)) values 0
    (fun i => by rw [eval_condition, hi]) h rfl]
  exact lookup_fold _ values 0 chosen (List.mem_finRange chosen)

@[expose] public def integer (widths : Fin n → Nat)
    (rows : (i : Fin n) → BVExpr (widths i)) (index : BVExpr k) :
    BVExpr (BVNatFold.selectionWidth n widths 0) :=
  BVIntFold.selection n widths (fun i => condition index i.val) rows (.const 0)

public theorem eval_integer (assign : BVExpr.Assignment) (widths : Fin n → Nat)
    (rows : (i : Fin n) → BVExpr (widths i)) (values : Fin n → Int)
    (index : BVExpr k) (chosen : Fin n)
    (hi : (index.eval assign).toNat = chosen.val)
    (h : ∀ i, ((rows i).eval assign).toInt = values i) :
    ((integer widths rows index).eval assign).toInt = values chosen := by
  rw [integer, BVIntFold.eval_selection assign widths _ rows (.const 0)
    (fun i => decide (chosen.val = i.val)) values 0
    (fun i => by rw [eval_condition, hi]) h rfl]
  exact lookup_fold _ values 0 chosen (List.mem_finRange chosen)

@[expose] public def vector (rows : Fin n → BVExpr w) (index : BVExpr k) : BVExpr w :=
  BVFold.selectionList (List.finRange n) (fun i => condition index i.val) rows (.const 0)

public theorem eval_vector (assign : BVExpr.Assignment) (rows : Fin n → BVExpr w)
    (values : Fin n → BitVec w) (index : BVExpr k) (chosen : Fin n)
    (hi : (index.eval assign).toNat = chosen.val)
    (h : ∀ i, (rows i).eval assign = values i) :
    (vector rows index).eval assign = values chosen := by
  rw [vector, BVFold.eval_selectionList assign _ _ rows (.const 0)
    (fun i => decide (chosen.val = i.val)) values 0
    (fun i => by rw [eval_condition, hi]) h rfl]
  exact lookup_fold _ values 0 chosen (List.mem_finRange chosen)

end Lynth.Finite.BVTable
