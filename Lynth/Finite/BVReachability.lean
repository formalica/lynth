module

public import Lynth.Finite.BVWord
public import Lynth.Finite.Reachability
import Lynth.Finite.ReifiedFold
import Init.Data.Vector.OfFn

/-! Relational closure with whole-word rows. Each eliminated vertex updates
one word per row, rather than reconstructing a packed matrix one bit at a
time. The observation theorem uses the same generic finite closure semantics. -/

namespace Lynth.Finite.BVReachability

open Std.Tactic.BVDecide

private def observe {α : Type} (assignment : BVExpr.Assignment) (index : Index α)
    (state : Vector (BVExpr index.size) index.size) (pair : α × α) : Bool :=
  (state[(index.find pair.1).val].eval assignment).getLsbD (index.find pair.2).val

private def canonicalRows {α : Type} (index : Index α) :
    Vector (Fin index.size) index.size :=
  Vector.ofFn fun i => index.find (index.get i)

private def step {α : Type} (index : Index α) (canonical : Vector (Fin index.size) index.size)
    (state : Vector (BVExpr index.size) index.size) (middle : Fin index.size) :
    Vector (BVExpr index.size) index.size :=
  let pivot := canonical[middle.val]
  let pivotRow := state[pivot.val]
  Vector.ofFn fun i =>
    let row := state[canonical[i.val].val]
    let condition := BVWord.bit pivot.val row
    let mask := BVWord.resize index.size (.replicate index.size condition rfl)
    .bin row .or (.bin pivotRow .and mask)

private theorem step_correct {α : Type} (assignment : BVExpr.Assignment) (index : Index α)
    (state : Vector (BVExpr index.size) index.size) (middle : Fin index.size) :
    observe assignment index (step index (canonicalRows index) state middle) = fun pair =>
      observe assignment index state pair ||
        (observe assignment index state (pair.1, index.get middle) &&
          observe assignment index state (index.get middle, pair.2)) := by
  funext pair
  simp only [observe, step, canonicalRows, Vector.getElem_ofFn, Fin.eta, index.inverse,
    BVExpr.eval_bin, BVBinOp.eval_or, BVBinOp.eval_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  rw [BVWord.eval_resize, BVExpr.eval_replicate, BVWord.eval_bit]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate,
    BitVec.getLsbD_ofBool, Nat.one_mul, Nat.mod_one, (index.find pair.2).isLt,
    decide_true, Bool.true_and]
  rw [Bool.and_comm]

private def initial {α : Type} (index : Index α)
    (rows : Fin index.size → Fin index.size → BVExpr 1) :
    Vector (BVExpr index.size) index.size :=
  Vector.ofFn fun i => BVWord.assemble index.size (rows i)

private theorem initial_correct {α : Type} (assignment : BVExpr.Assignment) (index : Index α)
    (rows : Fin index.size → Fin index.size → BVExpr 1) (edges : α → α → Bool)
    (correct : ∀ i j, (rows i j).eval assignment = BitVec.ofBool (edges (index.get i) (index.get j))) :
    observe assignment index (initial index rows) = fun pair => edges pair.1 pair.2 := by
  funext pair
  simp only [observe, initial, Vector.getElem_ofFn, Fin.eta]
  rw [BVWord.assemble_correct assignment _
    (fun j => edges (index.get (index.find pair.1)) (index.get j))
    (correct (index.find pair.1))]
  rw [BVInput.get_pack]
  simp only [dite_eq_left (index.find pair.2).isLt, index.inverse]

public def compute {α : Type} (index : Index α)
    (rows : Fin index.size → Fin index.size → BVExpr 1) :
    Vector (BVExpr index.size) index.size :=
  let canonical := canonicalRows index
  ReifiedFold.foldList (List.finRange index.size)
    (fun middle state => step index canonical state middle) (initial index rows)

private theorem compute_correct {α : Type} (assignment : BVExpr.Assignment) (index : Index α)
    (rows : Fin index.size → Fin index.size → BVExpr 1) (edges : α → α → Bool)
    (correct : ∀ i j, (rows i j).eval assignment = BitVec.ofBool (edges (index.get i) (index.get j))) :
    observe assignment index (compute index rows) = Reachability.positive index edges := by
  rw [Reachability.positive_eq_fold, List.foldl_map]
  exact ReifiedFold.correct (List.finRange index.size)
    (fun middle state => step index (canonicalRows index) state middle) (observe assignment index)
    (fun previous middle pair => previous pair ||
      (previous (pair.1, index.get middle) && previous (index.get middle, pair.2)))
    (initial index rows) (fun pair => edges pair.1 pair.2)
    (fun middle state => step_correct assignment index state middle)
    (initial_correct assignment index rows edges correct)

@[expose] public def query {α : Type} (index : Index α)
    (state : Vector (BVExpr index.size) index.size) (a b : α) : BVExpr 1 :=
  BVWord.bit (index.find b).val state[(index.find a).val]

public theorem eval_query {α : Type} (assignment : BVExpr.Assignment) (index : Index α)
    (rows : Fin index.size → Fin index.size → BVExpr 1) (edges : α → α → Bool)
    (correct : ∀ i j, (rows i j).eval assignment = BitVec.ofBool (edges (index.get i) (index.get j)))
    (a b : α) :
    (query index (compute index rows) a b).eval assignment =
      BitVec.ofBool (Reachability.positive index edges (a, b)) := by
  rw [query, BVWord.eval_bit]
  exact congrArg BitVec.ofBool (congrFun (compute_correct assignment index rows edges correct) (a, b))

end Lynth.Finite.BVReachability
