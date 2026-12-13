module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace SequencePrimitivesTest

private def conditionalSequence (left right target : List Nat) :
    { choose : Bool // (if choose then left else right).reverse = target } ⊕'
    (∀ choose : Bool, ¬((if choose then left else right).reverse = target)) := by
  lynth

#guard match conditionalSequence [1, 2] [3] [2, 1] with
  | .inl choose => choose.val
  | .inr _ => false

#guard match conditionalSequence [] [3, 4, 5] [5, 4, 3] with
  | .inl choose => !choose.val
  | .inr _ => false

#guard match conditionalSequence [1, 2] [3] [1, 2] with
  | .inl _ => false
  | .inr _ => true

private def oddValues {size : Nat} (values : Fin size → Fin 8) : List Nat :=
  (List.ofFn fun i => (values i).val).filter (fun n => n % 2 == 1)

private def readFiltered (size index target fallback : Nat) :
    { values : Fin size → Fin 8 // (oddValues values).getD index fallback = target } ⊕'
    (∀ values : Fin size → Fin 8, ¬((oddValues values).getD index fallback = target)) := by
  lynth

#guard match readFiltered 3 1 5 99 with
  | .inl values => (oddValues values.val).getD 1 99 = 5
  | .inr _ => false

#guard match readFiltered 3 100 99 99 with
  | .inl _ => true
  | .inr _ => false

#guard match readFiltered 3 100 7 99 with
  | .inl _ => false
  | .inr _ => true

#guard match readFiltered 0 0 99 99 with
  | .inl _ => true
  | .inr _ => false

private def symbolicRead (size target : Nat) :
    { value : (Fin (size + 1) → Fin 8) × Fin (size + 1) //
      (oddValues value.1).reverse.getD value.2.val 0 = target } ⊕'
    (∀ value : (Fin (size + 1) → Fin 8) × Fin (size + 1),
      ¬((oddValues value.1).reverse.getD value.2.val 0 = target)) := by
  lynth

#guard match symbolicRead 3 7 with
  | .inl value => (oddValues value.val.1).reverse.getD value.val.2.val 0 = 7
  | .inr _ => false

#guard match symbolicRead 3 8 with
  | .inl _ => false
  | .inr _ => true

private def readBoolean (size index : Nat) (target fallback : Bool) :
    { values : Fin size → Bool // ((List.ofFn values).filter id).getD index fallback = target } ⊕'
    (∀ values : Fin size → Bool,
      ¬(((List.ofFn values).filter id).getD index fallback = target)) := by
  lynth

#guard match readBoolean 3 1 true false with
  | .inl values => ((List.ofFn values.val).filter id).getD 1 false
  | .inr _ => false

#guard match readBoolean 3 1 false true with
  | .inl _ => false
  | .inr _ => true

#guard match readBoolean 0 0 false false with
  | .inl _ => true
  | .inr _ => false

private def vectors {size : Nat} (values : Fin size → Bool × BitVec 4) : List (BitVec 4) :=
  ((List.ofFn values).filter Prod.fst).map Prod.snd

private def readVector (size index : Nat) (target fallback : BitVec 4) :
    { values : Fin size → Bool × BitVec 4 //
      ((vectors values).getD index fallback).toNat = target.toNat } ⊕'
    (∀ values : Fin size → Bool × BitVec 4,
      ¬(((vectors values).getD index fallback).toNat = target.toNat)) := by
  lynth

#guard match readVector 2 0 7 0 with
  | .inl values => (vectors values.val).getD 0 0 = 7
  | .inr _ => false

#guard match readVector 0 0 7 0 with
  | .inl _ => false
  | .inr _ => true

#guard match readVector 0 0 7 7 with
  | .inl _ => true
  | .inr _ => false

private def negatives {size : Nat} (values : Fin size → Fin 8) : List Int :=
  (List.ofFn fun i => ((values i).val : Int) - 5).filter (fun n => decide (n < 0))

private def readSigned (size index : Nat) (target fallback : Int) :
    { values : Fin size → Fin 8 // (negatives values).getD index fallback = target } ⊕'
    (∀ values : Fin size → Fin 8, ¬((negatives values).getD index fallback = target)) := by
  lynth

#guard match readSigned 3 1 (-4) 99 with
  | .inl values => (negatives values.val).getD 1 99 = -4
  | .inr _ => false

#guard match readSigned 3 5 (-99) (-99) with
  | .inl _ => true
  | .inr _ => false

#guard match readSigned 0 0 (-1) 0 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Sequence primitives must use the ordinary facade"
  for name in [``conditionalSequence, ``readFiltered, ``symbolicRead, ``readBoolean,
      ``readVector, ``readSigned] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected sequence primitive axiom {axiomName}"

end SequencePrimitivesTest
