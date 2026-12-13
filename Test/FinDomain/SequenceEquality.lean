module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace SequenceEqualityTest

private def filteredSequence (values target : List Nat) :
    { keep : Fin values.length → Bool //
      ((List.ofFn fun i => (values[i.val], keep i)).filter Prod.snd).map Prod.fst = target } ⊕'
    (∀ keep : Fin values.length → Bool,
      ¬(((List.ofFn fun i => (values[i.val], keep i)).filter Prod.snd).map Prod.fst = target)) := by
  lynth

#guard match filteredSequence [2, 1, 2, 3] [2, 2] with
  | .inl keep => keep.val 0 && !keep.val 1 && keep.val 2 && !keep.val 3
  | .inr _ => false

#guard match filteredSequence [2, 1, 2, 3] [3, 1] with
  | .inl _ => false
  | .inr _ => true

#guard match filteredSequence [] [] with
  | .inl _ => true
  | .inr _ => false

#guard match filteredSequence [4, 4] [] with
  | .inl keep => !keep.val 0 && !keep.val 1
  | .inr _ => false

private def prefixCounts (size : Nat) (target : List Nat) :
    { keep : Fin size → Bool //
      (List.finRange size).map (fun i =>
        ((List.finRange size).filter fun j => decide (j.val ≤ i.val) && keep j).length) = target } ⊕'
    (∀ keep : Fin size → Bool,
      ¬((List.finRange size).map (fun i =>
        ((List.finRange size).filter fun j => decide (j.val ≤ i.val) && keep j).length) = target)) := by
  lynth

#guard match prefixCounts 3 [1, 1, 2] with
  | .inl keep => keep.val 0 && !keep.val 1 && keep.val 2
  | .inr _ => false

#guard match prefixCounts 2 [2, 0] with
  | .inl _ => false
  | .inr _ => true

#guard match prefixCounts 0 [] with
  | .inl _ => true
  | .inr _ => false

private def equalFiltered (size : Nat) :
    { values : Fin size → Fin 4 //
      (List.ofFn fun i => (values i).val).filter (fun n => n % 2 == 0) =
        (List.ofFn fun i => (values i).val).filter (fun n => n % 2 == 1) } ⊕'
    (∀ values : Fin size → Fin 4,
      ¬((List.ofFn fun i => (values i).val).filter (fun n => n % 2 == 0) =
        (List.ofFn fun i => (values i).val).filter (fun n => n % 2 == 1))) := by
  lynth

#guard match equalFiltered 0 with
  | .inl _ => true
  | .inr _ => false

#guard match equalFiltered 3 with
  | .inl _ => false
  | .inr _ => true

private def nestedSequence (size : Nat) (target : List (List Nat)) :
    { values : Fin size → Fin 2 → Fin 4 //
      (List.ofFn fun i => List.ofFn fun j => (values i j).val) = target } ⊕'
    (∀ values : Fin size → Fin 2 → Fin 4,
      ¬((List.ofFn fun i => List.ofFn fun j => (values i j).val) = target)) := by
  lynth

#guard match nestedSequence 2 [[1, 3], [2, 0]] with
  | .inl values => (values.val 0 0).val = 1 ∧ (values.val 1 1).val = 0
  | .inr _ => false

#guard match nestedSequence 1 [[1]] with
  | .inl _ => false
  | .inr _ => true

#guard match nestedSequence 0 [] with
  | .inl _ => true
  | .inr _ => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Sequence equality must use the ordinary facade"
  for name in [``filteredSequence, ``prefixCounts, ``equalFiltered, ``nestedSequence] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected sequence equality axiom {axiomName}"

end SequenceEqualityTest
