module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace ListSearchFrontendTest

private def searchSolver (size target : Nat) :
    { values : Fin size → Bool // (List.ofFn values).findIdx id = target } ⊕'
    (∀ values : Fin size → Bool, ¬((List.ofFn values).findIdx id = target)) := by
  lynth

#guard match searchSolver 4 3 with
  | .inl values => (List.ofFn values.val).findIdx id = 3
  | .inr _ => false

#guard match searchSolver 4 4 with
  | .inl values => (List.ofFn values.val).all Bool.not
  | .inr _ => false

#guard match searchSolver 4 5 with
  | .inl _ => false
  | .inr _ => true

#guard match searchSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

private def indexOfSolver (size target : Nat) :
    { values : Fin size → Bool // (List.ofFn values).idxOf true = target } ⊕'
    (∀ values : Fin size → Bool, ¬((List.ofFn values).idxOf true = target)) := by
  lynth

#guard match indexOfSolver 4 2 with
  | .inl values => (List.ofFn values.val).idxOf true = 2
  | .inr _ => false

#guard match indexOfSolver 0 1 with
  | .inl _ => false
  | .inr _ => true

private def filteredSolver (size alphabet lower target : Nat) :
    { values : Fin size → Fin (alphabet + 1) //
      ((List.ofFn fun i => (values i).val).filter fun value => lower ≤ value).findIdx
        (fun value => value % 2 == 1) = target } ⊕'
    (∀ values : Fin size → Fin (alphabet + 1),
      ¬(((List.ofFn fun i => (values i).val).filter fun value => lower ≤ value).findIdx
        (fun value => value % 2 == 1) = target)) := by
  lynth

#guard match filteredSolver 4 3 2 1 with
  | .inl values =>
      ((List.ofFn fun i => (values.val i).val).filter fun value => 2 ≤ value).findIdx
        (fun value => value % 2 == 1) = 1
  | .inr _ => false

#guard match filteredSolver 4 3 2 5 with
  | .inl _ => false
  | .inr _ => true

#guard match filteredSolver 4 3 10 0 with
  | .inl _ => true
  | .inr _ => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "List search must use the ordinary facade"
  for name in [``searchSolver, ``indexOfSolver, ``filteredSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected list search axiom {axiomName}"

end ListSearchFrontendTest
