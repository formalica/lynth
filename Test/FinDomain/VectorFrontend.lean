module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace VectorFrontendTest

private def vectorSolver (size alphabet target : Nat) :
    { values : Vector (Fin (alphabet + 1)) size //
      (values.toList.map Fin.val).sum = target } ⊕'
    (∀ values : Vector (Fin (alphabet + 1)) size,
      ¬((values.toList.map Fin.val).sum = target)) := by
  lynth

#guard match vectorSolver 3 4 9 with
  | .inl values => (values.val.toList.map Fin.val).sum = 9
  | .inr _ => false

#guard match vectorSolver 3 4 13 with
  | .inl _ => false
  | .inr _ => true

#guard match vectorSolver 0 0 0 with
  | .inl _ => true
  | .inr _ => false

private def emptyElementSolver (size alphabet : Nat) :
    { values : Vector (Fin alphabet) size // True } ⊕'
    (∀ values : Vector (Fin alphabet) size, ¬True) := by
  lynth

#guard match emptyElementSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match emptyElementSolver 1 0 with
  | .inl _ => false
  | .inr _ => true

private def orderedSolver (size alphabet : Nat) :
    { values : Vector (Fin (alphabet + 1)) size // values.toList.Pairwise (fun a b => a.val < b.val) } ⊕'
    (∀ values : Vector (Fin (alphabet + 1)) size,
      ¬values.toList.Pairwise (fun a b => a.val < b.val)) := by
  lynth

#guard match orderedSolver 3 2 with
  | .inl values => values.val.toList.map Fin.val == [0, 1, 2]
  | .inr _ => false

#guard match orderedSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Vector frontends must use the ordinary facade"
  for name in [``vectorSolver, ``emptyElementSolver, ``orderedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected vector frontend axiom {axiomName}"

end VectorFrontendTest
