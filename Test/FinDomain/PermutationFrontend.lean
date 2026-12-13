module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace PermutationFrontendTest

private def permutationSolver (size alphabet : Nat) (target : List Nat) :
    { values : Fin size → Fin (alphabet + 1) //
      (List.ofFn fun i => (values i).val).Perm target } ⊕'
    (∀ values : Fin size → Fin (alphabet + 1),
      ¬((List.ofFn fun i => (values i).val).Perm target)) := by
  lynth

#guard match permutationSolver 4 2 [2, 1, 1, 0] with
  | .inl values => ((List.ofFn fun i => (values.val i).val).filter (· == 1)).length = 2
  | .inr _ => false

#guard match permutationSolver 3 2 [2, 1, 1, 0] with
  | .inl _ => false
  | .inr _ => true

#guard match permutationSolver 0 0 [] with
  | .inl _ => true
  | .inr _ => false

private def filteredSolver (size alphabet lower : Nat) (target : List Nat) :
    { values : Fin size → Fin (alphabet + 1) //
      ((List.ofFn fun i => (values i).val).filter fun value => lower ≤ value).Perm target } ⊕'
    (∀ values : Fin size → Fin (alphabet + 1),
      ¬(((List.ofFn fun i => (values i).val).filter fun value => lower ≤ value).Perm target)) := by
  lynth

#guard match filteredSolver 4 2 1 [1, 1, 2] with
  | .inl values => ((List.ofFn fun i => (values.val i).val).filter (· == 1)).length = 2
  | .inr _ => false

#guard match filteredSolver 3 2 1 [0] with
  | .inl _ => false
  | .inr _ => true

private def nestedSolver (target : List (List Nat)) :
    { values : Fin 2 → Fin 2 → Fin 2 //
      (List.ofFn fun i => List.ofFn fun j => (values i j).val).Perm target } ⊕'
    (∀ values : Fin 2 → Fin 2 → Fin 2,
      ¬((List.ofFn fun i => List.ofFn fun j => (values i j).val).Perm target)) := by
  lynth

#guard match nestedSolver [[0, 1], [0, 1]] with
  | .inl values => (List.ofFn fun i => List.ofFn fun j => (values.val i j).val) == [[0, 1], [0, 1]]
  | .inr _ => false

#guard match nestedSolver [[0, 1], [0, 2]] with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Permutation frontends must use the ordinary facade"
  for name in [``permutationSolver, ``filteredSolver, ``nestedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected permutation frontend axiom {axiomName}"

end PermutationFrontendTest
