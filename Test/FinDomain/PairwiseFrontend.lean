module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace PairwiseFrontendTest

private instance : DecidableRel Nat.lt := fun a b => Nat.decLt a b

private def distinctSolver (size alphabet : Nat) :
    { values : Fin size → Fin (alphabet + 1) // (List.ofFn values).Nodup } ⊕'
    (∀ values : Fin size → Fin (alphabet + 1), ¬(List.ofFn values).Nodup) := by
  lynth

#guard match distinctSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match distinctSolver 2 0 with
  | .inl _ => false
  | .inr _ => true

#guard match distinctSolver 3 2 with
  | .inl values => (List.ofFn values.val).Nodup
  | .inr _ => false

#guard match distinctSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

private def selected {size : Nat} (values : Fin size → Bool × Fin 4) : List Nat :=
  ((List.ofFn values).filter Prod.fst).map (fun value => value.2.val)

private def orderedSolver (size : Nat) :
    { values : Fin size → Bool × Fin 4 //
      (selected values).length = 3 ∧ (selected values).Pairwise Nat.lt } ⊕'
    (∀ values : Fin size → Bool × Fin 4,
      ¬((selected values).length = 3 ∧ (selected values).Pairwise Nat.lt)) := by
  lynth

#guard match orderedSolver 4 with
  | .inl values => decide ((selected values.val).length = 3 ∧ (selected values.val).Pairwise Nat.lt)
  | .inr _ => false

#guard match orderedSolver 2 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Pairwise frontends must use the ordinary facade"
  for name in [``distinctSolver, ``orderedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected pairwise frontend axiom {axiomName}"

end PairwiseFrontendTest
