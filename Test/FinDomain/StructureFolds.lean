module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace StructureFoldsTest

private structure Accumulator where
  tallest : Nat
  visible : Nat

private def sightline (values : List (Fin 8)) : Accumulator :=
  values.foldl (fun state value =>
    if state.tallest < value.val then ⟨value.val, state.visible + 1⟩ else state) ⟨0, 0⟩

private def sightlineSolver (size target : Nat) :
    { values : Fin size → Fin 8 // (sightline (List.ofFn values)).visible = target } ⊕'
    (∀ values : Fin size → Fin 8, ¬((sightline (List.ofFn values)).visible = target)) := by
  lynth

#guard match sightlineSolver 3 3 with
  | .inl values => (sightline (List.ofFn values.val)).visible = 3
  | .inr _ => false

#guard match sightlineSolver 3 4 with
  | .inl _ => false
  | .inr _ => true

#guard match sightlineSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

private structure Mixed where
  total : Nat
  parity : Bool

private def mixed (values : List (Fin 8)) : Mixed :=
  values.foldl (fun state value =>
    ⟨state.total + value.val, state.parity != (value.val % 2 == 1)⟩) ⟨0, false⟩

private def mixedSolver (size target : Nat) (parity : Bool) :
    { values : Fin size → Fin 8 //
      (mixed (List.ofFn values)).total = target ∧ (mixed (List.ofFn values)).parity = parity } ⊕'
    (∀ values : Fin size → Fin 8,
      ¬((mixed (List.ofFn values)).total = target ∧ (mixed (List.ofFn values)).parity = parity)) := by
  lynth

#guard match mixedSolver 3 9 true with
  | .inl values => (mixed (List.ofFn values.val)).total = 9 ∧
      (mixed (List.ofFn values.val)).parity
  | .inr _ => false

#guard match mixedSolver 3 9 false with
  | .inl _ => false
  | .inr _ => true

#guard match mixedSolver 0 0 false with
  | .inl _ => true
  | .inr _ => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Structure folds must use the ordinary facade"
  for name in [``sightlineSolver, ``mixedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected structure fold axiom {axiomName}"

end StructureFoldsTest
