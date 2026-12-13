module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace NaturalBitsTest

private def mix (value : Nat) : Nat :=
  ((value &&& 15) ||| (value >>> 1)) ^^^ (value <<< 1)

private def mixedSolver (bound target : Nat) :
    { value : Fin (bound + 1) // mix value.val = target } ⊕'
    (∀ value : Fin (bound + 1), ¬(mix value.val = target)) := by
  lynth

#guard match mixedSolver 15 13 with
  | .inl value => mix value.val.val = 13
  | .inr _ => false

#guard match mixedSolver 15 32 with
  | .inl _ => false
  | .inr _ => true

#guard match mixedSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match mixedSolver 0 1 with
  | .inl _ => false
  | .inr _ => true

private def accumulate (values : List (Fin 8)) : Nat :=
  values.foldl (fun state value => ((state <<< 1) ^^^ value.val) &&& 15) 0

private def foldedSolver (size target : Nat) :
    { values : Fin size → Fin 8 // accumulate (List.ofFn values) = target } ⊕'
    (∀ values : Fin size → Fin 8, ¬(accumulate (List.ofFn values) = target)) := by
  lynth

#guard match foldedSolver 3 13 with
  | .inl values => accumulate (List.ofFn values.val) = 13
  | .inr _ => false

#guard match foldedSolver 3 16 with
  | .inl _ => false
  | .inr _ => true

#guard match foldedSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Natural bitwise compilation must use the ordinary facade"
  for name in [``mixedSolver, ``foldedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected natural bitwise axiom {axiomName}"

end NaturalBitsTest
