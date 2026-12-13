module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace ScalarFoldsTest

private def radix (seed : Nat) (digits : List (Fin 4)) : Nat :=
  digits.foldl (fun accumulator digit => accumulator * 5 + digit.val) seed

private def radixSolver (size seed target : Nat) :
    { digits : Fin size → Fin 4 // radix seed (List.ofFn digits) = target } ⊕'
    (∀ digits : Fin size → Fin 4, ¬(radix seed (List.ofFn digits) = target)) := by
  lynth

#guard match radixSolver 3 0 38 with
  | .inl digits => radix 0 (List.ofFn digits.val) = 38
  | .inr _ => false

#guard match radixSolver 3 0 94 with
  | .inl _ => false
  | .inr _ => true

#guard match radixSolver 0 7 7 with
  | .inl _ => true
  | .inr _ => false

#guard match radixSolver 0 7 8 with
  | .inl _ => false
  | .inr _ => true

private def mixed (values : List (Fin 8)) : Nat :=
  values.foldl (fun accumulator value =>
    if accumulator < value.val then value.val * 2 else accumulator / 2 + value.val) 0

private def mixedSolver (size target : Nat) :
    { values : Fin size → Fin 8 // mixed (List.ofFn values) = target } ⊕'
    (∀ values : Fin size → Fin 8, ¬(mixed (List.ofFn values) = target)) := by
  lynth

#guard match mixedSolver 2 14 with
  | .inl values => mixed (List.ofFn values.val) = 14
  | .inr _ => false

#guard match mixedSolver 2 15 with
  | .inl _ => false
  | .inr _ => true

private def filtered (values : List (Fin 8)) : Nat :=
  (values.filter (fun value => value.val % 2 == 0)).foldl
    (fun accumulator value => accumulator * (value.val + 1) + value.val) 1

private def filteredSolver (size target : Nat) :
    { values : Fin size → Fin 8 // filtered (List.ofFn values) = target } ⊕'
    (∀ values : Fin size → Fin 8, ¬(filtered (List.ofFn values) = target)) := by
  lynth

#guard match filteredSolver 3 29 with
  | .inl values => filtered (List.ofFn values.val) = 29
  | .inr _ => false

#guard match filteredSolver 3 30 with
  | .inl _ => false
  | .inr _ => true

#guard match filteredSolver 0 1 with
  | .inl _ => true
  | .inr _ => false

private def alternating (seed : Int) (values : List (Fin 4)) : Int :=
  values.foldl (fun accumulator value => accumulator * (-2) + (value.val : Int) - 1) seed

private def signedSolver (size : Nat) (seed target : Int) :
    { values : Fin size → Fin 4 // alternating seed (List.ofFn values) = target } ⊕'
    (∀ values : Fin size → Fin 4, ¬(alternating seed (List.ofFn values) = target)) := by
  lynth

#guard match signedSolver 3 0 (-7) with
  | .inl values => alternating 0 (List.ofFn values.val) = -7
  | .inr _ => false

#guard match signedSolver 3 0 13 with
  | .inl _ => false
  | .inr _ => true

#guard match signedSolver 0 (-20) (-20) with
  | .inl _ => true
  | .inr _ => false

#guard match signedSolver 0 (-20) 0 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Scalar folds must use the ordinary facade"
  for name in [``radixSolver, ``mixedSolver, ``filteredSolver, ``signedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected scalar fold axiom {axiomName}"

end ScalarFoldsTest
