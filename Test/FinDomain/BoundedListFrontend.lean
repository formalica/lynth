module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace BoundedListFrontendTest

private def listSolver (size upper target : Nat) :
    { values : List Nat // values.length = size ∧
      (∀ value ∈ values, value ≤ upper) ∧ values.sum = target } ⊕'
    (∀ values : List Nat, ¬(values.length = size ∧
      (∀ value ∈ values, value ≤ upper) ∧ values.sum = target)) := by
  lynth

#guard match listSolver 3 4 9 with
  | .inl values => values.val.length = 3 ∧ values.val.sum = 9
  | .inr _ => false

#guard match listSolver 3 4 13 with
  | .inl _ => false
  | .inr _ => true

#guard match listSolver 0 0 0 with
  | .inl values => values.val.isEmpty
  | .inr _ => false

private def strictSolver (size alphabet : Nat) :
    { values : List Nat // values.length = size ∧ ∀ value ∈ values, value < alphabet } ⊕'
    (∀ values : List Nat, ¬(values.length = size ∧ ∀ value ∈ values, value < alphabet)) := by
  lynth

#guard match strictSolver 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match strictSolver 1 0 with
  | .inl _ => false
  | .inr _ => true

private def arithmeticSolver (size limit target : Nat) :
    { values : List Nat // values.length = size ∧
      (∀ value ∈ values, 2 * value + 1 ≤ limit) ∧ values.sum = target } ⊕'
    (∀ values : List Nat, ¬(values.length = size ∧
      (∀ value ∈ values, 2 * value + 1 ≤ limit) ∧ values.sum = target)) := by
  lynth

#guard match arithmeticSolver 2 7 6 with
  | .inl values => values.val.sum = 6
  | .inr _ => false

#guard match arithmeticSolver 2 7 7 with
  | .inl _ => false
  | .inr _ => true

private abbrev Numbers (size upper : Nat) :=
  { values : List Nat // values.length = size ∧ ∀ value ∈ values, value ≤ upper }

private def metaSolver :
    { solve : (size upper : Nat) → (Numbers size upper → Bool) → Option (Numbers size upper) //
      ∀ size upper problem, match solve size upper problem with
      | some values => problem values = true
      | none => ¬∃ values, problem values = true } := by
  lynth

#guard match metaSolver.val 2 2 (fun values => values.val.sum == 3) with
  | some values => values.val.sum = 3
  | none => false

#guard (metaSolver.val 2 2 (fun _ => false)).isNone

#guard (metaSolver.val 0 0 (fun _ => true)).isSome

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Bounded lists must use the ordinary facade"
  for name in [``listSolver, ``strictSolver, ``arithmeticSolver, ``metaSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected bounded list axiom {axiomName}"

end BoundedListFrontendTest
