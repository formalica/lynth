module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace PredicateBoundsTest

private def naturalSolver (upper residue : Nat) :
    { value : Nat // value ≤ upper ∧ value % 3 = residue } ⊕'
    (∀ value : Nat, ¬(value ≤ upper ∧ value % 3 = residue)) := by
  lynth

#guard match naturalSolver 5 2 with
  | .inl value => value.val ≤ 5 ∧ value.val % 3 = 2
  | .inr _ => false

#guard match naturalSolver 0 1 with
  | .inl _ => false
  | .inr _ => true

private def alternativeSolver (evenUpper oddUpper lower : Nat) :
    { value : Nat //
      ((value ≤ evenUpper ∧ value % 2 = 0) ∨ (value ≤ oddUpper ∧ value % 2 = 1)) ∧
      lower ≤ value } ⊕'
    (∀ value : Nat,
      ¬(((value ≤ evenUpper ∧ value % 2 = 0) ∨ (value ≤ oddUpper ∧ value % 2 = 1)) ∧
        lower ≤ value)) := by
  lynth

#guard match alternativeSolver 2 3 3 with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match alternativeSolver 2 3 4 with
  | .inl _ => false
  | .inr _ => true

private def listSolver (size alphabet target : Nat) :
    { values : List (Fin alphabet) //
      values.length = size ∧ (values.map Fin.val).sum = target } ⊕'
    (∀ values : List (Fin alphabet),
      ¬(values.length = size ∧ (values.map Fin.val).sum = target)) := by
  lynth

#guard match listSolver 3 4 7 with
  | .inl values => values.val.length = 3 ∧ (values.val.map Fin.val).sum = 7
  | .inr _ => false

#guard match listSolver 3 4 10 with
  | .inl _ => false
  | .inr _ => true

#guard match listSolver 0 0 0 with
  | .inl values => values.val.isEmpty
  | .inr _ => false

#guard match listSolver 1 0 0 with
  | .inl _ => false
  | .inr _ => true

private def ordinaryNatural : { value : Nat // 1 ≤ value ∧ value ≤ 5 ∧ value % 3 = 2 } := by
  lynth

#guard ordinaryNatural.val ≤ 5 ∧ ordinaryNatural.val % 3 = 2

private def ordinaryList :
    { values : List (Fin 3) // values.length = 2 ∧ (values.map Fin.val).sum = 3 } := by
  lynth

#guard ordinaryList.val.length = 2 ∧ (ordinaryList.val.map Fin.val).sum = 3

private def metaSolver :
    { solve : Nat → Nat → Option Nat //
      ∀ upper residue, match solve upper residue with
      | some value => value ≤ upper ∧ value % 3 = residue
      | none => ¬∃ value, value ≤ upper ∧ value % 3 = residue } := by
  lynth

#guard match metaSolver.val 5 2 with
  | some value => value ≤ 5 ∧ value % 3 = 2
  | none => false

#guard (metaSolver.val 0 1).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Predicate bounds must use the ordinary facade"
  for name in [``naturalSolver, ``alternativeSolver, ``listSolver,
      ``ordinaryNatural, ``ordinaryList, ``metaSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected predicate bound axiom {axiomName}"

end PredicateBoundsTest
