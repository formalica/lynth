module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace ListFrontendTest

private abbrev Sized (size alphabet : Nat) :=
  { values : List (Fin alphabet) // values.length = size }

private def listSolver (size alphabet target : Nat) :
    { values : Sized size alphabet // (values.val.map Fin.val).sum = target } ⊕'
    (∀ values : Sized size alphabet, ¬((values.val.map Fin.val).sum = target)) := by
  lynth

#guard match listSolver 3 4 7 with
  | .inl values => values.val.val.length = 3 ∧ (values.val.val.map Fin.val).sum = 7
  | .inr _ => false

#guard match listSolver 3 4 10 with
  | .inl _ => false
  | .inr _ => true

#guard match listSolver 0 0 0 with
  | .inl values => values.val.val.isEmpty
  | .inr _ => false

#guard match listSolver 1 0 0 with
  | .inl _ => false
  | .inr _ => true

private abbrev Constrained (size alphabet : Nat) :=
  { values : List (Fin (alphabet + 1)) //
    values.length = size ∧ values.Pairwise (fun a b => a.val < b.val) }

private def constrainedSolver (size alphabet : Nat) :
    { values : Constrained size alphabet // True } ⊕'
    (∀ values : Constrained size alphabet, ¬True) := by
  lynth

#guard match constrainedSolver 3 2 with
  | .inl values => values.val.val.map Fin.val == [0, 1, 2]
  | .inr _ => false

#guard match constrainedSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

private def ordinaryList :
    { values : Sized 3 4 // (values.val.map Fin.val).sum = 8 } := by
  lynth

#guard ordinaryList.val.val.length = 3 ∧ (ordinaryList.val.val.map Fin.val).sum = 8

private def metaSolver :
    { solve : (size alphabet : Nat) → Sized size alphabet → Option (Sized size alphabet) //
      ∀ size alphabet input, match solve size alphabet input with
      | some output => (output.val.map Fin.val).sum = (input.val.map Fin.val).sum + 1
      | none => ¬∃ output : Sized size alphabet,
          (output.val.map Fin.val).sum = (input.val.map Fin.val).sum + 1 } := by
  lynth

#guard match metaSolver.val 2 3 ⟨[0, 1], rfl⟩ with
  | some output => (output.val.map Fin.val).sum = 2
  | none => false

#guard (metaSolver.val 2 3 ⟨[2, 2], rfl⟩).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "List frontends must use the ordinary facade"
  for name in [``listSolver, ``constrainedSolver, ``ordinaryList, ``metaSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected list frontend axiom {axiomName}"

end ListFrontendTest
