module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace FiniteSetOpaqueTest

private inductive Shape where
  | empty | horizontal | vertical | crossing
  deriving DecidableEq

private def directions : Shape → Finset (Fin 4)
  | .empty => ∅
  | .horizontal => {0, 2}
  | .vertical => {1, 3}
  | .crossing => {0, 1, 2, 3}

private def shapeSolver (required : Fin 4) :
    { shape : Shape // required ∈ directions shape ∧ (directions shape).card = 2 } ⊕'
    (∀ shape : Shape, ¬(required ∈ directions shape ∧ (directions shape).card = 2)) := by
  lynth

#guard match shapeSolver 0 with
  | .inl shape => shape.val = .horizontal
  | .inr _ => false

#guard match shapeSolver 3 with
  | .inl shape => shape.val = .vertical
  | .inr _ => false

private def tableSolver (table : Fin 3 → Finset (Fin 4)) (required : Fin 4) :
    { row : Fin 3 // required ∈ table row } ⊕'
    (∀ row : Fin 3, required ∉ table row) := by
  lynth

#guard match tableSolver (fun row => if row = 1 then {2} else ∅) 2 with
  | .inl row => row.val = 1
  | .inr _ => false

#guard match tableSolver (fun _ => {0, 1}) 3 with
  | .inl _ => false
  | .inr _ => true

private def quantifiedSolver (allowed : Finset (Fin 4)) :
    { shape : Shape // (directions shape).card = 2 ∧ ∀ d ∈ directions shape, d ∈ allowed } ⊕'
    (∀ shape : Shape, ¬((directions shape).card = 2 ∧ ∀ d ∈ directions shape, d ∈ allowed)) := by
  lynth

#guard match quantifiedSolver {1, 3} with
  | .inl shape => shape.val = .vertical
  | .inr _ => false

#guard match quantifiedSolver {0} with
  | .inl _ => false
  | .inr _ => true

private def read (allowed : List (Fin 4))
    (values : { row : Fin 4 // row ∈ allowed } → Shape) (position : Fin 4) : Shape :=
  if valid : position ∈ allowed then values ⟨position, valid⟩ else .empty

private def conditionalSolver (allowed : List (Fin 4)) (position required : Fin 4) :
    { values : { row : Fin 4 // row ∈ allowed } → Shape //
      required ∈ directions (read allowed values position) } ⊕'
    (∀ values : { row : Fin 4 // row ∈ allowed } → Shape,
      required ∉ directions (read allowed values position)) := by
  lynth

#guard match conditionalSolver [1, 2] 1 0 with
  | .inl values => read [1, 2] values.val 1 = .horizontal ∨
      read [1, 2] values.val 1 = .crossing
  | .inr _ => false

#guard match conditionalSolver [1, 2] 0 0 with
  | .inl _ => false
  | .inr _ => true

#guard match conditionalSolver [] 0 0 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Opaque finite sets must use the ordinary facade"
  for name in [``shapeSolver, ``tableSolver, ``quantifiedSolver, ``conditionalSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected opaque finite-set axiom {axiomName}"

end FiniteSetOpaqueTest
