module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaFlatMapCompositionTest

private def expanded (copies : Nat) (values : List Bool) : List Bool :=
  (((values.filter id).flatMap fun value =>
    (List.ofFn fun _ : Fin copies => value).flatMap fun copy =>
      if copy then [true, false] else []).reverse).filter id

private def solver :
    { solve : (count copies target : Nat) → Option (Fin count → Bool) //
      ∀ count copies target, match solve count copies target with
        | some values => (expanded copies (List.ofFn values)).length = target
        | none => ¬∃ values : Fin count → Bool,
            (expanded copies (List.ofFn values)).length = target } := by
  lynth

#guard match solver.val 2 3 3 with
  | some values => (expanded 3 (List.ofFn values)).length == 3
  | none => false

#guard (solver.val 2 3 4).isNone
#guard (solver.val 0 3 0).isSome
#guard (solver.val 0 3 1).isNone
#guard (solver.val 3 0 0).isSome
#guard (solver.val 3 0 1).isNone

private def numbered {bound : Nat} (values : List (Fin (bound + 1))) : List Nat :=
  values.flatMap fun value =>
    ((List.ofFn fun offset : Fin 3 => value.val + offset.val).filter
      (fun value => value % 2 == 0)).reverse

private def numericSolver (count bound target : Nat) :
    { values : Fin count → Fin (bound + 1) //
      (numbered (List.ofFn values)).sum = target } ⊕'
    (∀ values : Fin count → Fin (bound + 1),
      ¬(numbered (List.ofFn values)).sum = target) := by
  lynth

#guard match numericSolver 2 2 12 with
  | .inl values => (numbered (List.ofFn values.val)).sum == 12
  | .inr _ => false

#guard match numericSolver 2 2 7 with
  | .inl _ => false
  | .inr _ => true

#guard match numericSolver 0 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match numericSolver 0 0 1 with
  | .inl _ => false
  | .inr _ => true

#guard match numericSolver 2 0 4 with
  | .inl values => (numbered (List.ofFn values.val)).sum == 4
  | .inr _ => false

private def captured {count : Nat} (copies : Nat)
    (input : Bool × (Fin count → Bool)) : List Bool :=
  (List.ofFn input.2).flatMap fun _ =>
    if input.1 then List.ofFn (fun _ : Fin copies => true) else []

private def capturedSolver (count copies target : Nat) :
    { input : Bool × (Fin count → Bool) // (captured copies input).length = target } ⊕'
    (∀ input : Bool × (Fin count → Bool), ¬(captured copies input).length = target) := by
  lynth

#guard match capturedSolver 2 3 6 with
  | .inl input => input.val.1 && (captured 3 input.val).length == 6
  | .inr _ => false

#guard match capturedSolver 2 3 3 with
  | .inl _ => false
  | .inr _ => true

#guard match capturedSolver 2 3 0 with
  | .inl input => !input.val.1
  | .inr _ => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Meta list specifications must use the ordinary facade"
  for name in [``solver, ``numericSolver, ``capturedSolver] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected Meta list solver axiom {axiomName}"

end MetaFlatMapCompositionTest
