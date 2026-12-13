module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace QuantifierDomainsTest

private abbrev EvenBelow (upper : Nat) := { n : Nat // n ≤ upper ∧ n % 2 = 0 }
private abbrev OddBelow (upper : Nat) := { n : Nat // n < upper ∧ n % 2 = 1 }

private def existsSolver (upper target : Nat) :
    { offset : Fin 4 // ∃ i : EvenBelow upper, i.val + offset.val = target } ⊕'
    (∀ offset : Fin 4, ¬∃ i : EvenBelow upper, i.val + offset.val = target) := by
  lynth

#guard match existsSolver 4 7 with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match existsSolver 4 8 with
  | .inl _ => false
  | .inr _ => true

#guard match existsSolver 0 3 with
  | .inl value => value.val = 3
  | .inr _ => false

private def shiftSolver (upper forced : Nat) :
    { offset : Fin 4 // offset.val = forced ∧
      ∀ i : EvenBelow upper, ∃ j : EvenBelow upper, i.val + offset.val = j.val } ⊕'
    (∀ offset : Fin 4, ¬(offset.val = forced ∧
      ∀ i : EvenBelow upper, ∃ j : EvenBelow upper, i.val + offset.val = j.val)) := by
  lynth

#guard match shiftSolver 4 0 with
  | .inl value => value.val = 0
  | .inr _ => false

#guard match shiftSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

private def universalSolver (upper forced : Nat) :
    { value : Bool // value = true ∧ ∀ i : OddBelow upper, i.val = forced } ⊕'
    (∀ value : Bool, ¬(value = true ∧ ∀ i : OddBelow upper, i.val = forced)) := by
  lynth

#guard match universalSolver 0 123 with
  | .inl value => value.val
  | .inr _ => false

#guard match universalSolver 2 1 with
  | .inl value => value.val
  | .inr _ => false

#guard match universalSolver 4 1 with
  | .inl _ => false
  | .inr _ => true

private def existentialSolver (upper forced : Nat) :
    { value : Bool // value = true ∧ ∃ i : OddBelow upper, i.val = forced } ⊕'
    (∀ value : Bool, ¬(value = true ∧ ∃ i : OddBelow upper, i.val = forced)) := by
  lynth

#guard match existentialSolver 0 1 with
  | .inl _ => false
  | .inr _ => true

#guard match existentialSolver 2 1 with
  | .inl value => value.val
  | .inr _ => false

private def productSolver (upper target : Nat) :
    { offset : Fin 4 // offset.val ≤ target ∧
      ∀ i : EvenBelow upper × Fin 2, i.1.val + i.2.val ≤ offset.val } ⊕'
    (∀ offset : Fin 4, ¬(offset.val ≤ target ∧
      ∀ i : EvenBelow upper × Fin 2, i.1.val + i.2.val ≤ offset.val)) := by
  lynth

#guard match productSolver 2 3 with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match productSolver 2 2 with
  | .inl _ => false
  | .inr _ => true

private def dependentSolver (upper target : Nat) :
    { offset : Fin 8 // offset.val = target ∧
      ∃ i : EvenBelow upper, ∃ j : OddBelow (i.val + 1), i.val + j.val = offset.val } ⊕'
    (∀ offset : Fin 8, ¬(offset.val = target ∧
      ∃ i : EvenBelow upper, ∃ j : OddBelow (i.val + 1), i.val + j.val = offset.val)) := by
  lynth

#guard match dependentSolver 4 7 with
  | .inl value => value.val = 7
  | .inr _ => false

#guard match dependentSolver 0 0 with
  | .inl _ => false
  | .inr _ => true

private def predicateSolver (upper target : Nat) (allowed : Nat → Bool) :
    { offset : Fin 4 //
      ∃ i : { n : Nat // n ≤ upper ∧ allowed n = true }, i.val + offset.val = target } ⊕'
    (∀ offset : Fin 4, ¬∃ i : { n : Nat // n ≤ upper ∧ allowed n = true },
      i.val + offset.val = target) := by
  lynth

#guard match predicateSolver 4 5 (fun n => n == 2) with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match predicateSolver 4 5 (fun _ => false) with
  | .inl _ => false
  | .inr _ => true

private def certifiedSolver :
    { solve : Nat → Nat → Option (Fin 4) //
      ∀ upper target, match solve upper target with
        | some offset => ∃ i : EvenBelow upper, i.val + offset.val = target
        | none => ¬∃ offset : Fin 4, ∃ i : EvenBelow upper,
            i.val + offset.val = target } := by
  lynth

#guard (certifiedSolver.val 4 7) == some 3
#guard (certifiedSolver.val 4 8).isNone
#guard (certifiedSolver.val 0 3) == some 3

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Quantified domains must use the ordinary facade"
  for name in [``existsSolver, ``shiftSolver, ``universalSolver, ``existentialSolver,
      ``productSolver, ``dependentSolver, ``predicateSolver, ``certifiedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected quantified-domain axiom {axiomName}"

end QuantifierDomainsTest
