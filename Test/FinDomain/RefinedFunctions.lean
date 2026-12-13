module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace RefinedFunctionsTest

private abbrev OddBelow (upper : Nat) := { n : Nat // n < upper ∧ n % 2 = 1 }

private def functionSolver (upper : Nat) (required : Bool) :
    { values : OddBelow upper → Bool //
      (∀ i, values i = true) ∧ ∃ i, values i = required } ⊕'
    (∀ values : OddBelow upper → Bool,
      ¬((∀ i, values i = true) ∧ ∃ i, values i = required)) := by
  lynth

#guard match functionSolver 0 true with
  | .inl _ => false
  | .inr _ => true

#guard match functionSolver 2 true with
  | .inl value => value.val ⟨1, by decide⟩
  | .inr _ => false

#guard match functionSolver 2 false with
  | .inl _ => false
  | .inr _ => true

private def curriedSolver (upper target : Nat) :
    { values : OddBelow upper → Fin 2 → Fin 4 //
      ∀ i j, (values i j).val = target } ⊕'
    (∀ values : OddBelow upper → Fin 2 → Fin 4,
      ¬∀ i j, (values i j).val = target) := by
  lynth

#guard match curriedSolver 2 3 with
  | .inl value => value.val ⟨1, by decide⟩ 0 = 3
  | .inr _ => false

#guard match curriedSolver 2 4 with
  | .inl _ => false
  | .inr _ => true

#guard match curriedSolver 0 100 with
  | .inl _ => true
  | .inr _ => false

private def selectedSolver (upper target : Nat) :
    { answer : OddBelow upper × (OddBelow upper → Fin 4) //
      (answer.2 answer.1).val = target } ⊕'
    (∀ answer : OddBelow upper × (OddBelow upper → Fin 4),
      ¬(answer.2 answer.1).val = target) := by
  lynth

#guard match selectedSolver 2 3 with
  | .inl answer => answer.val.2 answer.val.1 = 3
  | .inr _ => false

#guard match selectedSolver 2 4 with
  | .inl _ => false
  | .inr _ => true

#guard match selectedSolver 0 0 with
  | .inl _ => false
  | .inr _ => true

private def higherOrderSolver (upper : Nat) (accept : (OddBelow upper → Bool) → Bool) :
    { values : OddBelow upper → Bool // accept values = true } ⊕'
    (∀ values : OddBelow upper → Bool, ¬ accept values = true) := by
  lynth

#guard match higherOrderSolver 2 (fun values => values ⟨1, by decide⟩) with
  | .inl values => values.val ⟨1, by decide⟩
  | .inr _ => false

#guard match higherOrderSolver 0 (fun _ => false) with
  | .inl _ => false
  | .inr _ => true

#guard match higherOrderSolver 0 (fun _ => true) with
  | .inl _ => true
  | .inr _ => false

private def optionalSolver (upper : Nat) (required : Bool) :
    { values : Option (OddBelow upper) → Bool //
      (∀ i, values i = true) ∧ ∃ i, values i = required } ⊕'
    (∀ values : Option (OddBelow upper) → Bool,
      ¬((∀ i, values i = true) ∧ ∃ i, values i = required)) := by
  lynth

#guard match optionalSolver 0 true with
  | .inl value => value.val none
  | .inr _ => false

#guard match optionalSolver 0 false with
  | .inl _ => false
  | .inr _ => true

private abbrev Supported (upper : Nat) :=
  { n : Nat // n ≤ upper ∧ ∃ i : OddBelow upper, i.val = n }

private def nestedValiditySolver (upper target : Nat) :
    { offset : Fin 4 // ∃ i : Supported upper, i.val + offset.val = target } ⊕'
    (∀ offset : Fin 4, ¬∃ i : Supported upper, i.val + offset.val = target) := by
  lynth

#guard match nestedValiditySolver 4 6 with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match nestedValiditySolver 4 7 with
  | .inl _ => false
  | .inr _ => true

#guard match nestedValiditySolver 0 0 with
  | .inl _ => false
  | .inr _ => true

private def certifiedSolver :
    { solve : (upper : Nat) → Bool → Option (OddBelow upper → Bool) //
      ∀ upper required, match solve upper required with
        | some values => (∀ i, values i = true) ∧ ∃ i, values i = required
        | none => ¬∃ values : OddBelow upper → Bool,
            (∀ i, values i = true) ∧ ∃ i, values i = required } := by
  lynth

#guard (certifiedSolver.val 0 true).isNone
#guard match certifiedSolver.val 2 true with
  | some values => values ⟨1, by decide⟩
  | none => false
#guard (certifiedSolver.val 2 false).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Refined functions must use the ordinary facade"
  for name in [``functionSolver, ``curriedSolver, ``selectedSolver, ``higherOrderSolver,
      ``optionalSolver, ``nestedValiditySolver, ``certifiedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected refined-function axiom {axiomName}"

end RefinedFunctionsTest
