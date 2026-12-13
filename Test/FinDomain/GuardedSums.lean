module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace GuardedSumsTest

private abbrev Item (upper : Nat) := { n : Nat // n < upper ∧ n % 2 = 1 }

private def optionSolver (upper target : Nat) :
    { value : Option (Item upper) //
      value.isSome = true ∧ (value.map Subtype.val).getD 0 = target } ⊕'
    (∀ value : Option (Item upper),
      ¬(value.isSome = true ∧ (value.map Subtype.val).getD 0 = target)) := by
  lynth

#guard match optionSolver 4 3 with
  | .inl value => (value.val.map Subtype.val).getD 0 = 3
  | .inr _ => false

#guard match optionSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

#guard match optionSolver 0 0 with
  | .inl _ => false
  | .inr _ => true

private def functionSolver (upper target : Nat) :
    { values : Fin 2 → Option (Item upper) // ∀ i,
      (values i).isSome = true ∧ ((values i).map Subtype.val).getD 0 = target } ⊕'
    (∀ values : Fin 2 → Option (Item upper), ¬∀ i,
      (values i).isSome = true ∧ ((values i).map Subtype.val).getD 0 = target) := by
  lynth

#guard match functionSolver 4 3 with
  | .inl values => ((values.val 0).map Subtype.val).getD 0 = 3
  | .inr _ => false

#guard match functionSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

#guard match functionSolver 0 0 with
  | .inl _ => false
  | .inr _ => true

private def sumValue (upper : Nat) (value : Item upper ⊕ Fin 2) : Nat :=
  value.elim Subtype.val (fun i => i.val + upper)

private def sumSolver (upper target : Nat) :
    { value : Item upper ⊕ Fin 2 // sumValue upper value = target } ⊕'
    (∀ value : Item upper ⊕ Fin 2, ¬sumValue upper value = target) := by
  lynth

#guard match sumSolver 4 1 with
  | .inl value => sumValue 4 value.val = 1
  | .inr _ => false

#guard match sumSolver 4 4 with
  | .inl value => sumValue 4 value.val = 4
  | .inr _ => false

#guard match sumSolver 4 2 with
  | .inl _ => false
  | .inr _ => true

#guard match sumSolver 0 1 with
  | .inl value => value.val = .inr 1
  | .inr _ => false

private inductive Envelope (upper : Nat) where
  | absent
  | counted (value : Item upper)
  | flag (value : Bool)

private def Valid {upper : Nat} (target : Nat) : Envelope upper → Prop
  | .absent => False
  | .counted value => value.val = target
  | .flag value => value = true ∧ target = 0

private def constructorSolver (upper target : Nat) :
    { value : Envelope upper // Valid target value } ⊕'
    (∀ value : Envelope upper, ¬Valid target value) := by
  lynth

#guard match constructorSolver 4 3 with
  | .inl value => match value.val with
    | .counted item => item.val = 3
    | _ => False
  | .inr _ => false

#guard match constructorSolver 0 0 with
  | .inl value => match value.val with
    | .flag flag => flag
    | _ => false
  | .inr _ => false

#guard match constructorSolver 0 1 with
  | .inl _ => false
  | .inr _ => true

private inductive Void : Type

private def emptyPayloadSolver (required : Bool) :
    { value : Option Void // value.isSome = required } ⊕'
    (∀ value : Option Void, ¬value.isSome = required) := by
  lynth

#guard match emptyPayloadSolver false with
  | .inl value => value.val.isNone
  | .inr _ => false

#guard match emptyPayloadSolver true with
  | .inl _ => false
  | .inr _ => true

private def certifiedSolver :
    { solve : (upper target : Nat) → Option (Envelope upper) //
      ∀ upper target, match solve upper target with
        | some value => Valid target value
        | none => ¬∃ value : Envelope upper, Valid target value } := by
  lynth

#guard (certifiedSolver.val 4 3).isSome
#guard (certifiedSolver.val 0 0).isSome
#guard (certifiedSolver.val 0 1).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Guarded sums must use the ordinary facade"
  for name in [``optionSolver, ``functionSolver, ``sumSolver, ``constructorSolver,
      ``emptyPayloadSolver, ``certifiedSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected guarded-sum axiom {axiomName}"

end GuardedSumsTest
