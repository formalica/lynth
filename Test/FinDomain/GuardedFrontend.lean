module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace GuardedFrontendTest

private def finiteSolver (bound target : Nat) :
    { value : Fin bound // value.val = target } ⊕'
    (∀ value : Fin bound, ¬value.val = target) := by
  lynth

#guard match finiteSolver 0 0 with
  | .inl _ => false
  | .inr _ => true

#guard match finiteSolver 3 2 with
  | .inl value => value.val.val = 2
  | .inr _ => false

#guard match finiteSolver 3 3 with
  | .inl _ => false
  | .inr _ => true

private def functionSolver (size alphabet target : Nat) :
    { value : Fin size → Fin alphabet // ∀ i, (value i).val = target } ⊕'
    (∀ value : Fin size → Fin alphabet, ¬∀ i, (value i).val = target) := by
  lynth

#guard match functionSolver 0 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match functionSolver 1 0 0 with
  | .inl _ => false
  | .inr _ => true

#guard match functionSolver 4 3 2 with
  | .inl value => (List.finRange 4).all fun i => (value.val i).val == 2
  | .inr _ => false

#guard match functionSolver 4 3 3 with
  | .inl _ => false
  | .inr _ => true

private abbrev Positive (upper : Nat) := { value : Nat // 1 ≤ value ∧ value ≤ upper }

private def positiveSolver (upper target : Nat) :
    { value : Positive upper // value.val = target } ⊕'
    (∀ value : Positive upper, ¬value.val = target) := by
  lynth

#guard match positiveSolver 0 0 with
  | .inl _ => false
  | .inr _ => true

#guard match positiveSolver 5 3 with
  | .inl value => value.val.val = 3
  | .inr _ => false

#guard match positiveSolver 5 0 with
  | .inl _ => false
  | .inr _ => true

#guard match positiveSolver 5 6 with
  | .inl _ => false
  | .inr _ => true

private def positiveFunctionSolver (size upper target : Nat) :
    { value : Fin size → Positive upper // ∀ i, (value i).val = target } ⊕'
    (∀ value : Fin size → Positive upper, ¬∀ i, (value i).val = target) := by
  lynth

#guard match positiveFunctionSolver 0 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match positiveFunctionSolver 1 0 0 with
  | .inl _ => false
  | .inr _ => true

#guard match positiveFunctionSolver 4 5 2 with
  | .inl value => (List.finRange 4).all fun i => (value.val i).val == 2
  | .inr _ => false

#guard match positiveFunctionSolver 4 5 0 with
  | .inl _ => false
  | .inr _ => true

private def proofQuantifierSolver (bound target : Nat) :
    { value : Fin (bound + 1) // ∀ h : value.val < bound,
      (⟨value.val, h⟩ : Fin bound).val = target } ⊕'
    (∀ value : Fin (bound + 1), ¬∀ h : value.val < bound,
      (⟨value.val, h⟩ : Fin bound).val = target) := by
  lynth

#guard match proofQuantifierSolver 0 99 with
  | .inl _ => true
  | .inr _ => false

private def productSolver (bound upper left right : Nat) :
    { value : Fin bound × Positive upper // value.1.val = left ∧ value.2.val = right } ⊕'
    (∀ value : Fin bound × Positive upper, ¬(value.1.val = left ∧ value.2.val = right)) := by
  lynth

#guard match productSolver 3 5 2 4 with
  | .inl value => value.val.1.val = 2 ∧ value.val.2.val = 4
  | .inr _ => false

#guard match productSolver 0 5 0 4 with
  | .inl _ => false
  | .inr _ => true

#guard match productSolver 3 0 2 0 with
  | .inl _ => false
  | .inr _ => true

private def ordinaryPositive : { value : Positive 5 // value.val = 3 } := by
  lynth

#guard ordinaryPositive.val.val = 3

private def ordinaryFunction :
    { value : Fin 2 → Positive 5 // ∀ i, (value i).val = i.val + 1 } := by
  lynth

#guard (ordinaryFunction.val 0).val = 1 ∧ (ordinaryFunction.val 1).val = 2

private def metaSolver :
    { solve : (bound : Nat) → (Fin bound → Bool) → Option (Fin bound) //
      ∀ bound problem, match solve bound problem with
      | some value => problem value = true
      | none => ¬∃ value, problem value = true } := by
  lynth

#guard (metaSolver.val 0 (fun i => Fin.elim0 i)).isNone

#guard match metaSolver.val 4 (fun i => i.val == 2) with
  | some value => value.val = 2
  | none => false

#guard (metaSolver.val 4 (fun _ => false)).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Guarded frontends must use the ordinary facade"
  for name in [``finiteSolver, ``functionSolver, ``positiveSolver,
      ``positiveFunctionSolver, ``proofQuantifierSolver, ``productSolver,
      ``ordinaryPositive, ``ordinaryFunction, ``metaSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected guarded frontend axiom {axiomName}"

end GuardedFrontendTest
