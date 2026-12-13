module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace StructureGuardsTest

private structure Machine (size : Nat) where
  next : Fin (size + 1) → Fin (size + 1)
  involutive : ∀ value, next (next value) = value

private def machineSolver (size target : Nat) :
    { machine : Machine size // (machine.next 0).val = target } ⊕'
    (∀ machine : Machine size, ¬((machine.next 0).val = target)) := by
  lynth

#guard match machineSolver 2 1 with
  | .inl machine => (machine.val.next 0).val = 1 ∧ machine.val.next (machine.val.next 0) = 0
  | .inr _ => false

#guard match machineSolver 2 3 with
  | .inl _ => false
  | .inr _ => true

private def twoMachines :
    { machines : Fin 2 → Machine 1 // machines 0 ≠ machines 1 } := by
  lynth

#guard (twoMachines.val 0).next 0 != (twoMachines.val 1).next 0

private structure ProofChain where
  value : Bool
  valid : value = true
  rest : valid = valid

private def proofChain : { value : ProofChain // True } := by
  lynth

#guard proofChain.val.value

private structure Impossible : Type where
  impossible : False

private def impossibleSolver :
    { value : Impossible // True } ⊕' (∀ value : Impossible, ¬True) := by
  lynth

#guard match impossibleSolver with
  | .inl _ => false
  | .inr _ => true

private def permutationSolver (size target : Nat) :
    { permutation : Equiv.Perm (Fin (size + 1)) //
      (permutation 0).val = target ∧ permutation.symm (permutation 0) = 0 } ⊕'
    (∀ permutation : Equiv.Perm (Fin (size + 1)),
      ¬((permutation 0).val = target ∧ permutation.symm (permutation 0) = 0)) := by
  lynth

#guard match permutationSolver 2 1 with
  | .inl permutation => (permutation.val 0).val = 1 ∧
      permutation.val.symm (permutation.val 0) = 0
  | .inr _ => false

#guard match permutationSolver 2 3 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Structure guards must use the ordinary facade"
  for name in [``machineSolver, ``twoMachines, ``proofChain,
      ``impossibleSolver, ``permutationSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected structure guard axiom {axiomName}"

end StructureGuardsTest
