module

import Lynth
import Test.FinDomain.ExportedSolver
public meta import Test.FinDomain.ExportedSolver

namespace ExportedSolverConsumerTest

#guard match ExportedSolverTest.complement 8 (fun i => i.val % 2 == 0) with
  | .inl output => (List.finRange 8).all fun i => output.val i == (i.val % 2 == 1)
  | .inr _ => false

#guard match ExportedSolverTest.complement 0 (fun i => Fin.elim0 i) with
  | .inl _ => true
  | .inr _ => false

private theorem sound (size : Nat) (input : Fin size → Bool) :
    match ExportedSolverTest.complement size input with
    | .inl output => ∀ i, output.val i = !input i
    | .inr _ => True := by
  cases ExportedSolverTest.complement size input with
  | inl output => exact output.property
  | inr _ => trivial

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Exported solver consumers must use ordinary imports"

end ExportedSolverConsumerTest
