-- Expected to fail until the Meta solver supports dependent function outputs
-- whose values are bounded by proofs depending on their input index.
import Lynth

namespace FinDomain.Meta

abbrev Demand := Fin 4 → Fin 4

structure BoundedPick (i : Fin 4) where
  value : Nat
  value_le_index : value ≤ i.val

abbrev Allocation := (i : Fin 4) → BoundedPick i

def ValidAllocation (d : Demand) (a : Allocation) : Prop :=
  ∀ i, (a i).value = (d i).val

def CorrectAllocationSolver
    (solver : Demand → Option Allocation) : Prop :=
  (∀ d a, solver d = some a → ValidAllocation d a) ∧
  (∀ d, (∃ a, ValidAllocation d a) →
    ∃ a, solver d = some a) ∧
  (∀ d, solver d = none ↔
    ¬∃ a, ValidAllocation d a)

def allocationSolver :
    { solver : Demand → Option Allocation //
      CorrectAllocationSolver solver } := by
  lynth

end FinDomain.Meta
