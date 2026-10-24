-- Meta version of subset sum over a fixed-width vector. Both the weights and
-- target are bounded finite types, and the solver returns a Boolean choice
-- function for the indices.
import Lynth

namespace FinDomain.Meta

abbrev SubsetSumProblem := (Fin 4 → Fin 4) × Fin 9
abbrev SubsetChoice := Fin 4 → Bool

def selectedSum (weights : Fin 4 → Fin 4) (chosen : SubsetChoice) : Nat :=
  (List.finRange 4).foldl (fun total i =>
    if chosen i then total + (weights i).val else total) 0

def ValidSubsetSum (problem : SubsetSumProblem) (chosen : SubsetChoice) : Prop :=
  selectedSum problem.1 chosen = problem.2.val

def CorrectSubsetSumSolver
    (solver : SubsetSumProblem → Option SubsetChoice) : Prop :=
  (∀ problem chosen, solver problem = some chosen →
    ValidSubsetSum problem chosen) ∧
  (∀ problem, (∃ chosen, ValidSubsetSum problem chosen) →
    ∃ chosen, solver problem = some chosen) ∧
  (∀ problem, solver problem = none ↔
    ¬∃ chosen, ValidSubsetSum problem chosen)

def subsetSumSolver :
    { solver : SubsetSumProblem → Option SubsetChoice //
      CorrectSubsetSumSolver solver } := by
  lynth

def unitWeights : Fin 4 → Fin 4 := fun _ => 1

#guard (subsetSumSolver.1 (unitWeights, 2)).isSome
#guard (subsetSumSolver.1 (unitWeights, 5)).isNone

end FinDomain.Meta
