-- Expected to fail until the Meta solver handles finite structures that
-- contain functions and proof fields, including function-valued answers.
import Lynth

namespace FinDomain.Meta

inductive State
  | left
  | right
deriving DecidableEq

structure Machine where
  next : State → State
  involutive : ∀ s, next (next s) = s

abbrev MachinePair := Fin 2 → Machine
abbrev MachinePairProblem := Machine → Machine → Bool

def ValidMachinePair (problem : MachinePairProblem)
    (pair : MachinePair) : Prop :=
  pair 0 ≠ pair 1 ∧ problem (pair 0) (pair 1) = true

def CorrectMachinePairSolver
    (solver : MachinePairProblem → Option MachinePair) : Prop :=
  (∀ problem pair, solver problem = some pair →
    ValidMachinePair problem pair) ∧
  (∀ problem, (∃ pair, ValidMachinePair problem pair) →
    ∃ pair, solver problem = some pair) ∧
  (∀ problem, solver problem = none ↔
    ¬∃ pair, ValidMachinePair problem pair)

def machinePairSolver :
    { solver : MachinePairProblem → Option MachinePair //
      CorrectMachinePairSolver solver } := by
  lynth

def differentAtLeft : MachinePairProblem :=
  fun first second =>
    decide (first.next State.left ≠ second.next State.left)

def noMachinePairs : MachinePairProblem :=
  fun _ _ => false

#guard (machinePairSolver.1 differentAtLeft).isSome
#guard (machinePairSolver.1 noMachinePairs).isNone

end FinDomain.Meta
