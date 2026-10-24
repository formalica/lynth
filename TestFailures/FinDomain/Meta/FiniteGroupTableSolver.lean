-- Meta version of the finite-group table problem. The input is an arbitrary
-- allowed-output relation for the operation table; the solver must find a
-- group table and identity compatible with it, or report that none exists.
-- This exercises algebraic laws and a function-table-valued answer.
import Lynth

namespace FinDomain.Meta

abbrev GroupOperation := Fin 3 → Fin 3 → Fin 3
abbrev GroupCandidate := GroupOperation × Fin 3
abbrev GroupProblem := Fin 3 → Fin 3 → Fin 3 → Bool

def ValidGroupCandidate
    (allowed : GroupProblem) (candidate : GroupCandidate) : Prop :=
  (∀ a b c : Fin 3,
    candidate.1 (candidate.1 a b) c = candidate.1 a (candidate.1 b c)) ∧
  (∀ a : Fin 3,
    candidate.1 candidate.2 a = a ∧ candidate.1 a candidate.2 = a) ∧
  (∀ a b : Fin 3, allowed a b (candidate.1 a b) = true)

def CorrectGroupSolver
    (solver : GroupProblem → Option GroupCandidate) : Prop :=
  (∀ allowed candidate, solver allowed = some candidate →
    ValidGroupCandidate allowed candidate) ∧
  (∀ allowed, (∃ candidate, ValidGroupCandidate allowed candidate) →
    ∃ candidate, solver allowed = some candidate) ∧
  (∀ allowed, solver allowed = none ↔
    ¬∃ candidate, ValidGroupCandidate allowed candidate)

def groupTableSolver :
    { solver : GroupProblem → Option GroupCandidate //
      CorrectGroupSolver solver } := by
  lynth

def allTablesAllowed : GroupProblem := fun _ _ _ => true

def zeroOutputOnly : GroupProblem := fun _ _ output => decide (output = 0)

#guard (groupTableSolver.1 allTablesAllowed).isSome
#guard (groupTableSolver.1 zeroOutputOnly).isNone

end FinDomain.Meta
