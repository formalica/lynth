-- Meta version of the minimum-distance code problem. The problem input is
-- a distance threshold; the returned code is a table of four 5-bit words.
-- This tests pairwise metric constraints over function-valued candidates.
import Lynth

namespace FinDomain.Meta

abbrev Codeword := Fin 5 → Bool
abbrev Code := Fin 4 → Codeword
abbrev CodeProblem := Fin 7

def hammingDistance (left right : Codeword) : Nat :=
  (List.finRange 5).foldl (fun distance i =>
    if left i == right i then distance else distance + 1) 0

def ValidCode (minimumDistance : CodeProblem) (code : Code) : Prop :=
  ∀ i j : Fin 4, i ≠ j →
    minimumDistance.val ≤ hammingDistance (code i) (code j)

def CorrectCodeSolver
    (solver : CodeProblem → Option Code) : Prop :=
  (∀ minimumDistance code, solver minimumDistance = some code →
    ValidCode minimumDistance code) ∧
  (∀ minimumDistance,
    (∃ code, ValidCode minimumDistance code) →
    ∃ code, solver minimumDistance = some code) ∧
  (∀ minimumDistance, solver minimumDistance = none ↔
    ¬∃ code, ValidCode minimumDistance code)

def distanceCodeSolver :
    { solver : CodeProblem → Option Code //
      CorrectCodeSolver solver } := by
  lynth

#guard (distanceCodeSolver.1 3).isSome
#guard (distanceCodeSolver.1 6).isNone

end FinDomain.Meta
