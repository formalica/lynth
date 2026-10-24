-- Expected to fail until the Meta solver handles recursive datatypes whose
-- finite domain is established by a depth bound.
import Lynth

namespace FinDomain.Meta

inductive BoolTree where
  | leaf : Bool → BoolTree
  | node : BoolTree → BoolTree → BoolTree
deriving DecidableEq

def BoolTree.depth : BoolTree → Nat
  | .leaf _ => 0
  | .node left right => max left.depth right.depth + 1

def BoolTree.containsTrue : BoolTree → Bool
  | .leaf value => value
  | .node left right => left.containsTrue || right.containsTrue

abbrev ShallowTree := { t : BoolTree // t.depth ≤ 1 }
abbrev ClassifierProblem := ShallowTree → Bool → Bool

def CorrectClassifierSolver
    (solver : ClassifierProblem → ShallowTree → Option Bool) : Prop :=
  (∀ problem t b, solver problem t = some b → problem t b = true) ∧
  (∀ problem t, (∃ b, problem t b = true) →
    ∃ b, solver problem t = some b) ∧
  (∀ problem t, solver problem t = none ↔
    ¬∃ b, problem t b = true)

def classifierSolver :
    { solver : ClassifierProblem → ShallowTree → Option Bool //
      CorrectClassifierSolver solver } := by
  lynth

def treeTruthProblem : ClassifierProblem :=
  fun t b => decide (b = t.val.containsTrue)

def noClassifierValue : ClassifierProblem :=
  fun _ _ => false

def sampleTree : ShallowTree :=
  ⟨.leaf true, by decide⟩

#guard (classifierSolver.1 treeTruthProblem sampleTree).isSome
#guard (classifierSolver.1 noClassifierValue sampleTree).isNone

end FinDomain.Meta
