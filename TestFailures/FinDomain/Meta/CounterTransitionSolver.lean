-- Expected to fail until the Meta solver can handle arbitrary finite
-- relations over custom structures and function-valued answers.
import Lynth

namespace FinDomain.Meta

structure Counter where
  enabled : Bool
  ticks : Nat
  ticks_lt_three : ticks < 3
deriving DecidableEq

abbrev TransitionInput := Counter → Counter → Bool
abbrev Transition := Counter → Counter

def ValidTransition (allowed : TransitionInput) (f : Transition) : Prop :=
  (∀ x, allowed x (f x) = true) ∧
  (∀ x y, f x = f y → x = y)

def CorrectTransitionSolver
    (solver : TransitionInput → Option Transition) : Prop :=
  (∀ allowed f, solver allowed = some f → ValidTransition allowed f) ∧
  (∀ allowed, (∃ f, ValidTransition allowed f) →
    ∃ f, solver allowed = some f) ∧
  (∀ allowed, solver allowed = none ↔
    ¬∃ f, ValidTransition allowed f)

def transitionSolver :
    { solver : TransitionInput → Option Transition //
      CorrectTransitionSolver solver } := by
  lynth

def identityAllowed : TransitionInput :=
  fun x y => decide (x = y)

def counterRank (c : Counter) : Nat :=
  (if c.enabled then 3 else 0) + c.ticks

def cycleAllowed : TransitionInput :=
  fun x y => decide (counterRank y = (counterRank x + 1) % 6)

def noAllowedTransitions : TransitionInput :=
  fun _ _ => false

-- Six sources can only reach four of the six target values.
def hallDeficient : TransitionInput :=
  fun _ y => decide (y.ticks < 2)

#guard (transitionSolver.1 identityAllowed).isSome
#guard (transitionSolver.1 cycleAllowed).isSome
#guard (transitionSolver.1 noAllowedTransitions).isNone
#guard (transitionSolver.1 hallDeficient).isNone

end FinDomain.Meta
