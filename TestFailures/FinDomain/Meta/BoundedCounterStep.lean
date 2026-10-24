-- Expected to fail until the Meta solver handles arbitrary relations over
-- custom structures with Nat fields bounded by proofs.
import Lynth

namespace FinDomain.Meta

structure Counter where
  enabled : Bool
  ticks : Nat
  ticks_lt_three : ticks < 3
deriving DecidableEq

def counterStep (c : Counter) : Counter :=
  { enabled := c.enabled
    ticks := (c.ticks + 1) % 3
    ticks_lt_three := Nat.mod_lt _ (by decide) }

abbrev CounterRelation := Counter → Counter → Bool

def CorrectCounterSolver
    (solver : CounterRelation → Counter → Option Counter) : Prop :=
  (∀ relation x y, solver relation x = some y → relation x y = true) ∧
  (∀ relation x, (∃ y, relation x y = true) →
    ∃ y, solver relation x = some y) ∧
  (∀ relation x, solver relation x = none ↔
    ¬∃ y, relation x y = true)

def counterSolver :
    { solver : CounterRelation → Counter → Option Counter //
      CorrectCounterSolver solver } := by
  lynth

def counterStepRelation : CounterRelation :=
  fun x y => decide (y = counterStep x)

def noCounterTransitions : CounterRelation :=
  fun _ _ => false

def sampleCounter : Counter :=
  { enabled := false, ticks := 0, ticks_lt_three := by decide }

#guard (counterSolver.1 counterStepRelation sampleCounter).isSome
#guard (counterSolver.1 noCounterTransitions sampleCounter).isNone

end FinDomain.Meta
