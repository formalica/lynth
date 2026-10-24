-- Expected to fail until finite structures with bounded Nat fields are
-- recognized and functions over them can be synthesized.
import Lynth

structure Counter where
  enabled : Bool
  ticks : Nat
  ticks_lt_three : ticks < 3
deriving DecidableEq

def counterStep (c : Counter) : Counter :=
  { enabled := c.enabled
    ticks := (c.ticks + 1) % 3
    ticks_lt_three := Nat.mod_lt _ (by decide) }

def CounterStepSpec (f : Counter → Counter) : Prop :=
  ∀ c, f c = counterStep c

def counterStepSolver :
    { f : Counter → Counter // CounterStepSpec f } := by
  lynth
