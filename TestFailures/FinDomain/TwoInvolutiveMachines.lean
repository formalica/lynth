-- Expected to fail until structures containing finite-domain functions and
-- proof fields can be recognized as finite.
import Lynth

inductive State
  | left
  | right
deriving DecidableEq

structure Machine where
  next : State → State
  involutive : ∀ s, next (next s) = s

def twoMachines :
    { machines : Fin 2 → Machine // machines 0 ≠ machines 1 } := by
  lynth
