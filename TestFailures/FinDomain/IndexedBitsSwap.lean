-- Expected to fail until indexed recursive datatypes with finitely many
-- inhabitants at a fixed index can be enumerated.
import Lynth

inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {n : Nat} (head : Bool) (tail : Bits n) : Bits (n + 1)

def swapTwo : Bits 2 → Bits 2
  | Bits.cons x (Bits.cons y Bits.nil) =>
      Bits.cons y (Bits.cons x Bits.nil)

def bitsSwapSolver :
    { f : Bits 2 → Bits 2 // ∀ b, f b = swapTwo b } := by
  lynth
