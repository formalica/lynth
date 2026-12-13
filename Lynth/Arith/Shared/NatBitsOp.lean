module

prelude
public import Init.Data.Nat.Bitwise.Basic

namespace Lynth.Arith.Shared

public inductive NatBitsOp where
  | bitAnd
  | bitOr
  | bitXor
  | shiftLeft
  | shiftRight
  deriving BEq

@[expose] public def NatBitsOp.eval (operation : NatBitsOp) (a b : Nat) : Nat :=
  match operation with
  | .bitAnd => Nat.land a b
  | .bitOr => Nat.lor a b
  | .bitXor => Nat.xor a b
  | .shiftLeft => Nat.shiftLeft a b
  | .shiftRight => Nat.shiftRight a b

end Lynth.Arith.Shared
