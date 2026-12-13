module

prelude
public import Init.Data.Nat.Div.Basic

namespace Lynth.Arith.Shared

public inductive NatBinOp where
  | add | mul | sub | div | mod
  deriving BEq, DecidableEq

@[expose] public def NatBinOp.eval : NatBinOp → Nat → Nat → Nat
  | .add => Nat.add
  | .mul => Nat.mul
  | .sub => Nat.sub
  | .div => Nat.div
  | .mod => Nat.mod

end Lynth.Arith.Shared
