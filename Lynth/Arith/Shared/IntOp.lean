module

prelude
public import Init.Data.Int.Basic

namespace Lynth.Arith.Shared

public inductive IntBinOp where
  | add | sub | mul

@[expose] public def IntBinOp.eval : IntBinOp → Int → Int → Int
  | .add => Int.add
  | .sub => Int.sub
  | .mul => Int.mul

end Lynth.Arith.Shared
