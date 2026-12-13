module

public import Lynth.Finite.BVWord

/-! Metadata Boolean operations select constant, identity, or complement
circuits before forcing their symbolic operand. This stages arbitrary unary
Boolean truth tables and preserves lazy construction through helper calls. -/

namespace Lynth.Finite.BVWord

open Std.Tactic.BVDecide

@[expose, noinline] public def hostUnary (operation : Bool → Bool)
    (operand : Thunk (BVExpr 1)) : BVExpr 1 :=
  match operation false, operation true with
  | false, false => .const 0
  | false, true => operand.get
  | true, false => .un .not operand.get
  | true, true => .const 1

public theorem eval_hostUnary (assignment : BVExpr.Assignment) (operation : Bool → Bool)
    (operand : BVExpr 1) (value : Bool)
    (h : operand.eval assignment = BitVec.ofBool value) :
    (hostUnary operation (Thunk.mk fun _ => operand)).eval assignment =
      BitVec.ofBool (operation value) := by
  cases hf : operation false <;> cases ht : operation true <;> cases value <;>
    simp [hostUnary, hf, ht, h, BVExpr.eval_un, BVUnOp.eval_not, Thunk.get]

end Lynth.Finite.BVWord
