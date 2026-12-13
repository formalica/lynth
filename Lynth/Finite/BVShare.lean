module

public import Lynth.Finite.BVInput
public import Init.ShareCommon
import all Init.ShareCommon

/-! Canonicalize repeated generated subexpressions before bitblasting. Lean's
sharing primitive is definitionally the identity. Its native implementation
interns equal constructor data, making the existing bitblaster's pointer
equality shortcut effective for independently generated copies of a subtree. -/

namespace Lynth.Finite

@[expose] public def ReifiedBV.share {α : Type} {predicate : α → Prop}
    (reified : ReifiedBV α predicate) : ReifiedBV α predicate where
  codec := reified.codec
  expr := ShareCommon.shareCommon' reified.expr
  correct := by
    intro bits
    simpa only [ShareCommon.shareCommon'] using reified.correct bits

end Lynth.Finite
