module

import Lean
public meta import Lean.Expr

/-! Candidate bounds follow primitive relations through Boolean connectives
and binders. Scoped values cannot escape into metadata bounds. Callers must
prove that the complete source predicate implies any accepted bound. -/

meta section
namespace Lynth.Finite.BoundCandidates
open Lean Meta

private partial def collect (operands : Array FVarId) (source : Expr) : MetaM (Array Expr) := do
  if source.hasLooseBVars then return #[]
  let dependent (value : Expr) := operands.any value.containsFVar
  let source ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred source fun value =>
      pure (!([``Nat.le, ``Nat.lt, ``Eq, ``And, ``Or].any value.isAppOf))
  if let some (left, right) := source.app2? ``And then
    return (← collect operands left) ++ (← collect operands right)
  if let some (left, right) := source.app2? ``Or then
    let left ← collect operands left
    let right ← collect operands right
    let bounds := left ++ right
    if left.isEmpty || right.isEmpty then return bounds
    let upper := bounds.foldl (fun upper bound => mkApp2 (mkConst ``Nat.max) upper bound)
      bounds[0]!
    return bounds.push upper
  if let some (left, right) := source.app2? ``Nat.le then
    return if dependent left && !dependent right
      then #[right] else #[]
  if let some (left, right) := source.app2? ``Nat.lt then
    return if dependent left && !dependent right
      then #[right] else #[]
  if let some (type, left, right) := source.eq? then
    if ← isDefEq type (mkConst ``Nat) then
      if dependent left && !dependent right then
        return #[right]
      if dependent right && !dependent left then
        return #[left]
    return #[]
  match source with
  | .app function argument =>
    return (← collect operands function) ++ (← collect operands argument)
  | .forallE name type body info =>
    let domain ← if ← isProp type then collect operands type else pure #[]
    let body ← withLocalDecl name info type fun value => do
      let result ← collect (operands.push value.fvarId!) (body.instantiate1 value)
      return result.filter fun candidate => !candidate.containsFVar value.fvarId!
    return domain ++ body
  | .lam name type body info =>
    withLocalDecl name info type fun value => do
      let result ← collect (operands.push value.fvarId!) (body.instantiate1 value)
      return result.filter fun candidate => !candidate.containsFVar value.fvarId!
  | .mdata _ body => collect operands body
  | _ => return #[]


end Lynth.Finite.BoundCandidates
