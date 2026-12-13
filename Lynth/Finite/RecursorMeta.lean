module

import Lean
import Lynth.Finite.Recursion

/-! Lower primitive metadata-bounded recursion before scalar interpretation.
The recursion motive must be definitionally constant; genuinely dependent
state layouts require a separate certified representation. -/

meta section

namespace Lynth.Finite.RecursorMeta

open Lean Meta

private def lowerHead? (source : Expr) (primary : FVarId) : MetaM (Option (Expr × Expr)) := do
  unless source.isAppOf ``Nat.rec && source.getAppNumArgs ≥ 4 do return none
  unless source.containsFVar primary do return none
  let arguments := source.getAppArgs
  if arguments[3]!.containsFVar primary then return none
  let checkpoint ← Meta.saveState
  let state ← inferType arguments[1]!
  if ← isProp state then return none
  let constantMotive ← withLocalDeclD `iteration (mkConst ``Nat) fun iteration =>
    mkLambdaFVars #[iteration] state
  unless ← isDefEq arguments[0]! constantMotive do
    checkpoint.restore
    return none
  let mut equality ← mkAppM ``natRec_eq_fold #[arguments[1]!, arguments[2]!, arguments[3]!]
  for argument in arguments.extract 4 arguments.size do
    equality ← mkAppM ``congrFun #[equality, argument]
  let some (_, _, lowered) := (← inferType equality).eq? | return none
  equality ← mkExpectedTypeHint equality (← mkEq source lowered)
  checkWithKernel equality
  return some (lowered, equality)

private def lower? (source : Expr) (primary : FVarId) : MetaM (Option (Expr × Expr)) := do
  unless source.containsFVar primary && (source.find? (·.isAppOf ``Nat.rec)).isSome do
    return none
  if let some lowered ← lowerHead? source primary then return some lowered
  let context ← Simp.mkContext
    { zetaDelta := true, letToHave := false, implicitDefEqProofs := false } #[] {}
  let defaults := Simp.mkDefaultMethodsCore #[]
  let methods := { defaults with
    pre := fun value => do
      if (← isProof value) || (← isType value) then return .done { expr := value }
      if let some (lowered, equality) ← lowerHead? value primary then
        return .visit { expr := lowered, proof? := some equality }
      defaults.pre value }
  let (result, _) ← Simp.mainCore source context {} (methods := methods)
  if result.expr == source then return none
  let equality ← mkExpectedTypeHint (← result.getProof) (← mkEq source result.expr)
  checkWithKernel equality
  return some (result.expr, equality)

end Lynth.Finite.RecursorMeta
