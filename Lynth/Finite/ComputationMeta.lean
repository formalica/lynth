module

import Lean
import Lynth.Finite.Guarded
import Lynth.Finite.BVState

/-! Expose an applied helper up to the next kernel eliminator, keeping the
original finite discriminator visible. Unfolding the eliminator's major
prematurely can hide its representation behind a mapped unbounded result. -/

meta section

namespace Lynth.Finite.ComputationMeta

open Lean Meta

private def expose (source : Expr) : MetaM Expr :=
  withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred source fun value => do
      if value.isAppOf ``Guarded.value || value.isAppOf ``Codec.observeWord then return false
      if let some name := value.getAppFn.constName? then
        if isCasesOnLike (← getEnv) name || (← getMatcherInfo? name).isSome then return false
        let environment ← getEnv
        if environment.find? name matches some (.recInfo _) then return false
        if Lean.isExtern environment name ||
            (Lean.Compiler.getImplementedBy? environment name).isSome then return false
      return true

private def expand (source : Expr) (primary : FVarId) : MetaM Expr := do
  let result ← Meta.transform source (pre := fun value => do
    if !value.containsFVar primary then return .done value
    if value.hasLooseBVars then return .continue
    if ← isProof value then return .done value
    if (← isType value) && !(← isProp value) then return .done value
    if [``Guarded.value, ``Codec.observeWord, ``Std.Tactic.BVDecide.BVExpr.eval,
        ``BVInput.pack, ``Fin.val].any value.isAppOf then return .done value
    if value.isAppOf ``decide then return .continue
    if value != source then
      let type ← whnf (← inferType value)
      if type.isForall || [``Nat, ``Int, ``Bool].any type.isConstOf ||
          type.isAppOf ``BitVec || type.isAppOf ``Fin || type.isAppOf ``Decidable then
        return .continue
    let reduced ← expose value
    if reduced != value then return .visit reduced
    return .continue)
  if result != source then
    let equality ← mkExpectedTypeHint (← mkEqRefl source) (← mkEq source result)
    checkWithKernel equality
  return result

end Lynth.Finite.ComputationMeta
