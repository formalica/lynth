module

import Lean
public meta import Lean.Expr

/-! Scope-aware reuse of an expression parameterized by local loop indices.
Both its parameter types and its source expression form the cache key. -/

meta section

namespace Lynth.Finite.ExprFamilyMeta

open Lean Meta

private structure View where
  key : Expr
  parameters : Array Expr

private def layoutRoots (bits : Expr) : MetaM (Array FVarId) := do
  let context ← getLCtx
  let ids := context.getFVarIds
  let mut used := Lean.collectFVars {} bits
  for id in ids do
    let declaration := context.get! id
    let type ← whnf declaration.type
    if type.isForall || (← isProof (mkFVar id)) || (← isType (mkFVar id)) then
      used := Lean.collectFVars used (mkFVar id)
  for id in ids.reverse do
    if used.fvarIds.contains id then
      let declaration := context.get! id
      used := Lean.collectFVars used declaration.type
      if let some value := declaration.value? then
        used := Lean.collectFVars used value
  return ids.filter used.fvarIds.contains

private def prepare (source : Expr) (roots : Array FVarId) : MetaM (Option View) := do
  let source ← instantiateMVars source
  let context ← getLCtx
  let ids := context.getFVarIds
  let mut used := Lean.collectFVars {} source
  for id in ids.reverse do
    if used.fvarIds.contains id then
      used := Lean.collectFVars used (context.get! id).type
  let ids := ids.filter fun id => used.fvarIds.contains id && !roots.contains id
  if ids.isEmpty then return none
  for id in ids do
    if (context.get! id).isLet then return none
  let parameters := ids.map mkFVar
  unless ← parameters.anyM (fun parameter => return !(← isProof parameter)) do return none
  return some ⟨← mkLambdaFVars parameters source, parameters⟩

private def rebase? (previous current : View) (term proof : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if previous.parameters.size != current.parameters.size then return none
  let checkpoint ← Meta.saveState
  unless ← isDefEq previous.key current.key do
    checkpoint.restore
    return none
  let term := term.replaceFVars previous.parameters current.parameters
  let proof := proof.replaceFVars previous.parameters current.parameters
  let context ← getLCtx
  for id in (Lean.collectFVars (Lean.collectFVars {} term) proof).fvarIds do
    unless context.contains id do
      checkpoint.restore
      return none
  return some (term, proof)

end Lynth.Finite.ExprFamilyMeta
