module

import Lean
public meta import Lean.Expr
import all Lynth.Finite.GuardedNormalize

/-! Cancel redundant encoding of a valid decoded value using the presentation's
proved inverse. This operates on encoder primitives, independently of the
source predicate and the operations used to implement a presentation. -/

meta section
namespace Lynth.Finite.GuardedNormalizeMeta
open Lean Meta

private def primitive (value : Expr) : Bool :=
  [``Guarded.total, ``Guarded.empty, ``Guarded.fin, ``Guarded.boundedSubtype,
    ``Guarded.prod, ``Guarded.sum,
    ``Guarded.function, ``Guarded.equiv, ``Guarded.subtype, ``Guarded.fixedList,
    ``Guarded.boundedNatList].any value.isAppOf

private partial def derive (guarded : Expr) : MetaM Expr := do
  let guarded ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred guarded fun value => pure (!primitive value)
  let args := guarded.getAppArgs
  if guarded.isAppOf ``Guarded.total then
    return ← mkAppM ``Guarded.normalizes_total #[args.back!]
  if guarded.isAppOf ``Guarded.empty then
    return ← mkAppOptM ``Guarded.normalizes_empty #[some args[0]!, some args[1]!]
  if guarded.isAppOf ``Guarded.fin then
    return ← mkAppM ``Guarded.normalizes_fin #[args.back!]
  if guarded.isAppOf ``Guarded.boundedSubtype then
    return ← mkAppM ``Guarded.normalizes_boundedSubtype #[args[0]!, args[1]!, args[2]!]
  if guarded.isAppOf ``Guarded.prod then
    let left := args[args.size - 2]!
    let right := args.back!
    return ← mkAppM ``Guarded.normalizes_prod #[left, right, ← derive left, ← derive right]
  if guarded.isAppOf ``Guarded.sum then
    let left := args[args.size - 2]!
    let right := args.back!
    return ← mkAppM ``Guarded.normalizes_sum #[left, right, ← derive left, ← derive right]
  if guarded.isAppOf ``Guarded.function then
    let index := args[args.size - 2]!
    let field := args.back!
    return ← mkAppM ``Guarded.normalizes_function #[index, field, ← derive field]
  if guarded.isAppOf ``Guarded.equiv then
    let field := args[args.size - 2]!
    return ← mkAppM ``Guarded.normalizes_equiv #[field, args.back!, ← derive field]
  if guarded.isAppOf ``Guarded.subtype then
    let field := args[args.size - 2]!
    return ← mkAppM ``Guarded.normalizes_subtype #[field, args.back!, ← derive field]
  if guarded.isAppOf ``Guarded.fixedList then
    let field := args[args.size - 3]!
    return ← mkAppM ``Guarded.normalizes_fixedList
      #[args[args.size - 4]!, field, args[args.size - 2]!, args.back!, ← derive field]
  if guarded.isAppOf ``Guarded.boundedNatList then
    return ← mkAppM ``Guarded.normalizes_boundedNatList args
  throwError "guarded normalization: presentation has no proved inverse"

private def cancel (primary? : Option FVarId) : Simp.Simproc := fun source => withTransparency .default do
  if primary?.any fun primary => !source.containsFVar primary then
    return .done { expr := source }
  if !source.hasLooseBVars then
    if ← isProof source then return .done { expr := source }
    if ← isType source then return .done { expr := source }
  unless source.isAppOfArity ``Guarded.encode 3 do return .continue none
  let checkpoint ← Meta.saveState
  try
    let args := source.getAppArgs
    let guarded := args[1]!
    let value := args[2]!
    let normalized ← derive guarded
    let raw ← mkFreshExprMVar (← whnf (← mkAppM ``Guarded.Raw #[guarded]))
    let valid ← mkFreshExprMVar (← mkAppM ``Guarded.valid #[guarded, raw])
    let exposed ← withOptions (fun options => smartUnfolding.set options false) do
      whnfHeadPred value fun current => pure (!current.isAppOfArity ``Guarded.value 4)
    if let some (_, presentation, original, proof) := exposed.app4? ``Guarded.value then
      if ← isDefEq presentation guarded then
        if ← isDefEq raw original then
          if ← isDefEq (← inferType proof) (← inferType valid) then
            valid.mvarId!.assign proof
    let decoded ← mkAppM ``Guarded.value #[guarded, raw, valid]
    unless ← isDefEq decoded value do
      checkpoint.restore
      return .continue none
    let raw ← instantiateMVars raw
    if raw.hasExprMVar then
      checkpoint.restore
      return .continue none
    if !(← instantiateMVars valid).hasExprMVar then pure () else
      for declaration in ← getLCtx do
        if ← isDefEq declaration.type (← inferType valid) then
          valid.mvarId!.assign (mkFVar declaration.fvarId)
          break
    let valid ← instantiateMVars valid
    if valid.hasExprMVar then
      checkpoint.restore
      return .continue none
    let proof ← mkExpectedTypeHint (mkApp2 normalized raw valid) (← mkEq source raw)
    checkWithKernel proof
    return .visit { expr := raw, proof? := some proof }
  catch _ =>
    checkpoint.restore
    return .continue none

private def normalize? (source : Expr) (primary? : Option FVarId := none) :
    MetaM (Option (Expr × Expr)) := do
  unless (source.find? (·.isAppOfArity ``Guarded.encode 3)).isSome do return none
  let context ← Simp.mkContext { beta := false, iota := false, proj := false, zeta := false }
    #[] (← getSimpCongrTheorems)
  let (result, _) ← Simp.mainCore source context {} (methods := { pre := cancel primary? })
  let some proof := result.proof? | return none
  if result.expr == source then return none
  checkWithKernel proof
  return some (result.expr, proof)

end Lynth.Finite.GuardedNormalizeMeta
