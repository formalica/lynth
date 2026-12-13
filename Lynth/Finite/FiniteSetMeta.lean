module

import Lean
import all Lynth.Finite.FiniteSet
import Lynth.Finite.FinsetSupport
public meta import Lean.Expr

/-! Finite-set primitives lower through their membership theorems. The
resulting logical expressions reuse ordinary compositional reflection. -/

meta section

namespace Lynth.Finite.FiniteSetMeta

open Lean Meta

def membership? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  unless source.isAppOf ``Membership.mem do return none
  let arguments := source.getAppArgs
  if arguments.size < 2 then return none
  let values := arguments[arguments.size - 2]!
  unless (← whnf (← inferType values)).isAppOfArity ``Finset 1 do return none
  return some (values, arguments.back!)

private def primitive (source : Expr) : Bool :=
  [``Index.selectFinset, ``Finset.filter, ``Finset.image, ``ite,
    ``FinsetSupport.select, ``List.toFinset, ``Finset.range, ``Finset.map,
    `Union.union, `Inter.inter, `SDiff.sdiff, `Singleton.singleton,
    `Insert.insert, `EmptyCollection.emptyCollection].any source.isAppOf

private def membershipRules (values : Expr) : List Name :=
  if values.isAppOf ``Index.selectFinset then [``Index.mem_selectFinset]
  else if values.isAppOf ``FinsetSupport.select then [``FinsetSupport.mem_select]
  else if values.isAppOf ``List.toFinset then [``List.mem_toFinset]
  else if values.isAppOf ``Finset.range then [``Finset.mem_range]
  else if values.isAppOf ``Finset.map then [``Finset.mem_map]
  else if values.isAppOf `Union.union then [``Finset.mem_union]
  else if values.isAppOf `Inter.inter then [``Finset.mem_inter]
  else if values.isAppOf `SDiff.sdiff then [``Finset.mem_sdiff]
  else if values.isAppOf `Insert.insert then [``Finset.mem_insert]
  else if values.isAppOf `Singleton.singleton then
    [``Finset.mem_singleton]
  else if values.isAppOf `EmptyCollection.emptyCollection then [``Finset.notMem_empty]
  else if values.isAppOf ``Finset.filter then [``Finset.mem_filter]
  else if values.isAppOf ``Finset.image then [``Finset.mem_image]
  else if values.isAppOf ``ite then [``Reflection.membershipConditional]
  else []

/-- Order relations on sets are extensional. Preserve this boundary before
the generic lattice definitions introduce quantifiers over collections. -/
def relationRules? (source : Expr) : MetaM (Option (List Name)) := do
  let collectionType (type : Expr) := whnfHeadPred type fun value =>
    pure (!(value.isAppOfArity ``Set 1 || value.isAppOfArity ``Finset 1))
  if source.isAppOf ``Disjoint then
    let arguments := source.getAppArgs
    if arguments.size < 2 then return none
    let type ← collectionType (← inferType arguments.back!)
    if type.isAppOfArity ``Set 1 then return some [``Set.disjoint_left]
    if type.isAppOfArity ``Finset 1 then return some [``Finset.disjoint_left]
  if source.isAppOfArity ``Subset 4 || source.isAppOfArity ``LE.le 4 then
    if (← collectionType source.getAppArgs[0]!).isAppOfArity ``Finset 1 then
      return some [``Finset.subset_iff]
  if let some (type, _, _) := source.eq? then
    let type ← collectionType type
    if type.isAppOfArity ``Set 1 then return some [``Set.ext_iff]
    if type.isAppOfArity ``Finset 1 then return some [``Finset.ext_iff]
  return none

private def rewriteWith? (name : Name) (source : Expr) : MetaM (Option (Expr × Expr)) := do
  let checkpoint ← Meta.saveState
  try
    let constant ← mkConstWithFreshMVarLevels name
    let (arguments, _, type) ← forallMetaTelescope (← inferType constant)
    let some (left, right) := type.app2? ``Iff | return none
    unless ← withOptions (fun options => smartUnfolding.set options false)
        (isDefEq left source) do
      checkpoint.restore
      return none
    let normalized ← instantiateMVars right
    let theoremProof ← instantiateMVars (mkAppN constant arguments)
    if normalized.hasExprMVar || theoremProof.hasExprMVar then
      checkpoint.restore
      return none
    let proof ← mkAppM ``propext #[theoremProof]
    checkWithKernel proof
    return some (normalized, proof)
  catch _ =>
    checkpoint.restore
    return none

def normalize? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  let (candidate, rules) ← if let some (values, _) ← membership? source then do
      let normalized ← withOptions (fun options => smartUnfolding.set options false) do
        whnfHeadPred values fun value => pure (!primitive value)
      let rules := membershipRules normalized
      if rules.isEmpty then return none
      let arguments := source.getAppArgs
      pure (mkAppN source.getAppFn (arguments.set! (arguments.size - 2) normalized), rules)
    else if let some rules ← relationRules? source then
      pure (source, rules)
    else return none
  for name in rules do
    if let some (normalized, proof) ← rewriteWith? name candidate then
      let proof ← mkExpectedTypeHint proof (← mkEq source normalized)
      checkWithKernel proof
      return some (normalized, proof)
  let mut theorems : SimpTheorems := {}
  for name in rules do
    theorems ← theorems.addConst name
  let context ← Simp.mkContext {} #[theorems] (← getSimpCongrTheorems)
  let (result, _) ← Meta.simp candidate context
  if result.expr == source then return none
  let proof ← match result.proof? with
    | some proof => pure proof
    | none => mkEqRefl result.expr
  let proof ← mkExpectedTypeHint proof (← mkEq source result.expr)
  checkWithKernel proof
  return some (result.expr, proof)

end Lynth.Finite.FiniteSetMeta
