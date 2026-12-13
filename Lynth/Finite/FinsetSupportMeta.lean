module

import Lean
import Lynth.Finite.FinsetSupport
import all Lynth.Finite.StructureMeta
meta import all Lynth.Finite.StructureMeta
import all Lynth.Finite.IndexMeta
meta import all Lynth.Finite.IndexMeta

/-! Follow finite set producers to obtain a list whose data is independent
of the SAT assignment. The resulting proof is used for quantifiers, scalar
observations, and deriving a bounded representation from a specification. -/

meta section

namespace Lynth.Finite.FinsetSupportMeta

open Lean Meta

private structure View where
  support : Expr
  bounded : Expr

private def primitive (e : Expr) : Bool :=
  [``FinsetSupport.select, ``List.toFinset, ``Finset.filter, ``Finset.image,
    ``Union.union, ``Inter.inter, ``SDiff.sdiff, ``Insert.insert, ``Finset.range,
    ``Singleton.singleton, ``EmptyCollection.emptyCollection, ``ite].any e.isAppOf

private partial def visit (values : Expr) (primary : FVarId) : MetaM View := do
  let exposed ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred values fun e => pure (!primitive e)
  let args := exposed.getAppArgs
  if exposed.isAppOfArity ``FinsetSupport.select 4 then
    let support := args[2]!
    unless support.containsFVar primary do
      let proof ← mkAppOptM ``FinsetSupport.bounded_select (args.map some)
      return ⟨support, proof⟩
  if exposed.isAppOfArity ``List.toFinset 3 then
    let support := args.back!
    unless support.containsFVar primary do
      return ⟨support, ← mkAppOptM ``FinsetSupport.bounded_list (args.map some)⟩
  if exposed.isAppOfArity ``Finset.range 1 then
    let size := args[0]!
    unless size.containsFVar primary do
      return ⟨← mkAppM ``List.range #[size], ← mkAppM ``FinsetSupport.bounded_range #[size]⟩
  if exposed.isAppOf ``Singleton.singleton then
    let element := args.back!
    unless element.containsFVar primary do
      return ⟨← mkListLit (← inferType element) [element],
        ← mkAppM ``FinsetSupport.bounded_singleton #[element]⟩
  let some type := (← whnf (← inferType values)).app1? ``Finset
    | throwError "finite set: expected a Finset producer"
  if exposed.isAppOf ``EmptyCollection.emptyCollection then
    return ⟨← mkListLit type [], ← mkAppOptM ``FinsetSupport.bounded_empty #[some type]⟩
  if exposed.isAppOfArity ``ite 5 then
    let a ← visit args[3]! primary
    let b ← visit args[4]! primary
    return ⟨← mkAppM ``List.append #[a.support, b.support],
      ← mkAppOptM ``FinsetSupport.bounded_conditional
        #[some type, some args[1]!, some args[2]!, some args[3]!, some args[4]!,
          some a.support, some b.support, some a.bounded, some b.bounded]⟩
  if exposed.isAppOfArity ``Finset.filter 4 then
    let inner ← visit args.back! primary
    let bounded ← mkAppOptM ``FinsetSupport.bounded_filter
      #[some args[0]!, some args.back!, some inner.support, some inner.bounded,
        some args[1]!, some args[2]!]
    return { inner with bounded }
  if exposed.isAppOfArity ``Finset.image 5 then
    let function := args[3]!
    unless function.containsFVar primary do
      let inner ← visit args.back! primary
      let support ← mkAppM ``List.map #[function, inner.support]
      let proof ← mkAppOptM ``FinsetSupport.bounded_image
        #[some args[0]!, some args[1]!, some args[2]!, some args.back!,
          some inner.support, some inner.bounded, some function]
      return ⟨support, proof⟩
  if exposed.isAppOf ``Union.union then
    let left := args[args.size - 2]!
    let right := args.back!
    let a ← visit left primary
    let b ← visit right primary
    return ⟨← mkAppM ``List.append #[a.support, b.support],
      ← mkAppM ``FinsetSupport.bounded_union
        #[left, right, a.support, b.support, a.bounded, b.bounded]⟩
  if exposed.isAppOf ``Inter.inter || exposed.isAppOf ``SDiff.sdiff then
    let left := args[args.size - 2]!
    let right := args.back!
    let inter := exposed.isAppOf ``Inter.inter
    let restrict (superset : Expr) (name : Name) : MetaM View := do
      let inner ← visit superset primary
      let subset ← mkAppM name #[left, right]
      let proof ← mkAppM ``FinsetSupport.bounded_subset
        #[exposed, superset, inner.support, subset, inner.bounded]
      return { inner with bounded := proof }
    let checkpoint ← Meta.saveState
    try return ← restrict left (if inter then ``FinsetSupport.bounded_inter_left
      else ``FinsetSupport.bounded_difference)
    catch ex =>
      checkpoint.restore
      if inter then return ← restrict right ``FinsetSupport.bounded_inter_right
      throw ex
  if exposed.isAppOf ``Insert.insert then
    let element := args[args.size - 2]!
    unless element.containsFVar primary do
      let inner ← visit args.back! primary
      let support ← mkAppM ``List.cons #[element, inner.support]
      let proof ← mkAppM ``FinsetSupport.bounded_insert
        #[element, args.back!, inner.support, inner.bounded]
      return ⟨support, proof⟩
  if !values.containsFVar primary then
    let checkpoint ← Meta.saveState
    try
      let bounded ← mkAppM ``FinsetSupport.bounded_sort #[values]
      let support := (← inferType bounded).getAppArgs[1]!
      let env ← getEnv
      unless (support.find? (fun e => e.constName?.any (Lean.isNoncomputable env))).isSome do
        return ⟨support, bounded⟩
      checkpoint.restore
    catch _ => checkpoint.restore
  let index ← IndexMeta.derive type
  let support ← mkAppM ``List.map
    #[← mkAppM ``Index.get #[index], ← mkAppM ``List.finRange #[← mkAppM ``Index.size #[index]]]
  return ⟨support, ← mkAppM ``FinsetSupport.bounded_index #[index, values]⟩

private def derive? (values : Expr) (primary : FVarId) : MetaM (Option View) := do
  let checkpoint ← Meta.saveState
  try
    let view ← visit values primary
    if view.support.containsFVar primary then throwError "finite set: support depends on SAT input"
    let expected ← mkAppM ``FinsetSupport.within #[view.support, values]
    let bounded ← mkExpectedTypeHint view.bounded expected
    checkWithKernel bounded
    return some { view with bounded }
  catch _ =>
    checkpoint.restore
    return none

private partial def supersets (value source : Expr) : MetaM (Array Expr) := do
  let source ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred source fun e => pure
      (!([``Subset, ``LE.le, ``And, ``Or, ``Eq, ``Exists].any e.isAppOf))
  if source.isAppOf ``Subset || source.isAppOf ``LE.le then
    let args := source.getAppArgs
    unless args.size ≥ 2 do return #[]
    if ← isDefEq args[args.size - 2]! value then
      return if args.back!.containsFVar value.fvarId! then #[] else #[args.back!]
  if let some (_, left, right) := source.eq? then
    for (left, right) in [(left, right), (right, left)] do
      if ← isDefEq left value then
        unless right.containsFVar value.fvarId! do return #[right]
  if source.isAppOf ``And || source.isAppOf ``Or then
    let args := source.getAppArgs
    return (← supersets value args[0]!) ++ (← supersets value args[1]!)
  if let some (type, pred) := source.app2? ``Exists then
    return ← withLocalDeclD `value type fun localValue => do
      return (← supersets value (mkApp pred localValue)).filter
        fun bound => !bound.containsFVar localValue.fvarId!
  return #[]

private def restriction? (type predicate : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← whnf type).isAppOfArity ``Finset 1 do return none
  withLocalDeclD `values type fun values => do
    let proposition := mkApp predicate values
    for superset in ← supersets values proposition do
      let checkpoint ← Meta.saveState
      try
        let some bound ← derive? superset values.fvarId! | continue
        let restrict ← mkAppM ``FinsetSupport.within #[bound.support, values]
        let implied ← withLocalDeclD `valid proposition fun valid => do
          let subsetType ← mkAppM ``LE.le #[values, superset]
          let fact ← mkExpectedTypeHint valid (← whnf proposition)
          let subset ← StructureMeta.prove subsetType #[fact]
          let proof ← mkAppM ``FinsetSupport.bounded_subset
            #[values, superset, bound.support, subset, bound.bounded]
          mkLambdaFVars #[values, valid] proof
        checkWithKernel implied
        return some (← mkLambdaFVars #[values] restrict, implied)
      catch _ => checkpoint.restore
    return none

end Lynth.Finite.FinsetSupportMeta
