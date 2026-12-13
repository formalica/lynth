module

import Lean
public meta import Lean.Expr
import all Lynth.Finite.GuardedRefine
import all Lynth.Finite.StructureMeta
meta import all Lynth.Finite.StructureMeta

/-! A structure with independent data fields is equivalent to its data product
refined by the constructor's proof fields. Proof fields become logical guards,
including dependencies on earlier proofs, rather than independent SAT inputs. -/

meta section

namespace Lynth.Finite.ConstraintMeta

open Lean Meta

private structure View where
  representation : Expr
  equivalence : Expr

private def productType (types : Array Expr) : Expr :=
  if types.isEmpty then mkConst ``Unit else
    types.toList.dropLast.foldr (fun type rest => mkApp2 (mkConst ``Prod [0, 0]) type rest)
      types.back!

private def productValue (values : Array Expr) : MetaM Expr := do
  if values.isEmpty then return mkConst ``Unit.unit
  let mut result := values.back!
  for i in (List.range (values.size - 1)).reverse do
    result ← mkAppM ``Prod.mk #[values[i]!, result]
  return result

private def components (size : Nat) (value : Expr) : MetaM (Array Expr) := do
  let mut values := #[]
  let mut current := value
  for i in [:size] do
    if i + 1 == size then values := values.push current
    else
      values := values.push (← mkAppM ``Prod.fst #[current])
      current ← mkAppM ``Prod.snd #[current]
  return values

private def withoutFields (fields : Array Expr) (action : MetaM α) : MetaM α := do
  let context := fields.foldl (fun context field => context.erase field.fvarId!) (← getLCtx)
  withLCtx' context action

private partial def constraint (fields types : Array Expr) (data : Array Expr)
    (position dataPosition : Nat) (converted : Array Expr) : MetaM Expr := do
  if position == fields.size then return mkConst ``True
  let target := types[position]!.replaceFVars (fields.extract 0 position) converted
  if ← isProp target then
    withLocalDeclD `proof target fun proof => do
      let rest ← constraint fields types data (position + 1) dataPosition (converted.push proof)
      mkAppM ``Exists #[← mkLambdaFVars #[proof] rest]
  else
    constraint fields types data (position + 1) (dataPosition + 1)
      (converted.push data[dataPosition]!)

private partial def constraintProof (target : Expr) (proofs : Array Expr)
    (position : Nat := 0) : MetaM Expr := do
  if position == proofs.size then
    return ← mkExpectedTypeHint (mkConst ``True.intro) target
  let some (proposition, predicate) := (← whnf target).app2? ``Exists
    | throwError "structure constraint: expected proof quantifier"
  let proof := proofs[position]!
  let rest ← constraintProof (mkApp predicate proof) proofs (position + 1)
  mkAppOptM ``Exists.intro #[some proposition, some predicate, some proof, some rest]

private def derive (type : Expr) : MetaM View := do
  let type ← whnf type
  let some name := type.getAppFn.constName?
    | throwError "structure constraint: expected structure"
  let some (.inductInfo info) := (← getEnv).find? name
    | throwError "structure constraint: expected inductive metadata"
  let some structureInfo := getStructureInfo? (← getEnv) name
    | throwError "structure constraint: expected structure metadata"
  if info.isRec || info.ctors.length != 1 || info.numIndices != 0 then
    throwError "structure constraint: recursive or indexed structure"
  let constructorInfo ← getConstInfoCtor info.ctors.head!
  let constructor := mkAppN (mkConst constructorInfo.name type.getAppFn.constLevels!)
    (type.getAppArgs.extract 0 constructorInfo.numParams)
  let projections := structureInfo.fieldNames.mapIdx fun i field =>
    (structureInfo.getProjFn? i).getD (name ++ field)
  forallTelescope (← inferType constructor) fun fields _ => do
    unless fields.size == projections.size do
      throwError "structure constraint: field metadata mismatch"
    let types ← fields.mapM fun field => do
      return (← inferType field).consumeTypeAnnotations
    let mut dataPositions := #[]
    let mut dataTypes := #[]
    for i in [:fields.size] do
      if ← isProp types[i]! then continue
      let fieldType ← whnf types[i]!
      if fields.any (fieldType.containsFVar ·.fvarId!) then
        throwError "structure constraint: dependent data field needs a typed layout"
      dataPositions := dataPositions.push i
      dataTypes := dataTypes.push fieldType
    let dataType := productType dataTypes
    let predicate ← withLocalDeclD `data dataType fun data => do
      let values ← components dataTypes.size data
      withoutFields fields do
        mkLambdaFVars #[data] (← constraint fields types values 0 0 #[])
    let representation ← mkAppM ``Subtype #[predicate]
    let toFun ← withLocalDeclD `value representation fun value => withoutFields fields do
      let data ← mkAppM ``Subtype.val #[value]
      let values ← components dataTypes.size data
      let mut valid ← mkAppM ``Subtype.property #[value]
      let mut converted := #[]
      let mut dataPosition := 0
      for i in [:fields.size] do
        let target := types[i]!.replaceFVars (fields.extract 0 i) converted
        let result ← if ← isProp target then do
          let proof ← mkAppM ``Guarded.proofWitness #[valid]
          valid ← mkAppM ``Guarded.proofRest #[valid]
          pure proof
        else do
          let result := values[dataPosition]!
          dataPosition := dataPosition + 1
          pure result
        converted := converted.push result
      mkLambdaFVars #[value] (mkAppN constructor converted)
    let invFun ← withLocalDeclD `value type fun value => withoutFields fields do
      let projected ← projections.mapM (fun projection => mkAppM projection #[value])
      let data ← productValue (dataPositions.map (projected[·]!))
      let proofs ← projected.filterM isProof
      let valid ← constraintProof (mkApp predicate data) proofs
      mkLambdaFVars #[value] (← mkAppOptM ``Subtype.mk
        #[some dataType, some predicate, some data, some valid])
    let left ← withLocalDeclD `value representation fun value => withoutFields fields do
      let proof ← Lynth.Finite.StructureMeta.prove
        (← mkEq (mkApp invFun (mkApp toFun value)) value)
      mkLambdaFVars #[value] proof
    let right ← withLocalDeclD `value type fun value => withoutFields fields do
      let proof ← Lynth.Finite.StructureMeta.prove
        (← mkEq (mkApp toFun (mkApp invFun value)) value)
      mkLambdaFVars #[value] proof
    let equivalence ← mkAppM ``Equiv.mk #[toFun, invFun, left, right]
    if fields.any (equivalence.containsFVar ·.fvarId!) then
      throwError "structure constraint: constructor-local variable escaped"
    checkWithKernel equivalence
    let name ← mkAuxDeclName `_lynth_constraint
    let equivalence ← mkAuxDefinitionFor name equivalence (zetaDelta := true)
    return ⟨representation, equivalence⟩

end Lynth.Finite.ConstraintMeta
