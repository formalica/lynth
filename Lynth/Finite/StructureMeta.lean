module

import Lean
public meta import Lean.Expr
import Mathlib.Logic.Equiv.Defs
import all Lean.Meta.Tactic.Grind.Main
meta import all Lean.Meta.Tactic.Grind.Main

meta section

namespace Lynth.Finite.StructureMeta

open Lean Meta

structure View where
  representation : Expr
  equivalence : Expr
  deriving Inhabited

private inductive Encoding where
  | mapped : Expr → Encoding
  | bounded : Nat → Encoding
  | alias : Expr → Encoding
  deriving Inhabited

private structure Field where
  source : Expr
  representation : Expr
  encoding : Encoding
  deriving Inhabited

private partial def withFacts (facts : List Expr) (action : MetaM Expr) : MetaM Expr := do
  match facts with
  | [] => action
  | fact :: rest =>
    withLetDecl `representation_fact (← inferType fact) fact fun localFact => do
      mkLetFVars #[localFact] (← withFacts rest action)

private def prove (target : Expr) (facts : Array Expr := #[]) : MetaM Expr := do
  for fact in facts do
    if ← isDefEq (← inferType fact) target then
      let proof ← mkExpectedTypeHint fact target
      checkWithKernel proof
      return proof
  if let some (_, _, rhs) := target.eq? then
    try
      let proof ← mkExpectedTypeHint (← mkEqRefl rhs) target
      checkWithKernel proof
      return proof
    catch _ => pure ()
  withFacts facts.toList do
    let hole ← mkFreshExprSyntheticOpaqueMVar target
    let parameters ← Lean.Meta.Grind.mkDefaultParams {}
    discard <| Lean.Meta.Grind.withProtectedMCtx {} hole.mvarId! fun goal =>
      Lean.Meta.Grind.main goal parameters
    unless ← hole.mvarId!.isAssigned do
      throwError "structure representation: proof field is not implied by its field representations"
    let proof ← instantiateMVars hole
    checkWithKernel proof
    return proof

private def withoutFields (fields : Array Expr) (action : MetaM α) : MetaM α := do
  let context := fields.foldl (fun context field => context.erase field.fvarId!) (← getLCtx)
  withLCtx' context action

private def productType (fields : Array Field) : Expr :=
  if fields.isEmpty then mkConst ``Unit else
    (fields.toList.dropLast).foldr
      (fun field rest => mkApp2 (mkConst ``Prod [0, 0]) field.representation rest)
      fields.back!.representation

private def components (fields : Array Field) (value : Expr) : MetaM (Array Expr) := do
  let mut result := #[]
  let mut current := value
  for i in [:fields.size] do
    if i + 1 == fields.size then result := result.push current
    else
      result := result.push (← mkAppM ``Prod.fst #[current])
      current ← mkAppM ``Prod.snd #[current]
  return result

private def productValue (values : Array Expr) : MetaM Expr := do
  if values.isEmpty then return mkConst ``Unit.unit
  let mut result := values.back!
  for i in (List.range (values.size - 1)).reverse do
    result ← mkAppM ``Prod.mk #[values[i]!, result]
  return result

private def aliasFor (field : Expr) (all : Array Expr) (position : Nat) : MetaM (Option Expr) := do
  for later in all do
    let type ← inferType later
    unless ← isProp type do continue
    let some (_, left, right) := (← whnf type).eq? | continue
    let replacement? := if left == field then some right else if right == field then some left else none
    let some replacement := replacement? | continue
    if (all.extract position all.size).any (replacement.containsFVar ·.fvarId!) then continue
    return some replacement
  return none

private def upperBound (field : Expr) (all : Array Expr) : MetaM (Option Nat) := do
  let mut result : Option Nat := none
  for later in all do
    let type ← inferType later
    unless ← isProp type do continue
    let some (left, right) := (← whnf type).app2? ``Nat.le | continue
    let some n ← getNatValue? (← whnf right) | continue
    let bound? ← if ← isDefEq left field then pure (some (n + 1))
      else if ← isDefEq left (mkApp (mkConst ``Nat.succ) field) then pure (some n)
      else pure none
    if let some bound := bound? then
      result := some (result.map (min bound) |>.getD bound)
  return result

partial def derive (type : Expr) : MetaM View := do
  let type ← whnf type
  let identity : MetaM View := do return ⟨type, ← mkAppM ``Equiv.refl #[type]⟩
  if type.isForall || type.isConstOf ``Nat || type.isConstOf ``Int ||
      type.isAppOf ``Fin || type.isAppOf ``BitVec then return ← identity
  let some name := type.getAppFn.constName? | return ← identity
  let some (.inductInfo info) := (← getEnv).find? name | return ← identity
  let some structureInfo := getStructureInfo? (← getEnv) name | return ← identity
  let projections := structureInfo.fieldNames.mapIdx fun i field =>
    (structureInfo.getProjFn? i).getD (name ++ field)
  if info.isRec || info.ctors.length != 1 || info.numIndices != 0 then return ← identity
  let constructorInfo ← getConstInfoCtor info.ctors.head!
  let constructor := mkAppN (mkConst constructorInfo.name type.getAppFn.constLevels!)
    (type.getAppArgs.extract 0 constructorInfo.numParams)
  forallTelescope (← inferType constructor) fun all _ => do
    unless all.size == structureInfo.fieldNames.size do throwError "structure representation: field metadata"
    let types ← all.mapM inferType
    let mut fields : Array Field := #[]
    for i in [:all.size] do
      let field := all[i]!
      let fieldType ← whnf (← inferType field)
      if ← isProp fieldType then continue
      let (representation, encoding) ← if let some replacement ← aliasFor field all i then
        pure (mkConst ``Unit, Encoding.alias replacement)
      else if fieldType.isConstOf ``Nat then
        if let some bound ← upperBound field all then
          pure (mkApp (mkConst ``Fin) (mkNatLit bound), Encoding.bounded bound)
        else pure (fieldType, Encoding.mapped (← mkAppM ``Equiv.refl #[fieldType]))
      else
        let view ← derive fieldType
        pure (view.representation, Encoding.mapped view.equivalence)
      if all.any (representation.containsFVar ·.fvarId!) then
        throwError "structure representation: dependent payload needs a bounded layout"
      fields := fields.push ⟨field, representation, encoding⟩
    let representation := productType fields
    let toFun ← withLocalDeclD `representation representation fun value => do
      let packed ← components fields value
      withoutFields all do
        let mut originals := #[]
        let mut converted := #[]
        let mut facts := #[]
        let mut dataPosition := 0
        for i in [:all.size] do
          let original := all[i]!
          let target := types[i]!.replaceFVars originals converted
          let result ← if ← isProp target then prove target facts else do
            let field := fields[dataPosition]!
            let item := packed[dataPosition]!
            dataPosition := dataPosition + 1
            match field.encoding with
            | .mapped equivalence =>
              mkAppM ``Equiv.toFun #[equivalence.replaceFVars originals converted, item]
            | .bounded _ =>
              facts := facts.push (← mkAppM ``Fin.isLt #[item])
              mkAppM ``Fin.val #[item]
            | .alias replacement => pure (replacement.replaceFVars originals converted)
          originals := originals.push original
          converted := converted.push result
        mkLambdaFVars #[value] (mkAppN constructor converted)
    let invFun ← withLocalDeclD `value type fun value => do
      let projected ← projections.mapM (fun field => mkAppM field #[value])
      let facts ← projected.filterM fun field => isProof field
      withoutFields all do
        let mut encoded := #[]
        for field in fields do
          let position := all.idxOf field.source
          let raw := projected[position]!
          let result ← match field.encoding with
            | .mapped equivalence => mkAppM ``Equiv.invFun #[equivalence.replaceFVars all projected, raw]
            | .bounded bound =>
              let target ← mkAppM ``LT.lt #[raw, mkNatLit bound]
              mkAppM ``Fin.mk #[raw, ← prove target facts]
            | .alias _ => pure (mkConst ``Unit.unit)
          encoded := encoded.push result
        mkLambdaFVars #[value] (← productValue encoded)
    let left ← withLocalDeclD `value representation fun value => withoutFields all do
      let packed ← components fields value
      let converted ← projections.mapM fun field => mkAppM field #[mkApp toFun value]
      let mut facts := #[]
      for i in [:fields.size] do
        if let .mapped equivalence := fields[i]!.encoding then
          facts := facts.push (← mkAppM ``Equiv.symm_apply_apply
            #[equivalence.replaceFVars all converted, packed[i]!])
      mkLambdaFVars #[value] (← prove (← mkEq (mkApp invFun (mkApp toFun value)) value) facts)
    let right ← withLocalDeclD `value type fun value => withoutFields all do
      let mut facts ← projections.filterMapM fun field => do
        let projected ← mkAppM field #[value]
        return if ← isProof projected then some projected else none
      let projected ← projections.mapM fun field => mkAppM field #[value]
      for field in fields do
        if let .mapped equivalence := field.encoding then
          facts := facts.push (← mkAppM ``Equiv.apply_symm_apply
            #[equivalence.replaceFVars all projected, projected[all.idxOf field.source]!])
      mkLambdaFVars #[value] (← prove (← mkEq (mkApp toFun (mkApp invFun value)) value) facts)
    let equivalence ← mkAppM ``Equiv.mk #[toFun, invFun, left, right]
    if all.any (equivalence.containsFVar ·.fvarId!) then
      throwError "structure representation: constructor-local variable escaped"
    checkWithKernel equivalence
    let name ← mkAuxDeclName `_lynth_structure
    let equivalence ← mkAuxDefinitionFor name equivalence (zetaDelta := true)
    return ⟨representation, equivalence⟩

end Lynth.Finite.StructureMeta
