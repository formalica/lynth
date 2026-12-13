module

import Lean
public meta import Lean.Expr
import Mathlib.Logic.Equiv.Defs
import all Lynth.Finite.StructureMeta
meta import all Lynth.Finite.StructureMeta

/-! Constructor decomposition into sums of products. Cases eliminates
impossible indexed constructors before a payload layout is selected. -/

meta section

namespace Lynth.Finite.DatatypeMeta

open Lean Meta

private structure Constructor where
  name : Name
  positions : Array Nat
  payload : Expr
  build : Expr
  deriving Inhabited

private def productType (types : Array Expr) : Expr :=
  if types.isEmpty then mkConst ``Unit else
    types.toList.dropLast.foldr (fun ty rest => mkApp2 (mkConst ``Prod [0, 0]) ty rest) types.back!

private def productValue (values : Array Expr) : MetaM Expr := do
  if values.isEmpty then return mkConst ``Unit.unit
  let mut result := values.back!
  for i in (List.range (values.size - 1)).reverse do
    result ← mkAppM ``Prod.mk #[values[i]!, result]
  return result

private def components (count : Nat) (value : Expr) : MetaM (Array Expr) := do
  let mut result := #[]
  let mut current := value
  for i in [:count] do
    if i + 1 == count then result := result.push current
    else
      result := result.push (← mkAppM ``Prod.fst #[current])
      current ← mkAppM ``Prod.snd #[current]
  return result

private def sumType (constructors : Array Constructor) : Expr :=
  if constructors.isEmpty then mkConst ``Empty else
    constructors.toList.dropLast.foldr
      (fun ctor rest => mkApp2 (mkConst ``Sum [0, 0]) ctor.payload rest) constructors.back!.payload

private partial def inject (constructors : Array Constructor) (tag : Nat) (value : Expr) : MetaM Expr := do
  if constructors.size == 1 then return value
  let remaining := constructors.extract 1 constructors.size
  if tag == 0 then
    mkAppOptM ``Sum.inl #[some constructors[0]!.payload, some (sumType remaining), some value]
  else
    mkAppOptM ``Sum.inr #[some constructors[0]!.payload, some (sumType remaining),
      some (← inject remaining (tag - 1) value)]

private partial def eliminate (constructors : Array Constructor) (target : Expr) : MetaM Expr := do
  if constructors.isEmpty then
    return ← withLocalDeclD `impossible (mkConst ``Empty) fun value => do
      mkLambdaFVars #[value] (← mkAppOptM ``Empty.elim #[some target, some value])
  if constructors.size == 1 then return constructors[0]!.build
  let remaining ← eliminate (constructors.extract 1 constructors.size) target
  return ← withLocalDeclD `value (sumType constructors) fun value => do
    mkLambdaFVars #[value] (← mkAppM ``Sum.elim #[constructors[0]!.build, remaining, value])

private partial def reflexiveCases (goal : MVarId) (value : Expr) : MetaM Unit := do
  try goal.refl; return catch _ => pure ()
  for branch in (← goal.cases value.fvarId!) do
    branch.mvarId.withContext do
      try branch.mvarId.refl; return catch _ => pure ()
      let some next ← branch.fields.findM? fun field => do
        if !field.isFVar then return false
        return (← whnf (← inferType field)).isAppOf ``Sum
        | throwError "constructor representation: inverse did not reduce"
      reflexiveCases branch.mvarId next

def derive (type : Expr) : MetaM Lynth.Finite.StructureMeta.View := do
  let type ← whnf type
  let some name := type.getAppFn.constName? | throwError "constructor representation: inductive type expected"
  let info ← getConstInfoInduct name
  if info.isUnsafe then throwError "constructor representation: unsafe datatype"
  let constructors ← withLocalDeclD `value type fun value => do
    let hole ← mkFreshExprMVar (mkConst ``Unit)
    let mut result := #[]
    for branch in (← hole.mvarId!.cases value.fvarId!) do
      let ctor ← branch.mvarId.withContext do
        let some ctorName := branch.ctorName | throwError "constructor representation: missing constructor"
        let mut positions := #[]
        let mut fields := #[]
        let mut types := #[]
        for i in [:branch.fields.size] do
          let field ← instantiateMVars branch.fields[i]!
          if !field.isFVar then continue
          let ty ← instantiateMVars (← inferType field)
          if ← isProp ty then throwError "constructor representation: constrained payload requires a proof codec"
          if branch.fields.any (fun previous => previous.isFVar && ty.containsFVar previous.fvarId!) then
            throwError "constructor representation: dependent payload requires a dependent layout"
          positions := positions.push i
          fields := fields.push field
          types := types.push ty
        let payload := productType types
        let build ← withLocalDeclD `payload payload fun packed => do
          let decoded ← components fields.size packed
          let arguments := branch.fields.map (fun field => field.replaceFVars fields decoded)
          let constant := mkConst ctorName type.getAppFn.constLevels!
          let parameters := type.getAppArgs.extract 0 info.numParams
          mkLambdaFVars #[packed] (mkAppN constant (parameters ++ arguments))
        checkWithKernel build
        return Constructor.mk ctorName positions payload build
      result := result.push ctor
    return result
  let representation := sumType constructors
  let toFun ← eliminate constructors type
  let invFun ← withLocalDeclD `value type fun value => do
    let hole ← mkFreshExprMVar representation
    for branch in (← hole.mvarId!.cases value.fvarId!) do
      branch.mvarId.withContext do
        let some name := branch.ctorName | throwError "constructor representation: missing constructor"
        let some tag := constructors.findIdx? (·.name == name)
          | throwError "constructor representation: inconsistent constructor cases"
        let fields ← constructors[tag]!.positions.mapM fun i => instantiateMVars branch.fields[i]!
        branch.mvarId.assign (← inject constructors tag (← productValue fields))
    mkLambdaFVars #[value] (← instantiateMVars hole)
  let inverse (domain function inverse : Expr) : MetaM Expr :=
    withLocalDeclD `value domain fun value => do
      let goal ← mkFreshExprMVar (← mkEq (mkApp inverse (mkApp function value)) value)
      reflexiveCases goal.mvarId! value
      mkLambdaFVars #[value] (← instantiateMVars goal)
  let equivalence ← mkAppM ``Equiv.mk
    #[toFun, invFun, ← inverse representation toFun invFun, ← inverse type invFun toFun]
  checkWithKernel equivalence
  let name ← mkAuxDeclName `_lynth_constructors
  let equivalence ← mkAuxDefinitionFor name equivalence (zetaDelta := true)
  return ⟨representation, equivalence⟩

end Lynth.Finite.DatatypeMeta
