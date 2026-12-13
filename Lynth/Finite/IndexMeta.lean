module

import Lean
public meta import Lean.Expr
import all Lynth.Finite.Index
import all Lynth.Finite.FunctionIndex
import all Lynth.Finite.StructureMeta
meta import all Lynth.Finite.StructureMeta
import all Lynth.Finite.DatatypeMeta
meta import all Lynth.Finite.DatatypeMeta

meta section

namespace Lynth.Finite.IndexMeta

open Lean Meta

initialize cache : EnvExtension (Std.HashMap Expr Expr) ← registerEnvExtension (pure {})

private def finLit (n i : Nat) : MetaM Expr := do
  let h ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit n])
  mkAppM ``Fin.mk #[mkNatLit i, h]

/-- The same recursor application used by Std's enum normalization, without
installing its unrelated normalization passes or reserved-name handlers. -/
private def enumCases (name : Name) (motive value : Expr) (branches : Array Expr) : MetaM Expr :=
  mkAppOptM (mkCasesOnName name) (#[some motive, some value] ++ branches.map some)

private def enumIndex (ty : Expr) (name : Name) : MetaM Expr := do
  let info ← getConstInfoInduct name
  unless info.numParams == 0 && info.numIndices == 0 do
    throwError "finite index: unsupported constructor parameters"
  unless info.ctors.isEmpty || (← isEnumType name) do
    throwError "finite index: constructors have data fields in {ty}"
  let n := info.ctors.length
  let ctors := info.ctors.toArray.map fun ctor => mkConst ctor ty.constLevels!
  let fin := mkApp (mkConst ``Fin) (mkNatLit n)
  let get ← withLocalDeclD `i fin fun i => do
    if n == 0 then
      return ← mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some ty, some i])
    let value ← mkAppM ``Fin.val #[i]
    let mut result := ctors.back!
    for j in (List.range (n - 1)).reverse do
      result ← mkAppM ``ite #[← mkEq value (mkNatLit j), ctors[j]!, result]
    mkLambdaFVars #[i] result
  let find ← withLocalDeclD `value ty fun value => do
    let motive ← mkLambdaFVars #[value] fin
    let branches ← (List.range n).toArray.mapM (fun i => finLit n i)
    let body ← enumCases name motive value branches
    mkLambdaFVars #[value] body
  let inverse ← withLocalDeclD `value ty fun value => do
    let motive ← withLocalDeclD `x ty fun x => do
      mkLambdaFVars #[x] (← mkEq (mkApp get (mkApp find x)) x)
    let branches ← ctors.mapM fun ctor => do
        let expected ← mkEq (mkApp get (mkApp find ctor)) ctor
        mkExpectedTypeHint (← mkEqRefl ctor) expected
    let body ← enumCases name motive value branches
    mkLambdaFVars #[value] body
  let result ← mkAppM ``Index.mk #[mkNatLit n, get, find, inverse]
  let auxiliary ← mkAuxDeclName `_lynth_index
  mkAuxDefinitionFor auxiliary result (zetaDelta := true)

partial def derive (ty : Expr) (ancestors : List Expr := []) : MetaM Expr := do
  let ty ← instantiateMVars (← whnf ty)
  if ty.isConstOf ``Nat || ty.isConstOf ``Int then
    throwError "finite index: numeric scalar has no finite support"
  if let some found := cache.getState (← getEnv) |>.get? ty then
    let context ← getLCtx
    if (found.find? fun e => e.isFVar && !(context.contains e.fvarId!)).isNone then
      return found
  if ancestors.contains ty then throwError "finite index: recursive domain has no finite bound"
  let ancestors := ty :: ancestors
  let result ← if let some n := ty.app1? ``Fin then
    mkAppM ``Index.fin #[n]
  else if let .forallE _ argument result _ := ty then
    if result.hasLooseBVars then throwError "finite index: dependent function support needs a layout"
    mkAppM ``Index.function #[← derive argument ancestors, ← derive result ancestors]
  else if let some (a, b) := ty.app2? ``Prod then
    mkAppM ``Index.prod #[← derive a ancestors, ← derive b ancestors]
  else if let some (a, b) := ty.app2? ``Sum then
    mkAppM ``Index.sum #[← derive a ancestors, ← derive b ancestors]
  else if let some (base, predicate) := ty.app2? ``Subtype then
    let direct? ← withLocalDeclD `value base fun value => do
      let p ← whnf (mkApp predicate value)
      if (← whnf base).isConstOf ``Nat then
        if let some (left, right) := p.app2? ``Nat.le then
          unless right.containsFVar value.fvarId! do
            if ← isDefEq left value then return some (← mkAppM ``Index.boundedNatLE #[right])
            if ← isDefEq left (mkApp (mkConst ``Nat.succ) value) then
              return some (← mkAppM ``Index.boundedNatLT #[right])
      let some (_, item, values) := p.app3? ``List.Mem | return none
      unless item == value do return none
      return some (← mkAppM ``Index.ofList #[values])
    if let some direct := direct? then pure direct
    else
      let view ← Lynth.Finite.StructureMeta.derive ty
      if ← isDefEq view.representation ty then throwError "finite index: unbounded refinement"
      mkAppM ``Index.transport #[← derive view.representation ancestors, view.equivalence]
  else if let some name := ty.getAppFn.constName? then
    if (getStructureInfo? (← getEnv) name).isSome then
      let view ← Lynth.Finite.StructureMeta.derive ty
      if ← isDefEq view.representation ty then enumIndex ty name
      else mkAppM ``Index.transport #[← derive view.representation ancestors, view.equivalence]
    else if ← isEnumType name then enumIndex ty name
    else
      let view ← Lynth.Finite.DatatypeMeta.derive ty
      mkAppM ``Index.transport #[← derive view.representation ancestors, view.equivalence]
  else
    throwError "finite index: no constructor representation for {ty}"
  modifyEnv fun env => cache.modifyState env (·.insert ty result)
  return result

def size (index : Expr) : MetaM Nat := do
  let value ← mkAppM ``Index.size #[index]
  let some n ← getNatValue? (← whnf value) | throwError "finite index: runtime size needs a loop encoder"
  return n

end Lynth.Finite.IndexMeta
