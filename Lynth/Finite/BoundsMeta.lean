module

import Lean
public meta import Lean.Expr
import all Lynth.Finite.StructureMeta
import all Lynth.Finite.BoundCandidates
meta import all Lynth.Finite.StructureMeta
meta import all Lynth.Finite.BoundCandidates
import Lynth.Finite.BoundedList
import Lynth.Finite.ProductRefine
import all Lynth.Finite.FinsetSupportMeta
meta import all Lynth.Finite.FinsetSupportMeta

/-! Bounds are candidate expressions extracted from primitive relations.
Every accepted bound carries a kernel-checked implication from the entire
source predicate, including its Boolean and arithmetic compositions. -/

meta section

namespace Lynth.Finite.BoundsMeta

open Lean Meta

private structure View where
  predicate : Expr
  implied : Expr

private def candidates (operand source : Expr) : MetaM (Array Expr) :=
  Lynth.Finite.BoundCandidates.collect #[operand.fvarId!] source

private def members (predicate : Expr) : MetaM (Option (Expr × Expr)) := do
  withLocalDeclD `values (mkApp (mkConst ``List [0]) (mkConst ``Nat)) fun values => do
    let source := mkApp predicate values
    for bound in ← candidates values source do
      let checkpoint ← Meta.saveState
      try
        let proof ← withLocalDeclD `valid source fun valid => do
          withLocalDeclD `value (mkConst ``Nat) fun value => do
            let membership ← mkAppM ``Membership.mem #[values, value]
            withLocalDeclD `member membership fun member => do
              let fact ← mkExpectedTypeHint valid (← whnf source)
              let proof ← Lynth.Finite.StructureMeta.prove
                (← mkAppM ``Nat.le #[value, bound]) #[fact, member]
              mkLambdaFVars #[values, valid, value, member] proof
        checkWithKernel proof
        return some (bound, proof)
      catch _ => checkpoint.restore
    return none

private def derive (type predicate : Expr) : MetaM (Option View) := do
  let type ← whnf type
  let natural ← isDefEq type (mkConst ``Nat)
  unless natural || type.isAppOf ``List do return none
  withLocalDeclD `value type fun value => do
    let source := mkApp predicate value
    for bound in ← candidates value source do
      let checkpoint ← Meta.saveState
      try
        let relation ← if natural then mkAppM ``Nat.le #[value, bound]
          else mkEq (← mkAppM ``List.length #[value]) bound
        let implied ← withLocalDeclD `valid source fun valid => do
          let proof ← Lynth.Finite.StructureMeta.prove relation #[← mkExpectedTypeHint valid (← whnf source)]
          mkLambdaFVars #[value, valid] proof
        checkWithKernel implied
        return some { predicate := ← mkLambdaFVars #[value] relation, implied }
      catch _ => checkpoint.restore
    return none

private def listUpper (type predicate : Expr) (resolve : Expr → MetaM Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some element := (← whnf type).app1? ``List | return none
  withLocalDeclD `values type fun values => do
    let source := mkApp predicate values
    for bound in ← candidates values source do
      let checkpoint ← Meta.saveState
      try
        let relation ← mkAppM ``Nat.le #[← mkAppM ``List.length #[values], bound]
        let implied ← withLocalDeclD `valid source fun valid => do
          let proof ← Lynth.Finite.StructureMeta.prove relation
            #[← mkExpectedTypeHint valid (← whnf source)]
          mkLambdaFVars #[values, valid] proof
        checkWithKernel implied
        return some (bound, implied)
      catch _ => checkpoint.restore
    let checkpoint ← Meta.saveState
    try
      let index ← resolve element
      let implied ← withLocalDeclD `valid source fun valid => do
        let nodup ← Lynth.Finite.StructureMeta.prove (← mkAppM ``List.Nodup #[values])
          #[← mkExpectedTypeHint valid (← whnf source)]
        let proof ← mkAppM ``Index.nodup_list_length #[index, values, nodup]
        mkLambdaFVars #[values, valid] proof
      checkWithKernel implied
      return some (← mkAppM ``Index.size #[index], implied)
    catch _ =>
      checkpoint.restore
      return none

private partial def deriveAdditional (type predicate : Expr) (resolve : Expr → MetaM Expr) :
    MetaM (Option View) := do
  let type ← whnf type
  if type.isAppOfArity ``Finset 1 then
    let some (restriction, implied) ← FinsetSupportMeta.restriction? type predicate | return none
    return some ⟨restriction, implied⟩
  if let some (leftType, rightType) := type.app2? ``Prod then
    let fieldSource (fieldType otherType : Expr) (reverse : Bool) : MetaM Expr := do
      withLocalDeclD `field fieldType fun field => do
        withLocalDeclD `other otherType fun other => do
          let pair ← if reverse then mkAppM ``Prod.mk #[other, field]
            else mkAppM ``Prod.mk #[field, other]
          let source ← whnf (mkApp predicate pair)
          mkLambdaFVars #[field] (← mkAppM ``Exists
            #[← mkLambdaFVars #[other] source])
    let leftSource ← fieldSource leftType rightType false
    let rightSource ← fieldSource rightType leftType true
    let deriveField (fieldType source : Expr) : MetaM (Option View) := do
      if let some result ← derive fieldType source then return some result
      deriveAdditional fieldType source resolve
    let left? ← deriveField leftType leftSource
    let right? ← deriveField rightType rightSource
    if left?.isNone && right?.isNone then return none
    let unrestricted (fieldType source : Expr) : MetaM View := do
      withLocalDeclD `field fieldType fun field => do
        let restriction ← mkLambdaFVars #[field] (mkConst ``True)
        let implied ← withLocalDeclD `valid (mkApp source field) fun valid =>
          mkLambdaFVars #[field, valid] (mkConst ``True.intro)
        return ⟨restriction, implied⟩
    let left ← match left? with
      | some result => pure result
      | none => unrestricted leftType leftSource
    let right ← match right? with
      | some result => pure result
      | none => unrestricted rightType rightSource
    return ← withLocalDeclD `pair type fun pair => do
      let first ← mkAppM ``Prod.fst #[pair]
      let second ← mkAppM ``Prod.snd #[pair]
      let restriction ← mkLambdaFVars #[pair]
        (← mkAppM ``And #[mkApp left.predicate first, mkApp right.predicate second])
      let implied ← withLocalDeclD `valid (mkApp predicate pair) fun valid => do
        let witness (source field other otherType : Expr) : MetaM Expr := do
          let some (_, family) := (← whnf (mkApp source field)).app2? ``Exists
            | throwError "bounds: projected relation is not existential"
          mkAppOptM ``Exists.intro #[some otherType, some family, some other, some valid]
        let hl ← mkAppM ``And.intro
          #[mkApp2 left.implied first (← witness leftSource first second rightType),
            mkApp2 right.implied second (← witness rightSource second first leftType)]
        mkLambdaFVars #[pair, valid] hl
      checkWithKernel implied
      return some ⟨restriction, implied⟩
  if type.isAppOf ``List then
    let some (bound, implied) ← listUpper type predicate resolve | return none
    let restriction ← withLocalDeclD `values type fun values => do
      mkLambdaFVars #[values] (← mkAppM ``Nat.le #[← mkAppM ``List.length #[values], bound])
    return some { predicate := restriction, implied }
  let .forallE name domain body info := type | return none
  if body.hasLooseBVars then return none
  let body ← whnf body
  let list := body.isAppOf ``List
  unless list || body.isConstOf ``Nat do return none
  withLocalDeclD `values type fun values => do
    let source := mkApp predicate values
    let make (bound : Expr) (equal : Bool) (nodupIndex? : Option Expr) : MetaM View := do
      let property (argument : Expr) : MetaM Expr := do
        let operand := mkApp values argument
        let operand ← if list then mkAppM ``List.length #[operand] else pure operand
        if equal then mkEq operand bound else mkAppM ``Nat.le #[operand, bound]
      let restriction ← withLocalDecl name info domain fun argument => do
        mkForallFVars #[argument] (← property argument)
      let implied ← withLocalDeclD `valid source fun valid => do
        withLocalDecl name info domain fun argument => do
          let fact ← mkExpectedTypeHint valid (← whnf source)
          let proof ← if let some index := nodupIndex? then do
              let nodup ← Lynth.Finite.StructureMeta.prove
                (← mkAppM ``List.Nodup #[mkApp values argument]) #[fact]
              mkAppM ``Index.nodup_list_length #[index, mkApp values argument, nodup]
            else Lynth.Finite.StructureMeta.prove (← property argument) #[fact]
          mkLambdaFVars #[values, valid, argument] proof
      checkWithKernel implied
      return { predicate := ← mkLambdaFVars #[values] restriction, implied }
    for bound in ← candidates values source do
      for equal in (if list then [true, false] else [false]) do
        let checkpoint ← Meta.saveState
        try return some (← make bound equal none)
        catch _ => checkpoint.restore
    if list then
      let checkpoint ← Meta.saveState
      try
        let index ← resolve body.getAppArgs[0]!
        return some (← make (← mkAppM ``Index.size #[index]) false (some index))
      catch _ => checkpoint.restore
    return none

end Lynth.Finite.BoundsMeta
