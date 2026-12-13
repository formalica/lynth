module

import Lean
import Lynth.Finite.SetSupport

/-! Derive an overapproximating support from set-producing primitives.
All accepted supports have a kernel-checked completeness proof. Their data
is independent of the synthesized assignment, so allocation remains finite. -/

meta section

namespace Lynth.Finite.SetSupportMeta

open Lean Meta

private structure View where
  support : Expr
  bounded : Expr
  explicit : Bool := true

private def primitive (value : Expr) : Bool :=
  [``Set.image, ``Set.range, ``Union.union, ``Inter.inter, ``SDiff.sdiff,
    ``Insert.insert, ``Singleton.singleton, ``EmptyCollection.emptyCollection,
    ``ite].any value.isAppOf

private partial def visit (type values : Expr) (primary? : Option FVarId)
    (resolve : Expr → MetaM Expr) (ancestors : List Expr := []) : MetaM View := do
  if ancestors.contains values then throwError "set support: recursive producer needs a bound"
  let ancestors := values :: ancestors
  let normalized ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred values fun value => pure (!primitive value)
  let arguments := normalized.getAppArgs
  let result : View ← if normalized.isAppOfArity ``Set.image 4 then do
      if primary?.any arguments[2]!.containsFVar then
        throwError "set support: synthesized image values need a represented support"
      let inner ← visit arguments[0]! arguments[3]! primary? resolve ancestors
      let support ← mkAppM ``List.map #[arguments[2]!, inner.support]
      let bounded ← mkAppM ``SetSupport.image
        #[arguments[3]!, inner.support, inner.bounded, arguments[2]!]
      pure { support, bounded }
    else if normalized.isAppOfArity ``Set.range 3 then do
      if primary?.any arguments[2]!.containsFVar then
        throwError "set support: synthesized range values need a represented support"
      let index ← resolve arguments[0]!
      let bounded ← mkAppM ``SetSupport.range #[index, arguments[2]!]
      let support ← forallTelescopeReducing (← inferType bounded) fun _ result => do
        let membership ← whnf result
        let some (_, _, list) := membership.app3? ``List.Mem
          | throwError "set support: range theorem has no list support"
        pure list
      pure { support, bounded }
    else if normalized.isAppOf ``Union.union then do
      let left := arguments[arguments.size - 2]!
      let right := arguments.back!
      let a ← visit type left primary? resolve ancestors
      let b ← visit type right primary? resolve ancestors
      let support ← mkAppM ``List.append #[a.support, b.support]
      let bounded ← mkAppM ``SetSupport.union
        #[left, right, a.support, b.support, a.bounded, b.bounded]
      pure { support, bounded, explicit := a.explicit || b.explicit }
    else if normalized.isAppOf ``Inter.inter || normalized.isAppOf ``SDiff.sdiff then do
      let left := arguments[arguments.size - 2]!
      let right := arguments.back!
      let checkpoint ← Meta.saveState
      let a? ← try pure (some (← visit type left primary? resolve ancestors)) catch _ =>
        checkpoint.restore
        pure none
      if let some a := a? then
        let name := if normalized.isAppOf ``Inter.inter then
            ``SetSupport.interLeft else ``SetSupport.difference
        let bounded ← mkAppM name #[left, right, a.support, a.bounded]
        pure { a with bounded }
      else
        unless normalized.isAppOf ``Inter.inter do
          throwError "set support: difference has no bounded left operand"
        let b ← visit type right primary? resolve ancestors
        let bounded ← mkAppM ``SetSupport.interRight #[left, right, b.support, b.bounded]
        pure { b with bounded }
    else if normalized.isAppOf ``Insert.insert then do
      let value := arguments[arguments.size - 2]!
      if primary?.any value.containsFVar then
        throwError "set support: synthesized insertion needs a represented support"
      let rest := arguments.back!
      let tail ← visit type rest primary? resolve ancestors
      let support ← mkAppM ``List.cons #[value, tail.support]
      let bounded ← mkAppM ``SetSupport.insert #[value, rest, tail.support, tail.bounded]
      pure { support, bounded }
    else if normalized.isAppOf ``Singleton.singleton then do
      let value := arguments.back!
      if primary?.any value.containsFVar then
        throwError "set support: synthesized singleton needs a represented support"
      let support ← mkListLit type [value]
      let bounded ← mkAppM ``SetSupport.singleton #[value]
      pure { support, bounded }
    else if normalized.isAppOf ``EmptyCollection.emptyCollection then do
      let support ← mkListLit type []
      let bounded ← mkAppOptM ``SetSupport.empty #[some type]
      pure { support, bounded }
    else if normalized.isAppOfArity ``ite 5 then do
      let a ← visit type arguments[3]! primary? resolve ancestors
      let b ← visit type arguments[4]! primary? resolve ancestors
      let support ← mkAppM ``List.append #[a.support, b.support]
      let bounded := mkAppN (mkConst ``SetSupport.conditional)
        #[type, arguments[1]!, arguments[2]!, arguments[3]!, arguments[4]!,
          a.support, b.support, a.bounded, b.bounded]
      pure { support, bounded, explicit := a.explicit || b.explicit }
    else do
      let index ← resolve type
      let size ← mkAppM ``Index.size #[index]
      let support ← mkAppM ``List.map
        #[← mkAppM ``Index.get #[index], ← mkAppM ``List.finRange #[size]]
      let bounded ← mkAppM ``SetSupport.indexed #[index, values]
      pure { support, bounded, explicit := false }
  if primary?.any result.support.containsFVar then
    throwError "set support: allocation depends on the SAT assignment"
  let expected ← withLocalDeclD `value type fun value => do
    let membership ← mkAppM ``Membership.mem #[values, value]
    let bounded ← mkAppM ``Membership.mem #[result.support, value]
    mkForallFVars #[value] (← mkArrow membership bounded)
  let bounded ← mkExpectedTypeHint result.bounded expected
  checkWithKernel bounded
  return { result with bounded }

private def derive? (type values : Expr) (primary? : Option FVarId)
    (resolve : Expr → MetaM Expr) : MetaM (Option View) := do
  let checkpoint ← Meta.saveState
  try
    let result ← visit type values primary? resolve
    unless result.explicit do
      checkpoint.restore
      return none
    return some result
  catch _ =>
    checkpoint.restore
    return none

end Lynth.Finite.SetSupportMeta
