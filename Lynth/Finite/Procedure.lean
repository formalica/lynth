module

import Lean
import all Lynth.Procedure
import all Lynth.Witness
import all Lynth.Sat.Cdcl
import all Lynth.FinSearch.Detect
import all Lynth.Finite.Reflection
import Lynth.Finite.ListMembership
import all Lynth.Finite.DataEquality
import all Lynth.Finite.ListPermutation
import all Lynth.Finite.ProofQuantifiers
import Lynth.Finite.Reachability
import Lynth.Finite.PermutationClosure
import all Lynth.Finite.SupportedClosureMeta
meta import all Lynth.Finite.SupportedClosureMeta
import all Lynth.Finite.GuardedPredicate
import all Lynth.Finite.ConstraintMeta
meta import all Lynth.Finite.ConstraintMeta
import all Lynth.Finite.IndexMeta
meta import all Lynth.Finite.IndexMeta
import all Lynth.Finite.CaseMeta
meta import all Lynth.Finite.CaseMeta
import all Lynth.Finite.FiniteSetMeta
meta import all Lynth.Finite.FiniteSetMeta
import all Lynth.Finite.SetSupportMeta
meta import all Lynth.Finite.SetSupportMeta
import all Lynth.Finite.FinsetSupportMeta
meta import all Lynth.Finite.FinsetSupportMeta

/-!
The first automatic frontend for the shared finite compiler. It reflects
logical structure and finite quantifiers, then lowers Boolean computations
by application type, reduction, and primitive elimination. Primitive
functions are not selected by a puzzle/helper name. Unsupported data remains
unsupported rather than being replaced by disconnected SAT atoms.
-/

meta section

namespace Lynth.Finite.Procedure

open Lean Meta Elab Tactic

initialize registerTraceClass `lynth.finite

private def boolTy : Expr := mkConst ``Bool
private def finTy (n : Nat) : Expr := mkApp (mkConst ``Fin) (mkNatLit n)

private def finLit (n i : Nat) : MetaM Expr := do
  let h ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit n])
  mkAppM ``Fin.mk #[mkNatLit i, h]

private def finBound (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnf ty
  unless ty.isAppOfArity ``Fin 1 do return none
  let n ← whnf ty.getAppArgs[0]!
  return match n with
    | .lit (.natVal value) => some value
    | _ => none

/-- A Boolean reflection and the proof connecting it to the source proposition. -/
private structure Reflected where
  value : Expr
  proof : Expr

private def combine (name : Name) (op : Name) (a b : Reflected) : MetaM Reflected := do
  return ⟨← mkAppM op #[a.value, b.value],
    ← mkAppM name #[a.value, b.value, a.proof, b.proof]⟩

private def simplifyFiniteGuard (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let context ← Simp.mkContext {} #[← Meta.getSimpTheorems] (← Meta.getSimpCongrTheorems)
  let (result, _) ← Meta.simp e context #[← Simp.getSimprocs]
  let some proof := result.proof? | return none
  if result.expr == e then return none
  return some (result.expr, proof)

@[noinline] private def reflectRuntimeIndex (reflect : Expr → MetaM Reflected)
    (index predicate : Expr) (universal : Bool) : MetaM Reflected := do
  let size ← mkAppM ``Index.size #[index]
  let (finitePredicate, rows, connected) ← withLocalDeclD `i (mkApp (mkConst ``Fin) size) fun i => do
    let source := mkApp predicate (← mkAppM ``Index.get #[index, i])
    let result ← reflect source
    return (← mkLambdaFVars #[i] source, ← mkLambdaFVars #[i] result.value,
      ← mkLambdaFVars #[i] result.proof)
  let values ← mkAppM ``List.finRange #[size]
  let value ← mkAppM (if universal then ``List.all else ``List.any) #[values, rows]
  let finiteProof ← mkAppM (if universal then ``Reflection.forallTable else ``Reflection.existsTable)
    #[finitePredicate, rows, connected]
  let proof ← mkAppM (if universal then ``Reflection.forallIndex else ``Reflection.existsIndex)
    #[index, predicate, value, finiteProof]
  return ⟨value, proof⟩

@[noinline] private def reflectCase? (reflect : Expr → MetaM Reflected)
    (source : Expr) : MetaM (Option Reflected) := do
  let checkpoint ← Meta.saveState
  try
    let some discriminant ← CaseMeta.find? source | return none
    let specification (source value : Expr) : MetaM Expr := do
      mkAppM ``Iff #[← mkEq value (mkConst ``Bool.true), source]
    let (result, _) ← (CaseMeta.translate source discriminant boolTy specification
      (fun branch => do
        let reflected ← reflect branch
        return ⟨reflected.value, reflected.proof⟩)).run ()
    return some ⟨result.value, result.proof⟩
  catch _ =>
    checkpoint.restore
    return none

private structure ReflectionMode where
  staged : Bool := false
  primary? : Option FVarId := none
  index? : Option (Expr → MetaM Expr) := none

/-- Representation derivation belongs to the caller. Quantification only
needs a complete finite support and its proved right inverse. -/
private def ReflectionMode.index (mode : ReflectionMode) (type : Expr) : MetaM Expr := do
  let some resolve := mode.index? | return ← Lynth.Finite.IndexMeta.derive type
  let result ← resolve type
  if mode.primary?.any result.containsFVar then
    throwError "finite: quantified support depends on the SAT assignment"
  return result

private def guardedPredicate? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  unless source.isAppOfArity ``Guarded.predicate 4 do return none
  let arguments := source.getAppArgs
  let guarded ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred arguments[1]! fun value => pure
      (!([``Guarded.total, ``Guarded.empty, ``Guarded.sum, ``Guarded.prod,
        ``Guarded.equiv].any value.isAppOf))
  let fields := guarded.getAppArgs
  let predicate := arguments[2]!
  let raw := arguments[3]!
  let proof ← if guarded.isAppOf ``Guarded.total then
      mkAppM ``Guarded.predicate_total #[fields.back!, predicate, raw]
    else if guarded.isAppOf ``Guarded.empty then
      mkAppOptM ``Guarded.predicate_empty
        #[some fields[0]!, some fields[1]!, some predicate, some raw]
    else if guarded.isAppOf ``Guarded.sum then
      mkAppM ``Guarded.predicate_sum
        #[fields[fields.size - 2]!, fields.back!, predicate, raw]
    else if guarded.isAppOf ``Guarded.prod then
      mkAppM ``Guarded.predicate_prod
        #[fields[fields.size - 2]!, fields.back!, predicate, raw]
    else if guarded.isAppOf ``Guarded.equiv then
      mkAppM ``Guarded.predicate_equiv
        #[fields[fields.size - 2]!, fields.back!, predicate, raw]
    else return none
  let some (_, normalized) := (← inferType proof).app2? ``Iff
    | throwError "finite: guarded predicate bridge is not an equivalence"
  let proof ← mkExpectedTypeHint proof (← mkAppM ``Iff #[source, normalized])
  checkWithKernel proof
  return some (normalized, proof)

private def supportedSet? (mode : ReflectionMode) (guard value : Expr) :
    MetaM (Option (Expr × Expr × Expr × Bool)) := do
  unless mode.staged do return none
  let guard ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred guard fun expression => pure (!expression.isAppOf ``Membership.mem)
  unless guard.isAppOf ``Membership.mem do return none
  let arguments := guard.getAppArgs
  if arguments.size < 2 || arguments.back! != value then return none
  let values := arguments[arguments.size - 2]!
  if values.containsFVar value.fvarId! then return none
  let type ← inferType value
  if (← whnf (← inferType values)).isAppOfArity ``Finset 1 then
    let some primary := mode.primary? | return none
    let checkpoint ← Meta.saveState
    let indexed ← try
      discard <| mode.index type
      pure true
    catch _ =>
      checkpoint.restore
      pure false
    if indexed then return none
    let some support ← FinsetSupportMeta.derive? values primary | return none
    return some (values, support.support, support.bounded, true)
  unless ← isDefEq (← inferType values) (← mkAppM ``Set #[type]) do return none
  let some support ← SetSupportMeta.derive? type values mode.primary? mode.index | return none
  return some (values, support.support, support.bounded, false)

/-- These theorems come from the consumer's existing Mathlib imports. -/
private def relationalRule? (source : Expr) : Option Name := do
  if source.isAppOf ``Equiv.Perm.SameCycle then return ``PermutationClosure.sameCycle
  if source.isAppOf `SimpleGraph.Reachable then return `SimpleGraph.reachable_iff_reflTransGen
  if source.isAppOf `SimpleGraph.Connected then
    return `SimpleGraph.connected_iff_exists_forall_reachable
  if source.isAppOfArity ``Membership.mem 5 && source.getAppArgs[3]!.isAppOf `Sym2.mk then
    return `Sym2.mem_iff
  let (_, left, right) ← source.eq?
  if left.isAppOf `SimpleGraph.connectedComponentMk && right.isAppOf `SimpleGraph.connectedComponentMk then
    return `SimpleGraph.ConnectedComponent.eq
  if left.isAppOf `Sym2.mk && right.isAppOf `Sym2.mk then return `Sym2.eq_iff
  none

@[noinline] private def reflectProofQuantifier (reflect : Expr → MetaM Reflected)
    (proposition predicate : Expr) (universal : Bool) : MetaM Reflected := do
  let condition ← reflect proposition
  let decision ← mkAppM ``Reflection.decidableOf #[condition.value, condition.proof]
  let (values, connected) ← withLocalDeclD `proof proposition fun proof => do
    let result ← reflect (mkApp predicate proof)
    return (← mkLambdaFVars #[proof] result.value, ← mkLambdaFVars #[proof] result.proof)
  let absent ← withLocalDeclD `absent (← mkAppM ``Not #[proposition]) fun proof => do
    mkLambdaFVars #[proof] (mkConst (if universal then ``Bool.true else ``Bool.false))
  let value ← mkAppOptM ``dite
    #[some boolTy, some proposition, some decision, some values, some absent]
  let proof ← mkAppOptM (if universal then ``Reflection.forallProof else ``Reflection.existsProof)
    #[some proposition, some decision, some predicate, some values, some connected]
  return ⟨value, proof⟩

private partial def reflectPropCore (mode : ReflectionMode) (e : Expr) : MetaM Reflected := do
  trace[lynth.finite] "reflect hash={hash e} head={e.getAppFn.constName?.getD .anonymous}"
  if let some primary := mode.primary? then
    if !e.containsFVar primary then
      let checkpoint ← Meta.saveState
      try
        let decision ← mkDecide e
        let arguments := decision.getAppArgs
        let environment ← getEnv
        let noncomputableUse := decision.find? fun e =>
          e.getAppFn.constName?.any (Lean.isNoncomputable environment ·)
        if decision.isAppOfArity ``decide 2 then
          if noncomputableUse.isNone && !decision.containsFVar primary then
            return ⟨decision, ← mkAppOptM ``Reflection.decision #[some e, some arguments[1]!]⟩
        checkpoint.restore
      catch _ => checkpoint.restore
  let e ← whnfHeadPred e fun value => do
    if (← FiniteSetMeta.membership? value).isSome then return false
    if (← FiniteSetMeta.relationRules? value).isSome then return false
    if mode.staged && (relationalRule? value).isSome then return false
    pure (!(value.isAppOfArity ``Guarded.predicate 4 || value.isAppOfArity ``ite 5 ||
      value.isAppOfArity ``Int.lt 2 ||
      value.isAppOfArity ``Int.le 2))
  if let some (normalized, connected) ← guardedPredicate? e then
    let reflected ← reflectPropCore mode normalized
    return ⟨reflected.value, ← mkAppM ``Iff.trans
      #[reflected.proof, ← mkAppM ``Iff.symm #[connected]]⟩
  let e ← if e.isAppOfArity ``Guarded.predicate 4 then whnf e else pure e
  if let some (normalized, equality) ← FiniteSetMeta.normalize? e then
    let reflected ← reflectPropCore mode normalized
    let bridge ← mkAppM ``Iff.symm #[← mkAppM ``Eq.to_iff #[equality]]
    return ⟨reflected.value, ← mkAppM ``Iff.trans #[reflected.proof, bridge]⟩
  if mode.staged then
    if let some rule := relationalRule? e then
      if let some (normalized, equality) ← FiniteSetMeta.rewriteWith? rule e then
        let reflected ← reflectPropCore mode normalized
        let bridge ← mkAppM ``Iff.symm #[← mkAppM ``Eq.to_iff #[equality]]
        return ⟨reflected.value, ← mkAppM ``Iff.trans #[reflected.proof, bridge]⟩
  if mode.staged && (e.isAppOfArity ``Relation.ReflTransGen 4 ||
      e.isAppOfArity ``Relation.TransGen 4) then
    let arguments := e.getAppArgs
    let checkpoint ← Meta.saveState
    let index? ← try pure (some (← mode.index arguments[0]!)) catch _ =>
      checkpoint.restore
      pure none
    let some index := index? | do
      if let some primary := mode.primary? then
        if let some (lowered, bridge) ← SupportedClosureMeta.lower? e primary mode.index then
          let reflected ← reflectPropCore mode lowered
          return ⟨reflected.value, ← mkAppM ``Iff.trans
            #[reflected.proof, ← mkAppM ``Iff.symm #[bridge]]⟩
      throwError "finite closure: relation has no certified finite support"
    let (edges, correct) ← withLocalDeclD `left arguments[0]! fun left => do
      withLocalDeclD `right arguments[0]! fun right => do
        let edge ← reflectPropCore mode (mkApp2 arguments[1]! left right)
        return (← mkLambdaFVars #[left, right] edge.value,
          ← mkLambdaFVars #[left, right] edge.proof)
    let reflexive := e.isAppOf ``Relation.ReflTransGen
    let name := if reflexive then ``Reachability.reflexive else ``Reachability.positive
    let theoremName := if reflexive then ``Reachability.reflexive_correct
      else ``Reachability.positive_correct
    let pair ← mkAppM ``Prod.mk #[arguments[2]!, arguments[3]!]
    let value ← mkAppM name #[index, edges, pair]
    let proof ← mkAppM theoremName
      #[index, arguments[1]!, edges, correct, arguments[2]!, arguments[3]!]
    return ⟨value, proof⟩
  if e.isConstOf ``True then return ⟨mkConst ``Bool.true, mkConst ``Reflection.truth⟩
  if e.isConstOf ``False then return ⟨mkConst ``Bool.false, mkConst ``Reflection.falsity⟩
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let condition ← reflectPropCore mode args[1]!
    let yes ← reflectPropCore mode args[3]!
    let no ← reflectPropCore mode args[4]!
    let value ← mkAppM ``cond #[condition.value, yes.value, no.value]
    let proof ← mkAppOptM ``Reflection.conditionalProp
      #[some condition.value, some yes.value, some no.value, some args[1]!,
        some args[3]!, some args[4]!, some args[2]!, some condition.proof, some yes.proof, some no.proof]
    return ⟨value, proof⟩
  match e with
  | .forallE name dom body bi =>
    if ← isProp dom then
      if body.hasLooseBVars then
        let predicate := mkLambda name bi dom body
        return ← reflectProofQuantifier (reflectPropCore mode) dom predicate true
      let a ← reflectPropCore mode dom
      let b ← reflectPropCore mode body
      let neg ← mkAppM ``Bool.not #[a.value]
      return ⟨← mkAppM ``Bool.or #[neg, b.value],
        ← mkAppM ``Reflection.implication #[a.value, b.value, a.proof, b.proof]⟩
    let pred := mkLambda name bi dom body
    let bounded? ← withLocalDecl name bi dom fun value => do
      let body ← whnf (body.instantiate1 value)
      let .forallE _ guard consequence _ := body | return none
      if let some (values, support, bounded, finiteSet) ← supportedSet? mode guard value then
        let predicate ← withLocalDeclD `member guard fun proof =>
          mkLambdaFVars #[value, proof] (consequence.instantiate1 proof)
        let theoremName := if finiteSet then ``FinsetSupport.forall_quantifier
          else ``SetSupport.forall_quantifier
        let bridge ← mkAppM theoremName #[values, support, bounded, predicate]
        let some (_, lowered) := (← inferType bridge).app2? ``Iff
          | throwError "finite: support quantifier bridge is not an equivalence"
        let bridge ← mkExpectedTypeHint bridge (← mkAppM ``Iff #[e, lowered])
        let reflected ← reflectPropCore mode lowered
        return some (Reflected.mk reflected.value (← mkAppM ``Iff.trans
          #[reflected.proof, ← mkAppM ``Iff.symm #[bridge]]))
      let guard ← whnfHeadPred guard fun value => do
        return (← FiniteSetMeta.membership? value).isNone
      if !consequence.hasLooseBVars then
        if (← FiniteSetMeta.membership? guard).isSome then return none
      let finiteGuard : MetaM (Option Reflected) := do
        unless ← isProp guard do return none
        let predicate ← mkLambdaFVars #[value] guard
        let subtype ← mkAppM ``Subtype #[predicate]
        let finite ← try
          discard <| mode.index subtype
          pure true
          catch _ => pure false
        unless finite do return none
        let dependent ← withLocalDeclD `guard guard fun proof =>
          mkLambdaFVars #[value, proof] (consequence.instantiate1 proof)
        let packaged ← withLocalDeclD `item subtype fun item => do
          let a ← mkAppM ``Subtype.val #[item]
          let h ← mkAppM ``Subtype.property #[item]
          mkForallFVars #[item] (mkApp2 dependent a h)
        let reflected ← reflectPropCore mode packaged
        return some (Reflected.mk reflected.value (← mkAppM ``Reflection.forallGuard
          #[predicate, dependent, reflected.value, reflected.proof]))
      if consequence.hasLooseBVars then return ← finiteGuard
      let some (_, item, values) := guard.app3? ``List.Mem | return ← finiteGuard
      if item != value || values.containsFVar value.fvarId! then return none
      let inner ← reflectPropCore mode consequence
      let predicate ← mkLambdaFVars #[value] consequence
      let function ← mkLambdaFVars #[value] inner.value
      let proof ← mkLambdaFVars #[value] inner.proof
      let result ← mkAppM ``List.all #[values, function]
      return some (Reflected.mk result (← mkAppM ``Reflection.forallList
        #[values, predicate, function, proof]))
    if let some reflected := bounded? then return reflected
    if (← whnf dom).isConstOf ``Bool then
      let a ← reflectPropCore mode (body.instantiate1 (mkConst ``Bool.false))
      let b ← reflectPropCore mode (body.instantiate1 (mkConst ``Bool.true))
      return ⟨← mkAppM ``Bool.and #[a.value, b.value],
        ← mkAppM ``Reflection.forallBool #[pred, a.value, b.value, a.proof, b.proof]⟩
    if mode.staged then
      let index? ← try pure (some (← mode.index dom)) catch _ => pure none
      if let some index := index? then
        return ← reflectRuntimeIndex (reflectPropCore mode) index pred true
    let some n ← finBound dom | do
      let indexed? ← try pure (some (← mode.index dom)) catch _ => pure none
      let some index := indexed? | do
        if let some result ← reflectCase? (reflectPropCore mode) e then return result
        if let some (normalized, equality) ← simplifyFiniteGuard e then
          let reflected ← reflectPropCore mode normalized
          let bridge ← mkAppM ``Iff.symm #[← mkAppM ``Eq.to_iff #[equality]]
          return ⟨reflected.value, ← mkAppM ``Iff.trans #[reflected.proof, bridge]⟩
        throwError "finite: quantified domain has no finite support {dom} in {e}"
      let size ← mkAppM ``Index.size #[index]
      let some n ← getNatValue? (← whnf size)
        | return ← reflectRuntimeIndex (reflectPropCore mode) index pred true
      let finite ← withLocalDeclD name (finTy n) fun i => do
        mkForallFVars #[i] (body.instantiate1 (← mkAppM ``Index.get #[index, i]))
      let reflected ← reflectPropCore mode finite
      return ⟨reflected.value, ← mkAppM ``Reflection.forallIndex
        #[index, pred, reflected.value, reflected.proof]⟩
    if n > Lynth.FinSearch.Detect.maxCells then throwError "finite: quantifier budget"
    if n == 0 then return ⟨mkConst ``Bool.true, ← mkAppM ``Reflection.forallZero #[pred]⟩
    if n == 1 then
      let branch ← reflectPropCore mode (body.instantiate1 (← finLit 1 0))
      return ⟨branch.value, ← mkAppM ``Reflection.forallOne #[pred, branch.value, branch.proof]⟩
    let left := n / 2
    let right := n - left
    let leftProp ← withLocalDeclD name (finTy left) fun i => do
      mkForallFVars #[i] (body.instantiate1 (← mkAppM ``Fin.castAdd #[mkNatLit right, i]))
    let rightProp ← withLocalDeclD name (finTy right) fun i => do
      mkForallFVars #[i] (body.instantiate1 (← mkAppM ``Fin.natAdd #[mkNatLit left, i]))
    let a ← reflectPropCore mode leftProp
    let b ← reflectPropCore mode rightProp
    return ⟨← mkAppM ``Bool.and #[a.value, b.value],
      ← mkAppOptM ``Reflection.forallSplit #[some (mkNatLit left), some (mkNatLit right),
        some pred, some a.value, some b.value, some a.proof, some b.proof]⟩
  | _ => pure ()
  let args := e.getAppArgs
  if e.isAppOfArity ``Exists 2 then
    let dom ← whnf args[0]!
    let pred := args[1]!
    if ← isProp dom then
      return ← reflectProofQuantifier (reflectPropCore mode) dom pred false
    let bounded? ← withLocalDeclD `value dom fun value => do
      let body ← whnf (mkApp pred value)
      let some (guard, consequence) := body.app2? ``And | return none
      if let some (values, support, bounded, finiteSet) ← supportedSet? mode guard value then
        let predicate ← mkLambdaFVars #[value] consequence
        let theoremName := if finiteSet then ``FinsetSupport.exists_quantifier
          else ``SetSupport.exists_quantifier
        let bridge ← mkAppM theoremName #[values, support, bounded, predicate]
        let some (_, lowered) := (← inferType bridge).app2? ``Iff
          | throwError "finite: support quantifier bridge is not an equivalence"
        let bridge ← mkExpectedTypeHint bridge (← mkAppM ``Iff #[e, lowered])
        let reflected ← reflectPropCore mode lowered
        return some (Reflected.mk reflected.value (← mkAppM ``Iff.trans
          #[reflected.proof, ← mkAppM ``Iff.symm #[bridge]]))
      let guard ← whnfHeadPred guard fun value => do
        return (← FiniteSetMeta.membership? value).isNone
      let some (_, item, values) := guard.app3? ``List.Mem | return none
      if item != value || values.containsFVar value.fvarId! then return none
      let inner ← reflectPropCore mode consequence
      let predicate ← mkLambdaFVars #[value] consequence
      let function ← mkLambdaFVars #[value] inner.value
      let proof ← mkLambdaFVars #[value] inner.proof
      let result ← mkAppM ``List.any #[values, function]
      return some (Reflected.mk result (← mkAppM ``Reflection.existsList
        #[values, predicate, function, proof]))
    if let some reflected := bounded? then return reflected
    if dom.isConstOf ``Bool then
      let a ← reflectPropCore mode (mkApp pred (mkConst ``Bool.false))
      let b ← reflectPropCore mode (mkApp pred (mkConst ``Bool.true))
      return ⟨← mkAppM ``Bool.or #[a.value, b.value],
        ← mkAppM ``Reflection.existsBool #[pred, a.value, b.value, a.proof, b.proof]⟩
    if mode.staged then
      let index? ← try pure (some (← mode.index dom)) catch _ => pure none
      if let some index := index? then
        return ← reflectRuntimeIndex (reflectPropCore mode) index pred false
    let some n ← finBound dom | do
      let indexed? ← try pure (some (← mode.index dom)) catch _ => pure none
      let some index := indexed? | do
        if let some result ← reflectCase? (reflectPropCore mode) e then return result
        if let some (normalized, equality) ← simplifyFiniteGuard e then
          let reflected ← reflectPropCore mode normalized
          let bridge ← mkAppM ``Iff.symm #[← mkAppM ``Eq.to_iff #[equality]]
          return ⟨reflected.value, ← mkAppM ``Iff.trans #[reflected.proof, bridge]⟩
        throwError "finite: existential domain has no finite support {dom} in {e}"
      let size ← mkAppM ``Index.size #[index]
      let some n ← getNatValue? (← whnf size)
        | return ← reflectRuntimeIndex (reflectPropCore mode) index pred false
      let finite ← withLocalDeclD `i (finTy n) fun i => do
        mkLambdaFVars #[i] (mkApp pred (← mkAppM ``Index.get #[index, i]))
      let reflected ← reflectPropCore mode (← mkAppM ``Exists #[finite])
      return ⟨reflected.value, ← mkAppM ``Reflection.existsIndex
        #[index, pred, reflected.value, reflected.proof]⟩
    if n > Lynth.FinSearch.Detect.maxCells then throwError "finite: quantifier budget"
    if n == 0 then return ⟨mkConst ``Bool.false, ← mkAppM ``Reflection.existsZero #[pred]⟩
    if n == 1 then
      let branch ← reflectPropCore mode (mkApp pred (← finLit 1 0))
      return ⟨branch.value, ← mkAppM ``Reflection.existsOne #[pred, branch.value, branch.proof]⟩
    let left := n / 2
    let right := n - left
    let leftPred ← withLocalDeclD `i (finTy left) fun i => do
      mkLambdaFVars #[i] (mkApp pred (← mkAppM ``Fin.castAdd #[mkNatLit right, i]))
    let rightPred ← withLocalDeclD `i (finTy right) fun i => do
      mkLambdaFVars #[i] (mkApp pred (← mkAppM ``Fin.natAdd #[mkNatLit left, i]))
    let a ← reflectPropCore mode (← mkAppM ``Exists #[leftPred])
    let b ← reflectPropCore mode (← mkAppM ``Exists #[rightPred])
    return ⟨← mkAppM ``Bool.or #[a.value, b.value],
      ← mkAppOptM ``Reflection.existsSplit #[some (mkNatLit left), some (mkNatLit right),
        some pred, some a.value, some b.value, some a.proof, some b.proof]⟩
  if e.isAppOfArity ``And 2 then
    return ← combine ``Reflection.conjunction ``Bool.and
      (← reflectPropCore mode args[0]!) (← reflectPropCore mode args[1]!)
  if e.isAppOfArity ``Or 2 then
    return ← combine ``Reflection.disjunction ``Bool.or
      (← reflectPropCore mode args[0]!) (← reflectPropCore mode args[1]!)
  if e.isAppOfArity ``Iff 2 then
    let a ← reflectPropCore mode args[0]!
    let b ← reflectPropCore mode args[1]!
    return ⟨← mkAppM ``BEq.beq #[a.value, b.value],
      ← mkAppM ``Reflection.equivalence #[a.value, b.value, a.proof, b.proof]⟩
  if let some (ty, relation, values) := e.app3? ``List.Pairwise then
    let (function, proof) ← withLocalDeclD `a ty fun a =>
      withLocalDeclD `b ty fun b => do
        let reflected ← reflectPropCore mode (mkApp2 relation a b)
        return (← mkLambdaFVars #[a, b] reflected.value,
          ← mkLambdaFVars #[a, b] reflected.proof)
    return ⟨← mkAppM ``Reflection.pairwise #[values, function],
      ← mkAppM ``Reflection.pairwise_correct #[values, relation, function, proof]⟩
  if let some (ty, left, right) := e.app3? ``List.Perm then
    let (function, proof) ← withLocalDeclD `a ty fun a =>
      withLocalDeclD `b ty fun b => do
        let reflected ← reflectPropCore mode (← mkEq a b)
        return (← mkLambdaFVars #[a, b] reflected.value,
          ← mkLambdaFVars #[a, b] reflected.proof)
    let value ← mkAppM ``Reflection.permutation #[left, right, function]
    let some lowered ← unfoldDefinition? value
      | throwError "finite: permutation primitive has no implementation"
    return ⟨lowered.headBeta, ← mkAppM ``Reflection.permutation_correct
      #[left, right, function, proof]⟩
  if e.isAppOfArity ``Eq 3 then
    if (← whnf args[0]!).isConstOf ``Bool then
      return ⟨← mkAppM ``BEq.beq #[args[1]!, args[2]!],
        ← mkAppM ``Reflection.booleanEq #[args[1]!, args[2]!]⟩
  if let some (ty, a, b) := e.eq? then
    let ty ← whnf ty
    if ← isProp ty then
      return ⟨mkConst ``Bool.true, ← mkAppM ``Reflection.proofEq #[a, b]⟩
    if let some (_, predicate) := ty.app2? ``Subtype then
      let left ← mkAppM ``Subtype.val #[a]
      let right ← mkAppM ``Subtype.val #[b]
      let reflected ← reflectPropCore mode (← mkEq left right)
      return ⟨reflected.value, ← mkAppM ``Reflection.subtypeEq
        #[predicate, a, b, reflected.value, reflected.proof]⟩
    if ty.isAppOfArity ``Prod 2 then
      let left ← mkEq (← mkAppM ``Prod.fst #[a]) (← mkAppM ``Prod.fst #[b])
      let right ← mkEq (← mkAppM ``Prod.snd #[a]) (← mkAppM ``Prod.snd #[b])
      let reflected ← reflectPropCore mode (← mkAppM ``And #[left, right])
      return ⟨reflected.value, ← mkAppM ``Reflection.productEq
        #[a, b, reflected.value, reflected.proof]⟩
    if let .forallE name domain body info := ty then
      let pointwise ← withLocalDecl name info domain fun value => do
        mkForallFVars #[value] (← mkEq (mkApp a value) (mkApp b value))
      let reflected ← reflectPropCore mode pointwise
      return ⟨reflected.value, ← mkAppM ``Reflection.functionEq
        #[a, b, reflected.value, reflected.proof]⟩
    -- The word compiler owns bitvector equality, just as it owns scalar
    -- comparisons. Keep its operands intact instead of enumerating all words.
    if !(ty.isConstOf ``Nat) && !(ty.isConstOf ``Int) && !(ty.isAppOfArity ``Fin 1) &&
        !(mode.staged && ty.isAppOfArity ``BitVec 1) then
      if mode.staged then
        let checkpoint ← Meta.saveState
        try
          if let some name := ty.getAppFn.constName? then
            if (getStructureInfo? (← getEnv) name).isSome then
              let view ← Lynth.Finite.ConstraintMeta.derive ty
              let left ← mkAppM ``Equiv.invFun #[view.equivalence, a]
              let right ← mkAppM ``Equiv.invFun #[view.equivalence, b]
              let reflected ← reflectPropCore mode (← mkEq left right)
              return ⟨reflected.value, ← mkAppM ``Reflection.equivEq
                #[view.equivalence, a, b, reflected.value, reflected.proof]⟩
        catch _ => checkpoint.restore
      let index? ← try pure (some (← Lynth.Finite.IndexMeta.derive ty)) catch _ => pure none
      if let some index := index? then
        let left ← mkAppM ``Index.find #[index, a]
        let right ← mkAppM ``Index.find #[index, b]
        let reflected ← reflectPropCore mode (← mkEq left right)
        return ⟨reflected.value, ← mkAppM ``Reflection.indexEq
          #[index, a, b, reflected.value, reflected.proof]⟩
      if let some name := ty.getAppFn.constName? then
        if (getStructureInfo? (← getEnv) name).isSome then
          let view ← Lynth.Finite.ConstraintMeta.derive ty
          let left ← mkAppM ``Equiv.invFun #[view.equivalence, a]
          let right ← mkAppM ``Equiv.invFun #[view.equivalence, b]
          let reflected ← reflectPropCore mode (← mkEq left right)
          return ⟨reflected.value, ← mkAppM ``Reflection.equivEq
            #[view.equivalence, a, b, reflected.value, reflected.proof]⟩
  if mode.staged then
    if let some (element, item, values) := e.app3? ``List.Mem then
      let (predicate, correct) ← withLocalDeclD `value element fun value => do
        let result ← reflectPropCore mode (← mkEq item value)
        return (← mkLambdaFVars #[value] result.value, ← mkLambdaFVars #[value] result.proof)
      return ⟨← mkAppM ``List.any #[values, predicate],
        ← mkAppM ``Reflection.listMembership #[values, item, predicate, correct]⟩
  let instance? : Option Expr ← match e.app2? ``Nat.le with
    | some (a, b) => pure (some (← mkAppM ``Nat.decLe #[a, b]))
    | none => match e.app2? ``Nat.lt with
      | some (a, b) => pure (some (← mkAppM ``Nat.decLt #[a, b]))
      | none => match e.app2? ``Int.le with
        | some (a, b) => pure (some (← mkAppM ``Int.decLe #[a, b]))
        | none => match e.app2? ``Int.lt with
          | some (a, b) => pure (some (← mkAppM ``Int.decLt #[a, b]))
          | none => match e.app3? ``List.Mem with
            | some (_, item, values) =>
              let membership ← mkAppM ``Membership.mem #[values, item]
              pure (some (← synthInstance (mkApp (mkConst ``Decidable) membership)))
            | none => pure none
  let decision? ← try
    pure (some (← match instance? with
      | some inst => mkAppOptM ``decide #[some e, some inst]
      | none => mkDecide e))
    catch _ => pure none
  let some decision := decision? | do
    if let some result ← reflectCase? (reflectPropCore mode) e then return result
    throwError "finite: no decidable reflection for {e}"
  return ⟨decision, ← mkAppOptM ``Reflection.decision #[some e, instance?]⟩

private def reflectProp (source : Expr) : MetaM Reflected := reflectPropCore {} source

private def reflectPropRuntime (source : Expr) (primary? : Option FVarId := none)
    (index? : Option (Expr → MetaM Expr) := none) : MetaM Reflected :=
  reflectPropCore { staged := true, primary? := primary?, index? := index? } source

private structure Wire where
  epoch : Nat
  value : Expr
  proof : Expr

private structure Step where
  before : Expr
  node : Expr
  after : Expr

private structure Build where
  inputs : Nat
  size : Nat
  circuit : Expr
  stage : Expr
  valuation : Expr
  values : Expr
  denotation : Expr
  context : LocalContext
  instances : LocalInstances
  wires : Array Wire := #[]
  environments : Array Expr := #[]
  skips : Array (Array Expr) := #[]
  wireProofs : Std.HashMap Nat Expr := {}
  steps : Array Step := #[]
  memo : Std.HashMap Expr Nat := {}

private abbrev BuildM := StateRefT Build MetaM

private def inBuildContext {α : Type} (action : BuildM α) : BuildM α := do
  let s ← get
  withLCtx s.context s.instances action

private def bindStage (value : Expr) : BuildM Expr := inBuildContext do
  let s ← get
  if value.containsFVar s.valuation.fvarId! then
    throwError "finite: a stage depends on unbound synthesis inputs"
  let name ← mkAuxDeclName `_lynth_finite_stage
  mkAuxDefinitionFor name value (zetaDelta := true)

private def wireProof (index : Nat) : BuildM Expr := inBuildContext do
  let s ← get
  if let some proof := s.wireProofs[index]? then return proof
  let some wire := s.wires[index]? | throwError "finite: missing wire"
  let mut cursor := s.environments.size - 1
  let mut summary : Option Expr := none
  while cursor > wire.epoch do
    let level := (cursor - wire.epoch).log2
    let hop := getElem! (s.skips[cursor]!) level
    summary ← match summary with
      | none => pure (some hop)
      | some later => do
        let composed ← mkAppM ``Reflection.Prefix.trans #[hop, later]
        pure (some composed)
    cursor := cursor - 2 ^ level
  let proof ← match summary with
    | none => pure wire.proof
    | some composed => do
      let argument ← finLit (s.inputs + wire.epoch) index
      let frame ← mkAppM ``Reflection.Prefix.at #[composed, argument]
      mkAppM ``Eq.trans #[frame, wire.proof]
  modify fun s => { s with wireProofs := s.wireProofs.insert index proof }
  return proof

private def emit (node meaning localProof : Expr) : BuildM Nat := inBuildContext do
  let s ← get
  if s.size - s.inputs ≥ Lynth.FinSearch.Detect.maxCells then
    throwError "finite: circuit budget"
  let value ← mkAppM ``Node.eval #[node, s.values]
  let localProof ← mkExpectedTypeHint localProof (← mkEq value meaning)
  let valueFunction ← mkLambdaFVars #[s.valuation] meaning
  let nodeProof ← mkLambdaFVars #[s.valuation] localProof
  let next ← mkAppM ``Stage.push #[s.stage, node, valueFunction, nodeProof]
  let stage ← bindStage next
  let (circuit, values, denotation) ← inBuildContext do
    pure (← mkAppM ``Stage.circuit #[stage],
      ← mkAppM ``Stage.values #[stage, s.valuation],
      ← mkAppM ``Stage.correct #[stage, s.valuation])
  let epoch := s.environments.size
  let skips ← inBuildContext do
    let hsize ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit s.size, mkNatLit (s.size + 1)])
    let expected ← mkAppM ``Reflection.Prefix #[hsize, s.values, values]
    let first ← mkExpectedTypeHint
      (← mkAppM ``Reflection.Prefix.step #[s.values, meaning]) expected
    let first ← mkAuxTheorem expected first (zetaDelta := true)
      (kind? := `lynth_finite_prefix)
    let mut row := #[first]
    let mut distance := 2
    let mut level := 1
    while distance ≤ epoch do
      let middle := epoch - distance / 2
      let older := getElem! (s.skips[middle]!) (level - 1)
      let newer := getElem! row (level - 1)
      let combined ← mkAppM ``Reflection.Prefix.trans #[older, newer]
      let combined ← mkAuxTheorem (← inferType combined) combined (zetaDelta := true)
        (kind? := `lynth_finite_prefix)
      row := row.push combined
      distance := distance * 2
      level := level + 1
    pure row
  let lastProof ← inBuildContext do
    let last ← finLit (s.size + 1) s.size
    let type ← mkEq (mkApp values last) meaning
    let proof ← mkExpectedTypeHint (← mkEqRefl meaning) type
    mkAuxTheorem type proof (zetaDelta := true) (kind? := `lynth_finite_wire)
  modify fun current => { current with
    size := s.size + 1
    circuit := circuit
    stage := stage
    values := values
    denotation := denotation
    wires := s.wires.push ⟨epoch, meaning, lastProof⟩
    environments := s.environments.push values
    skips := s.skips.push skips
    steps := s.steps.push ⟨s.circuit, node, circuit⟩
    wireProofs := {} }
  return s.size

private def constant (e : Expr) : BuildM Nat := inBuildContext do
  let s ← get
  emit (mkAppN (mkConst ``Node.constant) #[mkNatLit s.size, e]) e (← mkEqRefl e)

private def binary (op : Expr) (a b : Nat) (meaning : Expr) : BuildM Nat := inBuildContext do
  let s ← get
  let ha ← wireProof a
  let hb ← wireProof b
  let proof ← mkAppM ``congrArg₂ #[op, ha, hb]
  let a ← finLit s.size a
  let b ← finLit s.size b
  emit (mkAppN (mkConst ``Node.binary) #[mkNatLit s.size, op, a, b]) meaning proof

private def conditional (condition yes no : Nat) (meaning bridge : Expr) : BuildM Nat := inBuildContext do
  let s ← get
  let tupleTy ← mkArrow (finTy 3) boolTy
  let op ← withLocalDeclD `args tupleTy fun args => do
    let c := mkApp args (← finLit 3 0)
    let y := mkApp args (← finLit 3 1)
    let n := mkApp args (← finLit 3 2)
    mkLambdaFVars #[args] (← mkAppM ``cond #[c, y, n])
  let wires ← #[condition, yes, no].mapM fun index => do finLit s.size index
  let list ← mkListLit (finTy s.size) wires.toList
  let indices ← withLocalDeclD `i (finTy 3) fun i => do
    let index ← mkAppM ``Fin.val #[i]
    let value ← mkAppM ``List.getD #[list, index, wires[0]!]
    mkLambdaFVars #[i] value
  let actual ← withLocalDeclD `i (finTy 3) fun i =>
    mkLambdaFVars #[i] (mkApp s.values (mkApp indices i))
  let some sourceCondition := s.wires[condition]? | throwError "finite: missing condition"
  let some sourceYes := s.wires[yes]? | throwError "finite: missing branch"
  let some sourceNo := s.wires[no]? | throwError "finite: missing branch"
  let sourceValues := [sourceCondition.value, sourceYes.value, sourceNo.value]
  let sourceList ← mkListLit boolTy sourceValues
  let source ← withLocalDeclD `i (finTy 3) fun i => do
    let value ← mkAppM ``List.getD #[sourceList, ← mkAppM ``Fin.val #[i], sourceValues[0]!]
    mkLambdaFVars #[i] value
  let hc ← wireProof condition
  let hy ← wireProof yes
  let hn ← wireProof no
  let proof ← mkAppM ``Reflection.ternaryCongr #[op, actual, source, hc, hy, hn]
  let proof ← mkAppM ``Eq.trans #[proof, bridge]
  emit (mkAppN (mkConst ``Node.primitive)
    #[mkNatLit s.size, mkNatLit 3, op, indices]) meaning proof

private inductive Plan where
  | constant : Expr → Plan
  | input : Nat → Plan
  | binary : Expr → Expr → Expr → Plan
  | conditional : Expr → Expr → Expr → Expr → Plan
  | alias : Expr → Plan

private def conditionalApplication (context branch original : Expr) : MetaM Plan := do
  let args := branch.getAppArgs
  let reflected ← reflectProp args[1]!
  let yes := mkApp context args[3]!
  let no := mkApp context args[4]!
  let hcondition ← mkAppOptM ``Reflection.conditional
    #[some reflected.value, some args[1]!, some args[2]!, some yes, some no,
      some reflected.proof]
  let happly ← mkAppOptM ``Reflection.applyConditional
    #[some args[0]!, some boolTy, some context, some args[1]!, some args[2]!,
      some args[3]!, some args[4]!]
  let bridge ← mkAppM ``Eq.trans #[hcondition, happly]
  let result ← mkAppM ``cond #[reflected.value, yes, no]
  let bridge ← mkExpectedTypeHint bridge (← mkEq result original)
  return .conditional reflected.value yes no bridge

private def classifyBool (bits e : Expr) : MetaM Plan := do
  if !e.containsFVar bits.fvarId! then return .constant (← whnf e)
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let reflected ← reflectProp args[1]!
    let bridge ← mkAppOptM ``Reflection.conditional
      #[some reflected.value, some args[1]!, some args[2]!, some args[3]!,
        some args[4]!, some reflected.proof]
    return .conditional reflected.value args[3]! args[4]! bridge
  let binaryTy ← mkArrow boolTy (← mkArrow boolTy boolTy)
  match e with
  | .app (.app op a) b =>
    if !op.containsFVar bits.fvarId! && (← isDefEq (← inferType op) binaryTy) then
      return .binary op a b
  | _ => pure ()
  let unaryTy ← mkArrow boolTy boolTy
  match e with
  | .app op a =>
    if !op.containsFVar bits.fvarId! && (← isDefEq (← inferType op) unaryTy) then
      let lifted ← withLocalDeclD `a boolTy fun a =>
        withLocalDeclD `unused boolTy fun unused => mkLambdaFVars #[a, unused] (mkApp op a)
      return .binary lifted a a
  | _ => pure ()
  match e with
  | .app fn arg =>
    if arg.isAppOfArity ``ite 5 then
      let .forallE _ _ body _ ← whnf (← inferType fn)
        | throwError "finite: conditional application type"
      unless body.hasLooseBVars do return ← conditionalApplication fn arg e
    if fn.isAppOfArity ``ite 5 then
      let context ← withLocalDeclD `fn (← inferType fn) fun f =>
        mkLambdaFVars #[f] (mkApp f arg)
      return ← conditionalApplication context fn e
  | _ => pure ()
  if e.getAppFn == bits then
    let args := e.getAppArgs
    unless args.size == 1 do throwError "finite: input application arity"
    let indexExpr ← mkAppM ``Fin.val #[args[0]!]
    let .lit (.natVal index) ← whnf indexExpr | throwError "finite: symbolic input index"
    return .input index
  let reduced ← whnf e
  if reduced.getAppFn.isConstOf ``Bool.rec then
    let args := reduced.getAppArgs
    if args.size == 4 then
      if !(← isDefEq (← inferType args[1]!) boolTy) ||
          !(← isDefEq (← inferType args[2]!) boolTy) then
        throwError "finite: Boolean eliminator expected"
      let value ← mkAppM ``cond #[args[3]!, args[2]!, args[1]!]
      let bridge ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq value e)
      return .conditional args[3]! args[2]! args[1]! bridge
  if reduced == e then throwError "finite: unsupported Boolean computation {e}"
  return .alias reduced

private inductive Work where
  | visit : Expr → Work
  | binary : Expr → Expr → Expr → Expr → Work
  | conditional : Expr → Expr → Expr → Expr → Expr → Work
  | alias : Expr → Expr → Work

private def resultOf (e : Expr) : BuildM Nat := do
  let some result := (← get).memo[e]? | throwError "finite: missing subexpression"
  return result

private def remember (e : Expr) (index : Nat) : BuildM Unit :=
  modify fun state => { state with memo := state.memo.insert e index }

/-- An explicit worklist avoids consuming Lean's recursion budget merely
because a composition or finite conjunction has many nodes. -/
private def lowerBool (bits root : Expr) : BuildM Nat := do
  let mut work : List Work := [.visit root]
  while true do
    match work with
    | [] => return ← resultOf root
    | task :: rest =>
      work := rest
      match task with
      | .visit e =>
        if (← get).memo.contains e then continue
        let plan ← inBuildContext do classifyBool bits e
        match plan with
        | .input index =>
          if index ≥ (← get).inputs then throwError "finite: input index"
          remember e index
        | .constant value =>
          let cached := (← get).memo[value]?
          let index ← match cached with
            | some index => pure index
            | none => do
              let index ← constant value
              remember value index
              pure index
          remember e index
        | .binary op a b =>
          work := .visit a :: .visit b :: .binary e op a b :: work
        | .conditional c yes no bridge =>
          work := .visit c :: .visit yes :: .visit no :: .conditional e c yes no bridge :: work
        | .alias reduced => work := .visit reduced :: .alias e reduced :: work
      | .binary e op a b =>
        let index ← binary op (← resultOf a) (← resultOf b) e
        remember e index
      | .conditional e c yes no bridge =>
        let index ← conditional (← resultOf c) (← resultOf yes) (← resultOf no) e bridge
        remember e index
      | .alias e reduced => remember e (← resultOf reduced)
  throwError "finite: Boolean worklist terminated without an output"

private structure Domain where
  width : Nat
  codec : Expr
  decode : Expr

private def domain (ty : Expr) : MetaM Domain := do
  let ty ← whnf ty
  if ty.isConstOf ``Bool then
    let decode ← withLocalDeclD `bits (← mkArrow (finTy 1) boolTy) fun bits => do
      mkLambdaFVars #[bits] (mkApp bits (← finLit 1 0))
    return ⟨1, mkConst ``Codec.bool, decode⟩
  match ty with
  | .forallE _ dom cod _ =>
    if cod.hasLooseBVars || !(← whnf cod).isConstOf ``Bool then
      throwError "finite: output representation"
    let some n ← finBound dom | throwError "finite: function index representation"
    let decode ← withLocalDeclD `bits ty fun bits => mkLambdaFVars #[bits] bits
    return ⟨n, mkApp (mkConst ``Codec.bits) (mkNatLit n), decode⟩
  | _ => throwError "finite: output representation"

private structure Translation where
  layout : Domain
  circuit : Expr
  size : Nat
  output : Expr
  correct : Expr
  initial : Expr
  steps : Array Step

private def translate (shape : Lynth.Witness.WitShape) : MetaM Translation := do
  let layout ← domain shape.dom
  if layout.width > Lynth.FinSearch.Detect.maxCells then throwError "finite: input budget"
  withLocalDeclD `bits (← mkArrow (finTy layout.width) boolTy) fun bits => do
    let pred := mkApp shape.pred (mkApp layout.decode bits)
    trace[lynth.finite] "reflecting {layout.width} inputs"
    let reflected ← reflectProp pred
    trace[lynth.finite] "source reflected"
    let stage := mkApp (mkConst ``Stage.initial) (mkNatLit layout.width)
    let values ← mkAppM ``Stage.values #[stage, bits]
    let wires ← (List.range layout.width).toArray.mapM fun index => do
      let value := mkApp bits (← finLit layout.width index)
      return { epoch := 0, value := value, proof := ← mkEqRefl value : Wire }
    let initial : Build := {
      inputs := layout.width
      size := layout.width
      circuit := ← mkAppM ``Stage.circuit #[stage]
      stage := stage
      valuation := bits
      values := values
      denotation := ← mkAppM ``Stage.correct #[stage, bits]
      context := ← getLCtx
      instances := ← getLocalInstances
      wires := wires
      environments := #[values]
      skips := #[#[]] }
    let ((out, pointProof), state) ← (do
      let out ← lowerBool bits reflected.value
      let proof ← wireProof out
      pure (out, proof)).run initial
    trace[lynth.finite] "lowered {state.size - state.inputs} nodes"
    withLCtx state.context state.instances do
      let output ← finLit state.size out
      let some wire := state.wires[out]? | throwError "finite: missing output wire"
      unless ← isDefEq wire.value reflected.value do throwError "finite: output meaning did not reduce"
      let he ← mkExpectedTypeHint pointProof (← mkEq (mkApp state.values output) reflected.value)
      let proof ← mkAppM ``Reflection.fromDenotation
        #[state.denotation, output, reflected.value, he, reflected.proof]
      let correct ← mkLambdaFVars #[bits] proof
      trace[lynth.finite] "denotation assembled"
      return {
        layout := layout
        circuit := state.circuit
        size := state.size
        output := output
        correct := correct
        initial := initial.circuit
        steps := state.steps }

private def reified (shape : Lynth.Witness.WitShape) (tr : Translation) : MetaM Expr := do
  let hdecode ← withLocalDeclD `bits (← mkArrow (finTy tr.layout.width) boolTy) fun bits => do
    let value ← mkAppM ``Codec.decode #[tr.layout.codec, bits]
    mkLambdaFVars #[bits] (← mkEqRefl value)
  mkAppOptM ``Reified.ofTotal #[some shape.dom, some shape.pred,
    some tr.layout.codec, some tr.layout.decode, some hdecode,
    some (mkNatLit tr.size), some tr.circuit, some tr.output, some tr.correct]

private unsafe def evalCnfUnsafe (e : Expr) : MetaM Lynth.Sat.CNF :=
  evalExpr Lynth.Sat.CNF (mkConst ``Lynth.Sat.CNF) e

@[implemented_by evalCnfUnsafe] private opaque evalCnf (e : Expr) : MetaM Lynth.Sat.CNF

private partial def modelTree (values : Array (Option Bool)) (index : Expr)
    (start stop : Nat) : MetaM Expr := do
  if stop ≤ start + 1 then return toExpr (values[start]?.getD none)
  let middle := (start + stop) / 2
  let left ← modelTree values index start middle
  let right ← modelTree values index middle stop
  let test ← mkAppM ``LT.lt #[index, mkNatLit middle]
  mkAppM ``ite #[test, left, right]

/-- Quote a model as a balanced function table. The shared `checkSat_ofFn`
lemma handles Array/list compatibility once for all generated gate checks. -/
private def quoteModel (model : Lynth.Sat.Assignment) : MetaM (Expr × Expr) := do
  let values ← withLocalDeclD `i (finTy model.length) fun i => do
    let body ← modelTree model.toArray (← mkAppM ``Fin.val #[i]) 0 model.length
    mkLambdaFVars #[i] body
  let name ← mkAuxDeclName `_lynth_finite_model
  let values ← mkAuxDefinitionFor name values
  return (values, ← mkAppM ``List.ofFn #[values])

private def certifyLocal (cnf values : Expr) : MetaM Expr := do
  let bridge ← mkAppM ``checkSat_ofFn #[cnf, values]
  let some (_, _, reduced) := (← inferType bridge).eq?
    | throwError "finite: model compatibility bridge"
  let proof ← mkDecideProof (← mkEq reduced (mkConst ``Bool.true))
  mkAppM ``Eq.trans #[bridge, proof]

private def certifyModel (tr : Translation) (values model : Expr) : MetaM Expr := do
  let initial ← mkAppM ``Circuit.encode #[tr.initial]
  let type ← mkEq (← mkAppM ``Lynth.Sat.checkSat #[initial, model]) (mkConst ``Bool.true)
  let mut previous ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) type
  for step in tr.steps do
    let encoded ← mkAppM ``Node.encode #[step.node]
    let localProof ← certifyLocal encoded values
    let proof ← mkAppM ``Circuit.check_push #[step.before, step.node, model, previous, localProof]
    let encoded ← mkAppM ``Circuit.encode #[step.after]
    let type ← mkEq (← mkAppM ``Lynth.Sat.checkSat #[encoded, model]) (mkConst ``Bool.true)
    let proof ← mkExpectedTypeHint proof type
    previous ← mkAuxTheorem type proof (zetaDelta := true) (kind? := `lynth_finite_check)
  let literal ← mkAppM ``wireLit #[← mkAppM ``Fin.val #[tr.output], mkConst ``Bool.true]
  let clause ← mkListLit (mkConst ``Lynth.Sat.Lit) [literal]
  let cnf ← mkListLit (mkConst ``Lynth.Sat.Clause) [clause]
  let asserted ← certifyLocal cnf values
  mkAppM ``Circuit.check_assert #[tr.circuit, tr.output, model, previous, asserted]

/-- Run only after the established synthesis paths have yielded. The new
path never changes their generated proofs or treats unsupported terms as atoms. -/
def run : TacticM ProcedureOutcome := do
  let snapshot ← saveState
  try
    let goal ← whnf (← getMainTarget)
    if goal.isAppOfArity ``PSum 2 then
      let some shape ← Lynth.Witness.classify goal.getAppArgs[0]!
        | throwError "finite: answer has no witness branch"
      let tr ← translate shape
      let r ← reified shape tr
      let family ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] r
      let outputFamily ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] shape.dom
      let predicateFamily ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] shape.pred
      let compiler ← mkAppOptM ``Reified.compiled
        #[some (mkConst ``Unit), some outputFamily, some predicateFamily, some family]
      let answer ← mkAppM ``Compiled.answer
        #[compiler, mkNatLit Lynth.FinSearch.Detect.solveFuel, mkNatLit 100, mkConst ``Unit.unit]
      unless ← isDefEq (← inferType answer) goal do throwError "finite: answer presentation"
      (← getMainGoal).assign answer
      return .success
    let some shape ← Lynth.Witness.classify goal | throwError "finite: no synthesis goal"
    let tr ← translate shape
    let cnfExpr ← mkAppM ``Circuit.assertCNF #[tr.circuit, tr.output]
    let cnf ← evalCnf cnfExpr
    trace[lynth.finite] "encoded {cnf.length} clauses"
    let some (.sat model) := (Lynth.Sat.Cdcl.cdclSolve cnf
      Lynth.FinSearch.Detect.solveFuel).result | throwError "finite: no SAT witness"
    let (values, modelExpr) ← quoteModel model
    trace[lynth.finite] "model quoted"
    let certificate ← certifyModel tr values modelExpr
    trace[lynth.finite] "model certified"
    let htrue ← mkAppM ``Circuit.assert_sound #[tr.circuit, tr.output, modelExpr, certificate]
    let bits ← withLocalDeclD `i (finTy tr.layout.width) fun i => do
      mkLambdaFVars #[i] (← mkAppM ``readWire #[modelExpr, ← mkAppM ``Fin.val #[i]])
    let value := mkApp tr.layout.decode bits
    let side ← mkAppM ``Iff.mp #[mkApp tr.correct bits, htrue]
    let answer ← shape.mkVal value side
    (← getMainGoal).assign answer
    return .success
  catch ex =>
    withOptions (fun options => options.set `pp.maxDepth (8 : Nat)) do
      trace[lynth.finite] "{ex.toMessageData}"
    restoreState snapshot
    return .failure []

end Lynth.Finite.Procedure
