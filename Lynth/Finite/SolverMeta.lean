module

import Lean
import all Lynth.Finite.CaseMeta
meta import all Lynth.Finite.CaseMeta

/-! Infer candidate output relations from logical specifications. Formula
structure and binder types determine the candidates; user declaration and
field names are irrelevant. Each candidate must later discharge the entire
original specification using the compiled solver's certified contracts. -/

meta section

namespace Lynth.Finite.SolverMeta

open Lean Meta

private def contracts (domain relation solver : Expr) : MetaM (Array Expr) := do
  forallTelescopeReducing domain fun inputs result => do
    let some output := result.app1? ``Option | throwError "solver interface: Option result expected"
    let predicate := mkAppN relation inputs
    let call := mkAppN solver inputs
    let existsValid ← mkAppM ``Exists #[predicate]
    let absent ← mkAppM ``Not #[existsValid]
    let isNone ← mkEq call (← mkAppOptM ``Option.none #[some output])
    let (sound, existsSome, existsValidSome) ← withLocalDeclD `output output fun value => do
      let isSome ← mkEq call (← mkAppM ``Option.some #[value])
      let sound ← mkForallFVars #[value] (← mkArrow isSome (mkApp predicate value))
      let somePredicate ← mkLambdaFVars #[value] isSome
      let validSome ← mkLambdaFVars #[value] (← mkAppM ``And #[isSome, mkApp predicate value])
      return (sound, ← mkAppM ``Exists #[somePredicate], ← mkAppM ``Exists #[validSome])
    let complete ← mkArrow existsValid existsSome
    let noneIff ← mkAppM ``Iff #[isNone, absent]
    let cases ← mkAppM ``Option.elim #[call, absent, predicate]
    let classified ← mkAppM ``Or #[existsValidSome, ← mkAppM ``And #[isNone, absent]]
    #[sound, complete, noneIff, cases, classified].mapM (mkForallFVars inputs)

private def normalizedProof? (target : Expr) (facts : Array Expr) : MetaM (Option Expr) := do
  let mut theorems : SimpTheorems := {}
  for name in [``and_assoc, ``and_left_comm, ``and_comm,
      ``or_assoc, ``or_left_comm, ``or_comm, ``eq_comm, ``Prod.exists, ``Prod.forall] do
    theorems ← theorems.addConst name
  let context ← Simp.mkContext
    { zetaDelta := true, implicitDefEqProofs := false } #[theorems] {}
  let (wanted, _) ← Meta.simp (← whnf target) context
  for fact in facts do
    let (given, _) ← Meta.simp (← whnf (← inferType fact)) context
    let checkpoint ← Meta.saveState
    if ← isDefEq wanted.expr given.expr then
      let proof ← mkAppM ``Eq.mp #[← given.getProof, fact]
      let proof ← mkAppM ``Eq.mpr #[← wanted.getProof, proof]
      let proof ← mkExpectedTypeHint proof target
      checkWithKernel proof
      return some proof
    checkpoint.restore
  return none

private def normalizeProducts (source : Expr) : MetaM Simp.Result := do
  let mut theorems : SimpTheorems := {}
  for name in [``Prod.exists, ``Prod.forall] do
    theorems ← theorems.addConst name
  let context ← Simp.mkContext
    { zetaDelta := true, implicitDefEqProofs := false } #[theorems] {}
  return (← Meta.simp (← whnf source) context).1

private def caseRelation? (domain predicate : Expr) : MetaM (Option Expr) := do
  withLocalDeclD `solver domain fun solver => do
    forallTelescopeReducing domain fun inputs result => do
      let some output := result.app1? ``Option | return none
      let mut source := mkApp predicate solver
      for input in inputs do
        let .forallE _ type body _ ← whnf source | return none
        unless ← isDefEq type (← inferType input) do return none
        source := body.instantiate1 input
      source ← whnf source
      let call := mkAppN solver inputs
      let some name := source.getAppFn.constName? | return none
      let environment ← getEnv
      let elimination := isCasesOnLike environment name ||
        (← getMatcherInfo? name).isSome ||
        (environment.find? name matches some (.recInfo _))
      unless elimination do return none
      withLocalDeclD `output output fun value => do
        let present ← mkAppM ``Option.some #[value]
        let source := source.replace fun expression =>
          if expression == call then some present else none
        let source ← whnf source
        if source.containsFVar solver.fvarId! || source.hasExprMVar then return none
        unless ← isProp source do return none
        return some (← mkLambdaFVars (inputs.push value) source)

private partial def formulaEquality (expected original : Expr) : MetaM Expr := do
  if ← isDefEq expected original then return ← mkEqRefl expected
  let left ← whnf expected
  let right ← whnf original
  if let .forallE name type body info := left then
    if let .forallE _ otherType otherBody _ := right then
      if ← isDefEq type otherType then
        return ← withLocalDecl name info type fun value => do
          let equality ← formulaEquality (body.instantiate1 value) (otherBody.instantiate1 value)
          let functions ← mkAppM ``funext #[← mkLambdaFVars #[value] equality]
          let context ← withLocalDeclD `predicate (← mkArrow type (mkSort .zero)) fun predicate => do
            mkLambdaFVars #[predicate] (← mkForallFVars #[value] (mkApp predicate value))
          mkAppM ``congrArg #[context, functions]
  let source ← mkAppM ``Prod.mk #[left, right]
  let specification (source _ : Expr) : MetaM Expr := do
    mkEq (← mkAppM ``Prod.fst #[source]) (← mkAppM ``Prod.snd #[source])
  let some discriminant ← CaseMeta.find? source
    | throwError "solver interface: formulas have no compositional equivalence"
  let (result, _) ← (CaseMeta.translate source discriminant (mkConst ``Unit) specification
    (fun branch => do
      let first ← mkAppM ``Prod.fst #[branch]
      let second ← mkAppM ``Prod.snd #[branch]
      let wanted ← normalizeProducts first
      let actual ← normalizeProducts second
      let equality ← formulaEquality wanted.expr actual.expr
      let equality ← mkAppM ``Eq.trans #[← wanted.getProof,
        ← mkAppM ``Eq.trans #[equality, ← mkAppM ``Eq.symm #[← actual.getProof]]]
      return ⟨mkConst ``Unit.unit, equality⟩)).run ()
  let proof ← mkExpectedTypeHint result.proof (← mkEq expected original)
  checkWithKernel proof
  return proof

private partial def relations (domain predicate : Expr) : MetaM (Array Expr) := do
  forallTelescopeReducing domain fun inputs result => do
    let some output := result.app1? ``Option | return #[]
    withLocalDeclD `solver domain fun solver => do
      let record (body value : Expr) (locals : Array Expr) : MetaM (Array Expr) := do
        if body.containsFVar solver.fvarId! || body.hasExprMVar then return #[]
        if locals.any (fun entry => entry != value && body.containsFVar entry.fvarId!) then
          return #[]
        unless ← isProp body do return #[]
        return #[← mkLambdaFVars (inputs.push value) body]
      let rec visit (source : Expr) (position : Nat) (value? : Option Expr)
          (locals : Array Expr) (ancestors : List Expr) : MetaM (Array Expr) := do
        if ancestors.contains source then return #[]
        let ancestors := source :: ancestors
        let mut found := #[]
        if let some value := value? then
          if source.containsFVar value.fvarId! then
            found := found ++ (← record source value locals)
        if !source.containsFVar solver.fvarId! && !found.isEmpty then
          unless source.isForall || [``And, ``Or, ``Not, ``Iff, ``Exists].any source.isAppOf do
            return found
        let source ← withOptions (fun options => smartUnfolding.set options false) do
          whnfHeadPred source fun expression => pure
            (!([``And, ``Or, ``Not, ``Iff, ``Exists].any expression.isAppOf))
        if let .forallE name type body info := source then
          if position < inputs.size then
            let checkpoint ← Meta.saveState
            if ← isDefEq type (← inferType inputs[position]!) then
              return found ++ (← visit (body.instantiate1 inputs[position]!)
                (position + 1) value? locals ancestors)
            checkpoint.restore
          return ← withLocalDecl name info type fun value => do
            let checkpoint ← Meta.saveState
            let isOutput ← isDefEq type output
            unless isOutput do checkpoint.restore
            let next := if isOutput then some value else value?
            return found ++ (← visit (body.instantiate1 value) position next
              (locals.push value) ancestors)
        if let some (type, body) := source.app2? ``Exists then
          return ← withLocalDeclD `output type fun value => do
            let checkpoint ← Meta.saveState
            let isOutput ← isDefEq type output
            unless isOutput do checkpoint.restore
            let body := mkApp body value |>.headBeta
            let current ← if isOutput then pure (found ++ (← record body value (locals.push value)))
              else pure found
            return current ++ (← visit body position (if isOutput then some value else value?)
              (locals.push value) ancestors)
        if [``And, ``Or, ``Iff, ``Not].any source.isAppOf then
          for argument in source.getAppArgs do
            found := found ++ (← visit argument position value? locals ancestors)
          return found
        if source.containsFVar solver.fvarId! then
          if let some name := source.getAppFn.constName? then
            if let some (.inductInfo info) := (← getEnv).find? name then
              for constructor in info.ctors do
                let information ← getConstInfoCtor constructor
                let term ← mkConstWithFreshMVarLevels constructor
                let term := mkAppN term (source.getAppArgs.extract 0 information.numParams)
                let fields ← forallTelescopeReducing (← inferType term) fun fields _ => do
                  let mut collected := #[]
                  for field in fields do
                    collected := collected ++ (← visit (← inferType field) position value?
                      (locals ++ fields) ancestors)
                  return collected
                found := found ++ fields
        return found
      let found ← visit (mkApp predicate solver) 0 none #[] []
      return found.foldl (fun unique relation =>
        if unique.contains relation then unique else unique.push relation) #[]

end Lynth.Finite.SolverMeta
