module

import Lean
meta import Lean.Meta.CasesInfo
public meta import Lean.Expr

/-! Proof-producing staging of nonrecursive metadata eliminators. Constructor
fields remain symbolic parameters; whole values are never enumerated. -/

meta section

namespace Lynth.Finite.CaseMeta

open Lean Meta

initialize registerTraceClass `lynth.cases

private def traceCase (event : String) (source : Expr) : MetaM Unit := do
  if ← isTracingEnabledFor `lynth.cases then
    IO.eprintln s!"[case.phase] {event} hash={hash source} head={source.getAppFn.constName?.getD .anonymous}"

structure Result where
  value : Expr
  proof : Expr
  deriving Inhabited

structure Discriminant where
  source : Expr
  value : Expr
  primary : Option FVarId := none

private structure Branch where
  name : Name
  fields : Array Expr
  proof : Expr

/-- Keep unresolved eliminators intact for case staging. Forcing a projection
through a dependent matcher can enter the kernel reducer with an open motive. -/
private def constructor? (source : Expr) : MetaM (Option Expr) := do
  let reduced ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred source fun value => do
      if ← isConstructorApp value then return false
      if value.isAppOf ``ite || value.isAppOf ``dite || value.isAppOf ``cond then return false
      if let some name := value.getAppFn.constName? then
        if (← getMatcherInfo? name).isSome || isCasesOnLike (← getEnv) name then return false
        if (← getEnv).find? name matches some (.recInfo _) then return false
      return true
  if ← isConstructorApp reduced then return some reduced
  return none

private def constructorMatch? (source : Expr) : MetaM (Option Expr) := do
  if source.hasLooseBVars then return none
  let .const name levels := source.getAppFn | return none
  let some matcher ← getMatcherInfo? name | return none
  let args := source.getAppArgs
  let prefixSize := matcher.numParams + 1 + matcher.numDiscrs
  if args.size < prefixSize + matcher.numAlts then return none
  let mut known := false
  for i in [:matcher.numDiscrs] do
    if (← constructor? args[matcher.numParams + 1 + i]!).isSome then known := true
  unless known do return none
  let information ← getConstInfo name
  let expanded := (← instantiateValueLevelParams information levels).betaRev source.getAppRevArgs
  let reduced ← withOptions (fun options => smartUnfolding.set options false) do
    whnfCore expanded
  if reduced == source then return none
  return some reduced

private def projection? (e : Expr) : MetaM (Option Expr) := do
  match e with
  | .proj name index value =>
    let some value ← constructor? value | return none
    reduceProj? (.proj name index value)
  | _ =>
    let some name := e.getAppFn.constName? | return none
    let some info ← getProjectionFnInfo? name | return none
    let args := e.getAppArgs
    if args.size ≤ info.numParams then return none
    if let some major ← constructor? args[info.numParams]! then
      if let some value ← project? major info.i then
        return some (mkAppN value (args.extract (info.numParams + 1) args.size))
    -- Infer phantom parameters from the actual structure's type. A projection
    -- may otherwise retain discarded payloads in definitionally equal bounds.
    let arguments := Array.replicate info.numParams none ++
      (args.extract info.numParams args.size).map some
    return some (← mkAppOptM name arguments)

@[noinline] private partial def cleanup (source : Expr) (primary : FVarId)
    (rewriteProof : Expr → MetaM Expr) : MetaM Expr :=
  Meta.transform source (pre := fun e => do
    if !e.containsFVar primary then return .done e
    if !e.hasLooseBVars then
      if ← isProof e then return .done (← rewriteProof e)
    return .continue) (post := fun e => do
    if !e.containsFVar primary then return .done e
    let reduced? ← projection? e
    if let some reduced := reduced? then
      if reduced != e then
        if !reduced.containsFVar primary then return .done reduced
        -- Preserve the finite scalar primitive when its payload is genuinely
        -- symbolic. Its arithmetic interpreter owns the typed width bound.
        if e.isAppOf ``Fin.val then return .done e
        let cleaned ← cleanup reduced primary rewriteProof
        if !cleaned.containsFVar primary then return .done cleaned
    return .done e)

private def dataDependency (source : Expr) (primary : FVarId) : MetaM Bool := do
  let (_, dependent) ← (Meta.transform source (pre := fun e => do
    if !e.containsFVar primary then return .done e
    if ← isProof e then return .done e
    if e == mkFVar primary then
      set true
      return .done e
    return .continue) : StateRefT Bool MetaM Expr).run false
  return dependent

private def proofWithoutPrimary? (proof : Expr) (primary : FVarId) : MetaM (Option Expr) := do
  let expected ← inferType proof
  let cleaned ← cleanup expected primary pure
  -- Do not normalize genuinely input-dependent propositions in a speculative
  -- equality check: a large filtered set can hide arbitrary recursive work.
  if ← dataDependency cleaned primary then return none
  let .forallE name domain codomain info ← whnf (← inferType (mkFVar primary)) | return none
  unless codomain.isConstOf ``Bool do return none
  let fixed := mkLambda name info domain (mkConst ``Bool.false)
  let replacement := proof.replaceFVar (mkFVar primary) fixed
  let checkpoint ← Meta.saveState
  try
    unless ← isDefEq (← inferType replacement) expected do
      checkpoint.restore
      return none
    checkWithKernel replacement
    return some replacement
  catch _ =>
    checkpoint.restore
    return none

/-- Remove input occurrences in discarded fields and irrelevant proofs.
Keep genuinely symbolic projections intact, preserving primitive heads. -/
def discardUnused (source : Expr) (primary : FVarId) : MetaM Expr :=
  cleanup source primary fun proof => do return (← proofWithoutPrimary? proof primary).getD proof

private def admissible (value : Expr) (forbidden : Option FVarId) : MetaM Bool := do
  if value.hasLooseBVars then return false
  if ← isProof value then return false
  if forbidden.any value.containsFVar then return false
  let type ← whnf (← inferType value)
  let some name := type.getAppFn.constName? | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  if info.isRec || info.numIndices != 0 then return false
  if ← isConstructorApp (← whnf value) then return false
  return true

private def consider (source value : Expr) (forbidden : Option FVarId) : MetaM (Option Discriminant) := do
  let cleaned ← match forbidden with
    | some primary => discardUnused value primary
    | none => pure value
  unless ← admissible cleaned forbidden do return none
  let source := source.replace fun e => if e == value then some cleaned else none
  return some ⟨source, cleaned, forbidden⟩

/-- Reduce constructor eliminations revealed by a staged branch. In particular,
`dite` must reduce inside a match discriminant; ordinary weak-head reduction
deliberately leaves some such nested decisions untouched. -/
private def reduceKnown (source : Expr) : MetaM Expr :=
  Meta.transform source (pre := fun e => do
    if ← isProof e then return .done e
    return .continue) (post := fun e => do
    if e.isAppOfArity ``dite 5 then
      let args := e.getAppArgs
      let decision ← whnf args[2]!
      if decision.isAppOfArity ``Decidable.isTrue 2 then
        return .visit (mkApp args[3]! decision.appArg!)
      if decision.isAppOfArity ``Decidable.isFalse 2 then
        return .visit (mkApp args[4]! decision.appArg!)
    if let some reduced ← constructorMatch? e then return .visit reduced
    let reduced ← whnfCore e
    if reduced != e then return .visit reduced
    return .done e)

private partial def falseOfEmpty? (source : Expr) : MetaM (Option Expr) := do
  if source.hasLooseBVars then return none
  let type ← whnf (← inferType source)
  if type.isConstOf ``False then return some source
  if let some bound := type.app1? ``Fin then
    if (← getNatValue? (← whnf bound)) == some 0 then
      return some (← mkAppOptM ``Fin.elim0 #[some (mkConst ``False), some source])
  if ← isProof source then return none
  match source with
  | .app function argument =>
    if let some proof ← falseOfEmpty? argument then return some proof
    falseOfEmpty? function
  | .mdata _ body => falseOfEmpty? body
  | .proj _ _ value => falseOfEmpty? value
  | _ => return none

private def immediate (e : Expr) (forbidden : Option FVarId) : MetaM (Option Discriminant) := do
  let some name := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  if e.isAppOfArity ``dite 5 then
    if let some result ← consider e args[2]! forbidden then return some result
  if let some matcher ← getMatcherInfo? name then
    for i in [:matcher.numDiscrs] do
      let position := matcher.numParams + 1 + i
      if position < args.size then
        if let some result ← consider e args[position]! forbidden then return some result
  if let some info ← getCasesInfo? name then
    if info.discrPos < args.size then
      if let some result ← consider e args[info.discrPos]! forbidden then return some result
  if let some (.recInfo info) := (← getEnv).find? name then
    if info.getMajorIdx < args.size then
      if let some result ← consider e args[info.getMajorIdx]! forbidden then return some result
  return none

partial def find? (source : Expr) (forbidden : Option FVarId := none)
    (openHelpers : Bool := false) : MetaM (Option Discriminant) := do
  let rec expose (e : Expr) : MetaM Expr := do
    let reduced ← withOptions (fun options => smartUnfolding.set options false) do
      whnfHeadPred e fun value => do
        if value.isAppOfArity ``dite 5 then return false
        if let some name := value.getAppFn.constName? then
          if (← getMatcherInfo? name).isSome || isCasesOnLike (← getEnv) name then return false
        return true
    if let some opened ← constructorMatch? reduced then return ← expose opened
    return reduced
  let rec visit (e : Expr) : MetaM (Option Discriminant) := do
    if !e.hasLooseBVars then
      if ← isProof e then return none
    let projection ← match e with
      | .proj .. => pure true
      | _ => match e.getAppFn.constName? with
        | some name => do
          let information ← getProjectionFnInfo? name
          pure information.isSome
        | none => pure false
    let reduced ← if e.hasLooseBVars || (!projection && !openHelpers) then pure e else expose e
    if let some result ← immediate reduced forbidden then return some result
    if let some (_, left, right) := reduced.eq? then
      if let some result ← consider reduced left forbidden then return some result
      if let some result ← consider reduced right forbidden then return some result
    let children (current : Expr) : MetaM (Option Discriminant) := do
      match current with
      | .app fn arg =>
        if let some result ← visit arg then return some { result with source := mkApp fn result.source }
        if let some result ← visit fn then return some { result with source := mkApp result.source arg }
        return none
      | .forallE name domain body info =>
        if let some result ← visit domain then
          return some { result with source := .forallE name result.source body info }
        if let some result ← visit body then
          return some { result with source := .forallE name domain result.source info }
        return none
      | .lam name domain body info =>
        if let some result ← visit domain then return some { result with source := .lam name result.source body info }
        if let some result ← visit body then return some { result with source := .lam name domain result.source info }
        return none
      | .mdata data body =>
        if let some result ← visit body then return some { result with source := .mdata data result.source }
        return none
      | .proj name index value =>
        if let some result ← visit value then return some { result with source := .proj name index result.source }
        return none
      | .letE name type value body nondependent =>
        if let some result ← visit value then
          return some { result with source := .letE name type result.source body nondependent }
        if let some result ← visit body then
          return some { result with source := .letE name type value result.source nondependent }
        return none
      | _ => return none
    if let some result ← children reduced then return some result
    if reduced != e then children e else return none
  let reduced ← expose source
  if let some result ← visit reduced then return some result
  if reduced != source then
    if let some result ← visit source then return some result
  return none

/-- Build data and its semantic proof in separate case trees. The data tree
has a constant result type, so proof dependencies cannot leak into the encoder. -/
@[noinline] def translate {σ : Type} (source : Expr) (discriminant : Discriminant)
    (target : Expr) (specification : Expr → Expr → MetaM Expr)
    (recurse : Expr → StateRefT σ MetaM Result) : StateRefT σ MetaM Result := do
  traceCase "translate.begin" source
  let domain ← inferType discriminant.value
  let context ← withLocalDeclD `metadata domain fun value => do
    -- The same discriminator can occur with definitionally equal structure
    -- projections in its arguments. Abstract every equivalent occurrence so
    -- that constructor reduction also reaches those enclosing eliminators.
    let body ← kabstract discriminant.source discriminant.value
    let body := body.instantiate1 value
    mkLambdaFVars #[value] body
  checkWithKernel context
  traceCase "context.checked" source
  let (program, branches) ← withLocalDeclD `metadata domain fun value => do
    let hole ← mkFreshExprMVar target
    let mut branches := #[]
    for branch in (← hole.mvarId!.cases value.fvarId!) do
      let stored ← branch.mvarId.withContext do
        let some name := branch.ctorName | throwError "case translation: constructor missing"
        let source ← reduceKnown (← instantiateMVars (branch.subst.apply (mkApp context value)))
        let source ← match discriminant.primary with
          | some primary => discardUnused source primary
          | none => pure source
        let result ← if let some contradiction ← falseOfEmpty? source then do
          let value ← mkAppOptM ``False.elim #[some target, some contradiction]
          let proof ← mkAppOptM ``False.elim
            #[some (← specification source value), some contradiction]
          pure ⟨value, proof⟩
        else recurse source
        traceCase "branch.reified" source
        branch.mvarId.assign result.value
        return Branch.mk name branch.fields result.proof
      branches := branches.push stored
    return (← mkLambdaFVars #[value] (← instantiateMVars hole), branches)
  let name ← mkAuxDeclName `_lynth_case
  let program ← mkAuxDefinitionFor name program (zetaDelta := true)
  traceCase "program.closed" source
  let proof ← withLocalDeclD `metadata domain fun value => do
    let expected ← specification (mkApp context value) (mkApp program value)
    let hole ← mkFreshExprMVar expected
    for branch in (← hole.mvarId!.cases value.fvarId!) do
      branch.mvarId.withContext do
        let some name := branch.ctorName | throwError "case translation: constructor missing"
        let some stored := branches.find? (·.name == name)
          | throwError "case translation: inconsistent constructor cases"
        let mut originals := #[]
        let mut replacements := #[]
        for i in [:stored.fields.size] do
          if stored.fields[i]!.isFVar then
            originals := originals.push stored.fields[i]!
            replacements := replacements.push (← instantiateMVars branch.fields[i]!)
        let result := stored.proof.replaceFVars originals replacements
        traceCase "proof.expected.begin" source
        let result ← mkExpectedTypeHint result (← branch.mvarId.getType)
        traceCase "proof.expected.end" source
        checkWithKernel result
        branch.mvarId.assign result
    mkLambdaFVars #[value] (← instantiateMVars hole)
  let value := mkApp program discriminant.value
  let proof := mkApp proof discriminant.value
  traceCase "result.expected.begin" source
  let proof ← mkExpectedTypeHint proof (← specification source value)
  checkWithKernel proof
  traceCase "translate.end" source
  return ⟨value, proof⟩

end Lynth.Finite.CaseMeta
