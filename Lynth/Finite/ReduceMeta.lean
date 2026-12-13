module

import Lean
import Lynth.Finite.CNFReduction
import Lynth.Finite.BitblastReduction
import Lynth.Finite.Reduction
import Std.Data.DHashMap.Lemmas
import Std.Data.HashMap.Lemmas

/-! Proof-producing reduction of closed compiler computations. Fixed-point
equations are used explicitly; opaque termination proofs are never evaluated. -/

meta section

namespace Lynth.Finite.ReduceMeta

open Lean Meta

initialize registerTraceClass `lynth.reduce

private def attemptTyped {α : Type} (action : MetaM (Option α)) : MetaM (Option α) := do
  let checkpoint ← Meta.saveState
  let result ← try action catch _ => pure none
  if result.isNone then checkpoint.restore
  return result

private def resultProof (source : Expr) (result : Simp.Result) : MetaM Expr := do
  mkExpectedTypeHint (← result.getProof) (← mkEq source result.expr)

private def evaluateVectorRead : Simp.Simproc := fun source => do
  unless source.isAppOfArity ``Std.Sat.AIG.RefVec.get 8 do return .continue none
  let args := source.getAppArgs
  let vector := args[5]!.consumeMData
  -- Use the primitive's actual arguments. Speculative definitional matching
  -- against other vector producers can unfold their well-founded loops.
  let proof ← if vector.isAppOfArity
      ``Std.Tactic.BVDecide.BVExpr.bitblast.blastConst 6 then
    pure <| mkAppN (mkConst ``BitblastReduction.constant_get)
      #[args[0]!, args[4]!, args[1]!, args[2]!, args[3]!,
        vector.getAppArgs.back!, args[6]!, args[7]!]
  else if vector.isAppOfArity ``Std.Sat.AIG.RefVec.cast 8 then
    let castArgs := vector.getAppArgs
    pure <| mkAppN (mkConst ``Std.Sat.AIG.RefVec.get_cast)
      (castArgs.extract 0 7 ++ #[args[6]!, args[7]!, castArgs[7]!])
  else if vector.isAppOfArity ``Std.Sat.AIG.RefVec.push 7 then
    pure <| mkAppN (mkConst ``BitblastReduction.push_get)
      (vector.getAppArgs ++ #[args[6]!, args[7]!])
  else if vector.isAppOfArity ``Std.Sat.AIG.RefVec.append 8 then
    pure <| mkAppN (mkConst ``Std.Sat.AIG.RefVec.get_append)
      (vector.getAppArgs ++ #[args[6]!, args[7]!])
  else return .continue none
  let some (_, _, result) := (← inferType proof).eq? | return .continue none
  trace[lynth.reduce] "read a bit through its checked vector-primitive accessor"
  return .visit { expr := result, proof? := some proof }

private def evaluateArrayElement (active : IO.Ref ExprSet) : Simp.Simproc := fun source => do
  unless source.isAppOfArity ``GetElem.getElem 8 do return .continue none
  if source.hasFVar || source.hasLooseBVars then return .continue none
  let args := source.getAppArgs
  unless args[0]!.isAppOfArity ``Array 1 && args[1]!.isConstOf ``Nat do
    return .continue none
  let query ← mkAppM ``GetElem?.getElem? #[args[5]!, args[6]!]
  if (← active.get).contains query then return .continue none
  active.modify (·.insert query)
  let observed ← try Simp.simp query finally active.modify (·.erase query)
  let .ok result := Kernel.whnf (← getEnv) (← getLCtx) observed.expr
    | return .continue none
  unless result.isAppOfArity ``Option.some 2 do return .continue none
  let value := result.getAppArgs.back!
  if value == source then return .continue none
  let found ← mkExpectedTypeHint (← observed.getProof) (← mkEq query result)
  let proof ← mkAppM ``Reduction.array_get_of_lookup
    #[args[5]!, args[6]!, args[7]!, value, found]
  trace[lynth.reduce] "evaluated a bounded array read through checked lookup"
  return .visit { expr := value, proof? := some proof }

private def evaluateBitblast : Simp.Simproc := fun value => do
  if value.hasFVar || value.hasLooseBVars then return .continue none
  let theoremName? :=
    if value.isAppOfArity ``Std.Tactic.BVDecide.BVExpr.bitblast 3 then
      some ``BitblastReduction.bitblast_eq
    else if value.isAppOfArity ``Std.Tactic.BVDecide.BVExpr.bitblast.goCache 4 then
      some ``BitblastReduction.cache_eq
    else if value.isAppOfArity ``Std.Tactic.BVDecide.BVExpr.bitblast.go 4 then
      some ``BitblastReduction.expr_eq
    else none
  let some theoremName := theoremName? | return .continue none
  let proof := mkAppN (mkConst theoremName) value.getAppArgs
  let some (_, _, result) := (← inferType proof).eq? | return .continue none
  trace[lynth.reduce] "applying the complete bitvector compiler equation"
  return .visit { expr := result, proof? := some proof }

private def observeCNFState : Simp.Simproc := fun source => do
  unless source.isAppOfArity ``CNFReduction.State.cnf 2 do return .continue none
  let state := source.getAppArgs[1]!.consumeMData
  let equation? :=
    if state.isAppOfArity ``CNFReduction.State.empty 1 then
      some ``CNFReduction.state_empty_cnf
    else if state.isAppOfArity ``CNFReduction.State.addFalse 4 then
      some ``CNFReduction.state_addFalse_cnf
    else if state.isAppOfArity ``CNFReduction.State.addAtom 5 then
      some ``CNFReduction.state_addAtom_cnf
    else if state.isAppOfArity ``CNFReduction.State.addGate 8 then
      some ``CNFReduction.state_addGate_cnf
    else none
  let some equation := equation? | return .continue none
  let proof := mkAppN (mkConst equation) state.getAppArgs
  let some (_, _, result) := (← inferType proof).eq? | return .continue none
  trace[lynth.reduce] "observed a CNF state through its checked primitive equation"
  return .visit { expr := result, proof? := some proof }

private def evaluateConstant : Simp.Simproc := fun source => do
  unless source.isAppOfArity ``Std.Sat.AIG.getConstant 5 do return .continue none
  let args := source.getAppArgs
  let aig := args[3]!
  let ref := args[4]!
  let gate ← mkAppM ``Std.Sat.AIG.Ref.gate #[ref]
  let index ← Simp.simp gate
  if let .ok value := Kernel.whnf (← getEnv) (← getLCtx) index.expr then
    if value.rawNatLit? == some 0 then
      let zero ← mkExpectedTypeHint (← index.getProof) (← mkEq gate (mkNatLit 0))
      let proof ← mkAppM ``CNFReduction.getConstant_zero #[aig, ref, zero]
      let some (_, _, result) := (← inferType proof).eq? | return .continue none
      return .visit { expr := result, proof? := some proof }
  let declaration ← mkAppM ``CNFReduction.referenceDeclaration #[aig, ref]
  let observed : Simp.Result ← do
    let declarations ← mkAppM ``Std.Sat.AIG.decls #[aig]
    let query ← mkAppM ``GetElem?.getElem? #[declarations, gate]
    let result ← Simp.simp query
    match Kernel.whnf (← getEnv) (← getLCtx) result.expr with
    | .ok value =>
      if value.isAppOfArity ``Option.some 2 then do
        let found ← mkExpectedTypeHint (← result.getProof) (← mkEq query value)
        let proof ← mkAppM ``Reduction.array_get_of_lookup
          #[declarations, gate, ← mkAppM ``Std.Sat.AIG.Ref.hgate #[ref],
            value.getAppArgs.back!, found]
        pure { expr := value.getAppArgs.back!, proof? := some proof }
      else Simp.simp declaration
    | .error _ => Simp.simp declaration
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) observed.expr
    | return .continue none
  let some raw ← unfoldDefinition? declaration (ignoreTransparency := true)
    | return .continue none
  let checked ← mkExpectedTypeHint (← observed.getProof) (← mkEq raw value)
  let proof ← if value.isAppOf ``Std.Sat.AIG.Decl.false then
      mkAppM ``CNFReduction.getConstant_false #[aig, ref, checked]
    else if value.isAppOf ``Std.Sat.AIG.Decl.atom then
      mkAppM ``CNFReduction.getConstant_atom #[aig, ref, value.getAppArgs.back!, checked]
    else if value.isAppOf ``Std.Sat.AIG.Decl.gate then
      mkAppM ``CNFReduction.getConstant_gate
        #[aig, ref, value.getAppArgs[1]!, value.getAppArgs[2]!, checked]
    else return .continue none
  let some (_, _, result) := (← inferType proof).eq? | return .continue none
  trace[lynth.reduce] "evaluated an AIG constant query"
  return .visit { expr := result, proof? := some proof }

private def expandCNF : Simp.Simproc := fun source => do
  unless source.isAppOfArity ``CNFReduction.go 3 do return .continue none
  let args := source.getAppArgs
  let marker ← mkAppM ``CNFReduction.State.marked #[args[2]!, args[1]!]
  let marked ← Simp.simp marker
  let .ok flag := Kernel.whnf (← getEnv) (← getLCtx) marked.expr
    | return .continue none
  if flag.isConstOf ``Bool.true then
    let checked ← mkExpectedTypeHint (← marked.getProof) (← mkEq marker flag)
    let proof := mkAppN (mkConst ``CNFReduction.go_of_marked) (args.push checked)
    return .visit { expr := args[2]!, proof? := some proof }
  unless flag.isConstOf ``Bool.false do return .continue none
  let unmarked ← mkExpectedTypeHint (← marked.getProof) (← mkEq marker flag)
  let declaration ← mkAppM ``CNFReduction.declaration #[args[0]!, args[1]!]
  -- Observe the index independently: changing the whole Fin value would also
  -- change the dependent state type. The graph invariant handles index zero.
  let observed ← do
    let nodeValue ← mkAppM ``Fin.val #[args[1]!]
    let index ← Simp.simp nodeValue
    let lookup := do
      let query ← mkAppM ``CNFReduction.declarationAt #[args[0]!, nodeValue]
      let result ← Simp.simp query
      let .ok someValue := Kernel.whnf (← getEnv) (← getLCtx) result.expr
        | Simp.simp declaration
      unless someValue.isAppOfArity ``Option.some 2 do return ← Simp.simp declaration
      let value := someValue.getAppArgs.back!
      let found ← mkExpectedTypeHint (← result.getProof) (← mkEq query someValue)
      let proof ← mkAppM ``CNFReduction.declaration_of_lookup
        #[args[0]!, args[1]!, value, found]
      return { expr := value, proof? := some proof }
    if let .ok reduced := Kernel.whnf (← getEnv) (← getLCtx) index.expr then
      if reduced.rawNatLit? == some 0 then
        let zero ← mkExpectedTypeHint (← index.getProof) (← mkEq nodeValue (mkNatLit 0))
        let proof ← mkAppM ``CNFReduction.declaration_zero #[args[0]!, args[1]!, zero]
        let some (_, _, value) := (← inferType proof).eq? | Simp.simp declaration
        pure { expr := value, proof? := some proof }
      else lookup
    else lookup
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) observed.expr
    | return .continue none
  trace[lynth.reduce] "CNF declaration head: {value.getAppFn.constName?}"
  unless [``Std.Sat.AIG.Decl.false, ``Std.Sat.AIG.Decl.atom,
      ``Std.Sat.AIG.Decl.gate].any value.isAppOf do return .continue none
  let some raw ← unfoldDefinition? declaration (ignoreTransparency := true)
    | return .continue none
  let checked ← mkExpectedTypeHint (← observed.getProof) (← mkEq raw value)
  let proof := if value.isAppOf ``Std.Sat.AIG.Decl.false then
      mkAppN (mkConst ``CNFReduction.go_false) (args ++ #[unmarked, checked])
    else if value.isAppOf ``Std.Sat.AIG.Decl.atom then
      mkAppN (mkConst ``CNFReduction.go_atom)
        (args ++ #[value.getAppArgs.back!, unmarked, checked])
    else
      mkAppN (mkConst ``CNFReduction.go_gate)
        (args ++ #[value.getAppArgs[1]!, value.getAppArgs[2]!, unmarked, checked])
  let some (_, _, result) := (← inferType proof).eq? | return .continue none
  return .visit { expr := result, proof? := some proof }

private def unfoldClosed (defaults : Simp.Methods) : Simp.Simproc := fun value => do
  match ← defaults.post value with
  | .continue none => pure ()
  | result => return result
  if Simp.isOfNatNatLit value || Simp.isOfScientificLit value || Simp.isCharLit value then
    return .continue none
  if value.hasFVar || value.hasLooseBVars then return .continue none
  if (← whnf (← inferType value)).isForall then return .continue none
  if let .ok reduced := Kernel.whnf (← getEnv) (← getLCtx) value then
    if reduced != value then
      let constructor ← match reduced.getAppFn with
        | .lit .. => pure true
        | .const name _ =>
            pure (match (← getEnv).find? name with | some (.ctorInfo _) => true | _ => false)
        | _ => pure false
      -- Keep fixed-point applications intact when weak-head reduction gets
      -- stuck on their opaque accessibility proofs inside a constructor field.
      if constructor && (reduced.find? (·.isAppOf ``Acc.rec)).isNone then
        return .visit { expr := reduced }
  if value.isAppOf ``CNFReduction.go then return .continue none
  if value.isAppOf ``Reduction.back_transport then return .continue none
  if value.isAppOfArity ``WellFounded.fix 6 then
    let args := value.getAppArgs
    let proof ← mkAppM ``WellFounded.fix_eq #[args[3]!, args[4]!, args[5]!]
    let some (_, _, result) := (← inferType proof).eq? | return .continue none
    return .visit { expr := result, proof? := some proof }
  if value.isAppOfArity ``WellFounded.Nat.fix 5 then
    let args := value.getAppArgs
    let proof ← mkAppM ``WellFounded.Nat.fix_eq #[args[2]!, args[3]!, args[4]!]
    let some (_, _, result) := (← inferType proof).eq? | return .continue none
    return .visit { expr := result, proof? := some proof }
  let .const name _ := value.getAppFn | return .continue none
  let some (.defnInfo _) := (← getEnv).find? name | do
    if let some (.opaqueInfo _) := (← getEnv).find? name then
      trace[lynth.reduce] "opaque computation: {name}"
    return .continue none
  let unfolded ← withOptions (fun opts => smartUnfolding.set opts false) <|
    unfoldDefinition? value (ignoreTransparency := true)
  let result ← match unfolded with
    | some result => pure result
    | none =>
      unless (← getMatcherInfo? name).isSome do
        trace[lynth.reduce] "unavailable reduction: {name}"
        return .continue none
      deltaExpand value (· == name)
  if result == value then return .continue none
  return .visit { expr := result }

private def independentArguments (value : Expr) : Simp.SimpM (Option Simp.Result) := do
  let function := value.getAppFn
  let args := value.getAppArgs
  let info ← getFunInfo function
  let mut operands : Array Nat := #[]
  for i in [:args.size] do
    let some parameter := info.paramInfo[i]? | return none
    if parameter.isInstance then continue
    let argument := args[i]!
    if (← isType argument) || (← isProof argument) then continue
    if (← whnf (← inferType argument)).isForall then continue
    -- A dependent operand stays fixed. Later independent operands can still
    -- reduce in that fixed context, without transporting the earlier operand.
    if parameter.hasFwdDeps || info.resultDeps.contains i then continue
    operands := operands.push i
  for i in operands do
    let argument := args[i]!
    let reduced ← Simp.simp argument
    if reduced.expr == argument then continue
    let outputType ← inferType value
    let context ← withLocalDeclD `operand (← inferType argument) fun operand => do
      let body := mkAppN function (args.set! i operand)
      let context ← mkLambdaFVars #[operand] body
      mkExpectedTypeHint context (← mkArrow (← inferType argument) outputType)
    let proof ← mkCongrArg context (← resultProof argument reduced)
    trace[lynth.reduce] "normalized independent argument {i} of {function.constName?}"
    return some { expr := mkAppN function (args.set! i reduced.expr), proof? := some proof }
  return none

private partial def literalNatural (value : Expr) : Bool :=
  let value := value.consumeMData
  if value.isRawNatLit || Simp.isOfNatNatLit value then true
  else if value.isAppOfArity ``Nat.succ 1 then literalNatural value.getAppArgs[0]!
  else false

private def literalScalar (type value : Expr) : Bool :=
  let type := type.consumeMData
  let value := value.consumeMData
  if type.isConstOf ``Nat then literalNatural value
  else if type.isConstOf ``Bool then
    value.isConstOf ``Bool.false || value.isConstOf ``Bool.true
  else if type.isConstOf ``Int then
    if value.isAppOfArity ``Int.ofNat 1 || value.isAppOfArity ``Int.negSucc 1 then
      literalNatural value.getAppArgs.back!
    else false
  else false

private def groundOperand (type value : Expr) : MetaM Bool := do
  if literalScalar type value then return true
  let .ok reduced := Kernel.whnf (← getEnv) (← getLCtx) value | return false
  return literalScalar type reduced

private def groundComparison (proposition : Expr) : MetaM Bool := do
  let proposition := proposition.consumeMData
  if proposition.isTrue || proposition.isFalse then return true
  else if let some (type, left, right) := proposition.eq? then
    unless ← groundOperand type left do return false
    groundOperand type right
  else if proposition.isAppOfArity ``Nat.le 2 || proposition.isAppOfArity ``Nat.lt 2 then
    for argument in proposition.getAppArgs do
      unless ← groundOperand (mkConst ``Nat) argument do return false
    return true
  else return false

private def headShape (value : Expr) : String :=
  let rec visit (value : Expr) : Nat → String
    | 0 => "..."
    | depth + 1 => match value.getAppFn with
      | .const name _ => toString name
      | .proj name index receiver => s!"{name}.{index}({visit receiver depth})"
      | .mvar _ => "metavariable"
      | .fvar _ => "local variable"
      | .mdata _ inner => s!"annotation({visit inner depth})"
      | .letE .. => "let"
      | .lam .. => "lambda"
      | .lit .. => "literal"
      | _ => "other"
  visit value 5

private def proveGround (proposition : Expr) : MetaM Expr :=
  withLCtx {} #[] do
    let proof ← mkDecideProof proposition
    checkWithKernel proof
    instantiateMVars proof

private def recursorStep : Simp.Simproc := fun value => do
  let .const name _ := value.getAppFn | return .continue none
  let some (.recInfo info) := (← getEnv).find? name | return .continue none
  let position := info.numParams + info.numMotives + info.numMinors + info.numIndices
  let args := value.getAppArgs
  if h : position < args.size then
    let major := args[position].consumeMData
    let constructor ← match major.getAppFn with
      | .const constructorName _ =>
        pure (match (← getEnv).find? constructorName with
          | some (.ctorInfo _) => true
          | _ => false)
      | _ => pure false
    unless constructor || literalNatural major do return .continue none
    let reduced ← withConfig (fun config =>
      { config with
        proj := .yesWithDelta
        iota := true
        beta := true
        zeta := true }) <|
      withTransparency .default <| reduceRecMatcher? value
    let some reduced := reduced | return .continue none
    if reduced == value then return .continue none
    trace[lynth.reduce] "reduced constructor input of {name}"
    return .visit { expr := reduced }
  return .continue none

private def scalarDecision (value : Expr) : Simp.SimpM (Option Simp.Result) := do
  let some proposition := (← whnf (← inferType value)).app1? ``Decidable | return none
  let proposition ← instantiateMVars proposition
  if proposition.hasFVar || proposition.hasLooseBVars then return none
  let candidate := if let some (type, _, _) := proposition.eq? then
      [``Nat, ``Int, ``Bool].any type.isConstOf
    else if proposition.isAppOf ``Nat.le || proposition.isAppOf ``Nat.lt then true
    else if proposition.isAppOfArity ``LE.le 4 || proposition.isAppOfArity ``LT.lt 4 then
      proposition.getAppArgs[0]!.isConstOf ``Nat
    else false
  unless candidate do return none
  let arguments := proposition.getAppArgs
  if arguments.size < 2 then return none
  let leftIndex := arguments.size - 2
  let rightIndex := arguments.size - 1
  let left ← Simp.simp arguments[leftIndex]!
  let right ← Simp.simp arguments[rightIndex]!
  let relation ← withLocalDeclD `left (← inferType arguments[leftIndex]!) fun first => do
    withLocalDeclD `right (← inferType arguments[rightIndex]!) fun second => do
      let body := mkAppN proposition.getAppFn
        ((arguments.set! leftIndex first).set! rightIndex second)
      mkLambdaFVars #[first, second] body
  let functions ← mkCongrArg relation (← resultProof arguments[leftIndex]! left)
  let equality ← mkAppM ``congr #[functions, ← resultProof arguments[rightIndex]! right]
  let normalized ← instantiateMVars <| mkAppN proposition.getAppFn
    ((arguments.set! leftIndex left.expr).set! rightIndex right.expr)
  let normalized := match Kernel.whnf (← getEnv) (← getLCtx) normalized with
    | .ok reduced => reduced
    | .error _ => normalized
  unless ← groundComparison normalized do
    trace[lynth.reduce] "deferred scalar comparison: head={normalized.getAppFn.constName?}, \
      arguments={normalized.getAppArgs.map headShape}"
    return none
  let checkpoint ← Meta.saveState
  let positive ← try pure (some (← proveGround normalized)) catch _ =>
    checkpoint.restore
    pure none
  let decision ← if let some proof := positive then do
      mkAppM ``Decidable.isTrue #[← mkAppM ``Eq.mpr #[equality, proof]]
    else do
      let checkpoint ← Meta.saveState
      let negative ← try
        pure (some (← proveGround (← mkAppM ``Not #[normalized])))
      catch _ =>
        checkpoint.restore
        pure none
      let some negative := negative | return none
      let proof ← withLocalDeclD `hypothesis proposition fun hypothesis => do
        let contradiction := mkApp negative (← mkAppM ``Eq.mp #[equality, hypothesis])
        mkLambdaFVars #[hypothesis] contradiction
      mkAppM ``Decidable.isFalse #[proof]
  let proof ← mkAppM ``Subsingleton.elim #[value, decision]
  trace[lynth.reduce] "evaluated a ground scalar comparison"
  return some { expr := decision, proof? := some proof }

/-- The instantiated motive may be constant even when the recursor's general
type is dependent. Observe only such results through ordinary congruence. -/
private def simplifyRecursorAt (recursor : Expr) (observe : Expr → MetaM Expr) :
    Simp.Simproc := fun value => do
  let .const name _ := recursor.getAppFn | return .continue none
  let position ← match (← getEnv).find? name with
    | some (.recInfo info) =>
        pure (info.numParams + info.numMotives + info.numMinors + info.numIndices)
    | _ =>
        let env ← getEnv
        unless isCasesOnRecursor env name || isRecOnRecursor env name do
          return .continue none
        pure (← mkRecursorInfo name).majorPos
  let args := recursor.getAppArgs
  if h : position < args.size then
    let original := args[position]
    if ← isProof original then return .continue none
    if original.hasLooseBVars then return .continue none
    let result ← match ← scalarDecision original with
      | some result => pure result
      | none => Simp.simp original
    if result.expr == original then return .continue none
    -- Every trailing argument may depend on the discriminant and on earlier
    -- arguments. Transport the whole telescope, preserving branch invariants.
    let transported? ← attemptTyped <| withLocalDeclD `major (← inferType original) fun major => do
      withLocalDeclD `same (← mkEq original major) fun same => do
        let mut changed := mkAppN recursor.getAppFn
          ((args.extract 0 (position + 1)).set! position major)
        for j in [position + 1:args.size] do
          let .forallE _ domain _ _ ← whnf (← inferType changed) | return none
          let argument ← if domain.containsFVar major.fvarId! ||
              domain.containsFVar same.fvarId! then do
              let family ← mkLambdaFVars #[major, same] domain
              mkEqRec family args[j]! same
            else pure args[j]!
          changed := mkApp changed argument
        let observed ← observe changed
        let resultType ← whnf (← inferType observed)
        if resultType.containsFVar major.fvarId! ||
            resultType.containsFVar same.fvarId! then return none
        let motive ← mkLambdaFVars #[major, same] (← mkEq value observed)
        unless ← isTypeCorrect motive do return none
        return some (motive, ← mkLambdaFVars #[major, same] observed)
    if let some (motive, target) := transported? then
      let equality ← result.getProof
      let proof ← mkEqRec motive (← mkEqRefl value) equality
      let changed := (mkApp2 target result.expr equality).headBeta
      return .visit { expr := changed, proof? := some proof }
    let observer? ← attemptTyped <| withLocalDeclD `major (← inferType original) fun major => do
      let changed := value.replace fun subterm =>
        if subterm == original then some major else none
      let resultType ← whnf (← inferType changed)
      if resultType.containsFVar major.fvarId! then return none
      let observer ← mkLambdaFVars #[major] changed
      let observer ← mkExpectedTypeHint observer
        (← mkArrow (← inferType original) resultType)
      unless ← isTypeCorrect observer do return none
      return some observer
    let some observer := observer? | return .continue none
    let proof ← mkCongrArg observer (← result.getProof)
    let changed := value.replace fun subterm =>
      if subterm == original then some result.expr else none
    return .visit { expr := changed, proof? := some proof }
  return .continue none

private structure ProjectionStep where
  typeName : Name
  index : Nat
  arguments : Array Expr

private partial def projectionPath (value : Expr) : MetaM (Expr × Array ProjectionStep) := do
  let value := value.consumeMData
  match value.getAppFn with
  | .proj name index major =>
    let (root, path) ← projectionPath major
    return (root, path.push ⟨name, index, value.getAppArgs⟩)
  | .const name _ =>
    let some info ← getProjectionFnInfo? name | return (value, #[])
    if info.fromClass then return (value, #[])
    let args := value.getAppArgs
    if h : info.numParams < args.size then
      let (root, path) ← projectionPath args[info.numParams]
      let constructor ← getConstInfoCtor info.ctorName
      return (root, path.push ⟨constructor.induct, info.i,
        args.extract (info.numParams + 1) args.size⟩)
    else return (value, #[])
  | _ => return (value, #[])

private def project (path : Array ProjectionStep) (record : Expr) : MetaM Expr := do
  let mut result := record
  for step in path do
    result := mkAppN (mkProj step.typeName step.index result) step.arguments
  return result

private partial def projectionStep (value : Expr) : MetaM (Option Expr) := do
  let .proj typeName index receiver := value.getAppFn | return none
  let receiver := receiver.consumeMData
  if let some field ← projectCore? receiver index then
    return some (mkAppN field value.getAppArgs)
  if let some reduced ← projectionStep receiver then
    return some (mkAppN (mkProj typeName index reduced) value.getAppArgs)
  if let .const name _ := receiver.getAppFn then
    if (← getProjectionFnInfo? name).isSome then
      if let some reduced ← unfoldDefinition? receiver (ignoreTransparency := true) then
        if reduced != receiver then
          return some (mkAppN (mkProj typeName index reduced) value.getAppArgs)
  return none

private def observeTransport (value original : Expr) (path : Array ProjectionStep) :
    MetaM (Option Simp.Result) := do
  let dependent := original.isAppOfArity ``Eq.rec 6
  unless dependent || original.isAppOfArity ``Eq.ndrec 6 do return none
  trace[lynth.reduce] "observing transport through {path.size} fields"
  let args := original.getAppArgs
  let type := args[0]!
  let source := args[1]!
  let family ← if dependent then pure args[2]! else
    withLocalDeclD `index type fun index => do
      withLocalDeclD `same (← mkEq source index) fun same =>
        mkLambdaFVars #[index, same] (mkApp args[2]! index)
  let input := args[3]!
  let target := args[4]!
  let equality := args[5]!
  let observer? ← attemptTyped <| withLocalDeclD `index type fun index => do
    withLocalDeclD `same (← mkEq source index) fun same => do
      withLocalDeclD `record (mkApp2 family index same) fun record => do
        let changed ← project path record
        let resultType ← whnf (← inferType changed)
        if resultType.containsFVar index.fvarId! || resultType.containsFVar same.fvarId! ||
            resultType.containsFVar record.fvarId! then
          trace[lynth.reduce] "transport observation has a dependent result type"
          return none
        let observer ← mkLambdaFVars #[index, same, record] changed
        unless ← isTypeCorrect observer do
          trace[lynth.reduce] "transport observation is not type correct"
          return none
        return some observer
  let some observer := observer? | return none
  let outputType ← inferType value
  let sourceLevel ← getLevel type
  let inputLevel ← getLevel (← inferType input)
  let outputLevel ← getLevel outputType
  let info ← getConstInfo ``Reduction.observe_transport
  let levels := info.levelParams.map fun parameter =>
    if parameter == `u then sourceLevel
    else if parameter == `v then inputLevel
    else outputLevel
  let proof := mkAppN (mkConst ``Reduction.observe_transport levels)
    #[type, source, target, family, outputType, observer, input, equality]
  let result := (mkAppN observer #[source, ← mkEqRefl source, input]).headBeta
  trace[lynth.reduce] "applying the shared transport-observation theorem"
  return some { expr := result, proof? := some proof }

private def applyTransport : Simp.Simproc := fun value => do
  let dependent := value.isAppOf ``Eq.rec
  unless dependent || value.isAppOf ``Eq.ndrec do return .continue none
  let args := value.getAppArgs
  if args.size < 7 then return .continue none
  let type := args[0]!
  let source := args[1]!
  let target := args[4]!
  let equality := args[5]!
  let family ← if dependent then pure args[2]! else
    withLocalDeclD `index type fun index => do
      withLocalDeclD `same (← mkEq source index) fun same =>
        mkLambdaFVars #[index, same] (mkApp args[2]! index)
  let domain? ← attemptTyped <| withLocalDeclD `index type fun index => do
    withLocalDeclD `same (← mkEq source index) fun same => do
      let .forallE _ domain result _ ← whnf (mkApp2 family index same) | return none
      if result.hasLooseBVars then return none
      let result ← whnf result
      if result.containsFVar index.fvarId! || result.containsFVar same.fvarId! then
        return none
      return some (← mkLambdaFVars #[index, same] domain)
  let some domain := domain? | return .continue none
  let firstApplication := mkAppN value.getAppFn (args.extract 0 7)
  let outputType ← inferType firstApplication
  let sourceLevel ← getLevel type
  let inputLevel ← getLevel (mkApp2 domain source (← mkEqRefl source))
  let outputLevel ← getLevel outputType
  let info ← getConstInfo ``Reduction.apply_transport
  let levels := info.levelParams.map fun parameter =>
    if parameter == `u then sourceLevel
    else if parameter == `v then inputLevel
    else outputLevel
  let mut proof := mkAppN (mkConst ``Reduction.apply_transport levels)
    #[type, source, target, domain, outputType, args[3]!, equality, args[6]!]
  let some (_, _, first) := (← inferType proof).eq? | return .continue none
  let mut result := first
  for argument in args.extract 7 args.size do
    proof ← mkCongrFun proof argument
    result := mkApp result argument
  trace[lynth.reduce] "applying the shared function-transport theorem"
  return .visit { expr := result, proof? := some proof }

/-- Observe a chain of dependent fields together when its final result has a
fixed type. Intermediate fields can depend on earlier fields of the record. -/
private def simplifyProjection : Simp.Simproc := fun value => do
  let (original, path) ← projectionPath value
  if original == value then return .continue none
  if original.hasLooseBVars then return .continue none
  if let some result ← observeTransport value original path then return .visit result
  match ← simplifyRecursorAt original (project path) value with
  | .continue none => pure ()
  | result => return result
  let result ← Simp.simp original
  if result.expr == original then return .continue none
  let observer? ← attemptTyped <| withLocalDeclD `record (← inferType original) fun record => do
    let changed ← project path record
    let resultType ← whnf (← inferType changed)
    if resultType.containsFVar record.fvarId! then return none
    let observer ← mkLambdaFVars #[record] changed
    let observer ← mkExpectedTypeHint observer
      (← mkArrow (← inferType original) resultType)
    unless ← isTypeCorrect observer do return none
    return some observer
  let some observer := observer? | return .continue none
  let proof ← mkCongrArg observer (← result.getProof)
  let changed ← project path result.expr
  return .visit { expr := changed, proof? := some proof }

@[noinline] def reduce (source : Expr) : MetaM Simp.Result :=
    withOptions (fun options => smartUnfolding.set options false) do
  let mut rules : SimpTheorems := {}
  for name in [``CNFReduction.toCNF_eq,
      ``CNFReduction.getConstant_zero,
      ``CNFReduction.declaration_zero,
      ``CNFReduction.go_of_marked,
      ``BitblastReduction.cache_empty_get,
      ``Reduction.back_refl, ``Reduction.back_forward, ``Reduction.forward_back,
      ``Std.Sat.AIG.Ref.gate_cast, ``Std.Sat.AIG.Ref.cast_eq,
      ``Std.Sat.AIG.BinaryInput.lhs_cast, ``Std.Sat.AIG.BinaryInput.rhs_cast,
      ``Std.Sat.AIG.BinaryInput_invert_lhs, ``Std.Sat.AIG.BinaryInput_invert_rhs,
      ``CNFReduction.const_gate, ``CNFReduction.const_invert,
      ``CNFReduction.cast_invert, ``CNFReduction.not_aig, ``CNFReduction.not_gate,
      ``CNFReduction.not_invert, ``CNFReduction.relabel_decls,
      ``CNFReduction.relabel_cache_lookup,
      ``CNFReduction.relabel_gate, ``CNFReduction.relabel_invert,
      ``CNFReduction.go_marked, ``CNFReduction.state_empty_cnf, ``CNFReduction.state_empty_marked,
      ``CNFReduction.state_addFalse_cnf, ``CNFReduction.state_addFalse_marked,
      ``CNFReduction.state_addAtom_cnf, ``CNFReduction.state_addAtom_marked,
      ``CNFReduction.state_addGate_cnf, ``CNFReduction.state_addGate_marked,
      ``Std.DHashMap.get?_emptyWithCapacity, ``Std.DHashMap.get?_empty,
      ``Std.DHashMap.get?_insert, ``Std.DHashMap.Const.get?_emptyWithCapacity,
      ``Std.DHashMap.Const.get?_insert, ``Std.HashMap.get?_emptyWithCapacity,
      ``Std.HashMap.get?_insert, ``Std.HashMap.getElem?_emptyWithCapacity,
      ``Std.HashMap.getElem?_insert, ``WellFounded.Nat.eager_eq,
      ``Array.size_map, ``Array.toList_map, ``Array.getElem_map,
      ``Array.getElem?_map, ``Array.getElem?_push, ``Array.getElem?_empty,
      ``Array.mapM_eq_mapM_toList,
      ``Array.size_push, ``Array.toList_push, ``Array.getElem_push_lt, ``Array.getElem_push_eq,
      ``Std.Sat.AIG.relabel_size_eq_size, ``Std.Sat.AIG.Entrypoint.relabel_size_eq] do
    rules ← rules.addConst name
  -- Closed compiler evaluation uses structural congruence and the typed
  -- observers below, independently of consumer-installed congruence rules.
  let context ← Simp.mkContext
    { instances := true, zetaDelta := true, letToHave := false,
      implicitDefEqProofs := false } #[rules] {}
  let defaults := Simp.mkDefaultMethodsCore #[]
  let activeArrayReads ← IO.mkRef ({} : ExprSet)
  let methods := { defaults with
    pre := fun value => do
      let originalFunction := value.getAppFn
      let function := originalFunction.consumeMData
      if function != originalFunction then
        return .visit { expr := mkAppN function value.getAppArgs }
      -- Function bodies are computations waiting for their arguments. Opening
      -- them eagerly visits unused recursor branches with symbolic indices.
      if value.isLambda then return .done { expr := value }
      if function.isLambda then return .visit { expr := value.headBeta }
      match ← evaluateVectorRead value with
      | .continue none => pure ()
      | result => return result
      match ← evaluateArrayElement activeArrayReads value with
      | .continue none => pure ()
      | result => return result
      match ← evaluateBitblast value with
      | .continue none => pure ()
      | result => return result
      match ← observeCNFState value with
      | .continue none => pure ()
      | result => return result
      if let .const name _ := function then
        if let some projection ← getProjectionFnInfo? name then
          if projection.fromClass then
            if let some result ← independentArguments value then return .visit result
          match ← defaults.post value with
          | .continue none => pure ()
          | result => return result
      if let some projected ← projectionStep value then
        return .visit { expr := projected }
      match ← recursorStep value with
      | .continue none => pure ()
      | result => return result
      match ← evaluateConstant value with
      | .continue none => pure ()
      | result => return result
      match ← applyTransport value with
      | .continue none => pure ()
      | result => return result
      if value.isAppOfArity ``CNFReduction.go 3 then
        match ← defaults.post value with
        | .continue none => pure ()
        | result => return result
        match ← expandCNF value with
        | .continue none =>
          trace[lynth.reduce] "CNF declaration is not yet observable"
          return .done { expr := value }
        | result => return result
      match ← simplifyProjection value with
      | .continue none => pure ()
      | result => return result
      -- The complete field chain was observed above. A residual projection
      -- waits for its receiver to change; generic dependent congruence here
      -- can re-expand the source codec and its termination proofs.
      if value.getAppFn.isProj then
        if let some projected ← withReducible <| reduceProj? value.getAppFn then
          return .visit { expr := mkAppN projected value.getAppArgs }
        match ← unfoldClosed defaults value with
        | .continue none => return .done { expr := value }
        | result => return result
      match ← simplifyRecursorAt value (fun result => pure result) value with
      | .continue none => pure ()
      | result => return result
      if value.isAppOfArity ``WellFounded.fix 6 ||
          value.isAppOfArity ``WellFounded.Nat.fix 5 then return ← unfoldClosed defaults value
      if let .const name _ := value.getAppFn then
        if (← getMatcherInfo? name).isSome then return ← unfoldClosed defaults value
        if let some (.defnInfo _) := (← getEnv).find? name then
          if [``ite, ``dite, ``cond, ``Bool.and, ``Bool.or].contains name then
            return ← unfoldClosed defaults value
          if (← whnf (← inferType value)).isForall then return .done { expr := value }
          if let some result ← independentArguments value then return .visit result
          return ← unfoldClosed defaults value
        let info ← getFunInfo value.getAppFn
        let args := value.getAppArgs
        for i in [:args.size] do
          if h : i < args.size then
            let dependency := info.resultDeps.contains i ||
              (info.paramInfo[i]?.any (·.hasFwdDeps))
            if dependency then
              unless (← isType args[i]) || (← isProof args[i]) do
                if let some (.ctorInfo _) := (← getEnv).find? name then
                  return .done { expr := value }
                return ← unfoldClosed defaults value
      defaults.pre value
    post := fun value => do
      match ← expandCNF value with
      | .continue none => unfoldClosed defaults value
      | result => pure result }
  return (← Simp.mainCore source context {} (methods := methods)).1

end Lynth.Finite.ReduceMeta
