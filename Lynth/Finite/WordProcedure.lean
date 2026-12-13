module

import Lean
meta import Lean.Compiler.LCNF.PhaseExt
meta import Lean.Compiler.CSimpAttr
meta import Lean.Meta.CasesInfo
public meta import Lean.Expr
public meta import Lynth.Arith.Shared.NatOp
public meta import Lynth.Arith.Shared.NatBitsOp
import all Lynth.Procedure
import all Lynth.Witness
import all Lynth.Finite.Procedure
import all Lynth.Finite.BVWord
import all Lynth.Finite.BVInt
import all Lynth.Finite.BVIntDivision
import all Lynth.Finite.BVFold
import all Lynth.Finite.BVNatFold
import all Lynth.Finite.BVSelection
import all Lynth.Finite.BVIntSelection
import all Lynth.Finite.BVTable
import all Lynth.Finite.BVEncodedTable
import all Lynth.Finite.BVScalar
import all Lynth.Finite.BVState
import Lynth.Finite.BVShare
import Lynth.Finite.BVStage
import all Lynth.Finite.BVNatBits
import all Lynth.Finite.Guarded
import Lynth.Finite.GuardedIndex
import all Lynth.Finite.ProofQuantifiers
import all Lynth.Finite.VectorCodec
import all Lynth.Finite.GuardedRefine
import all Lynth.Finite.GuardedNormalizeMeta
meta import all Lynth.Finite.GuardedNormalizeMeta
import all Lynth.Finite.PartialIndex
import all Lynth.Finite.ListCodec
import all Lynth.Finite.ListBounds
import Lynth.Finite.BoundedList
import Lynth.Finite.ProductRefine
import Lynth.Finite.DependentChoice
import all Lynth.Finite.ListSearch
import all Lynth.Finite.ReifiedFold
import Lynth.Finite.Reachability
import Lynth.Finite.BVReachability
import all Lynth.Finite.RecursorMeta
meta import all Lynth.Finite.RecursorMeta
import all Lynth.Finite.CircuitMeta
meta import all Lynth.Finite.CircuitMeta
import all Lynth.Finite.ComputationMeta
meta import all Lynth.Finite.ComputationMeta
import all Lynth.Finite.ApplicationMeta
meta import all Lynth.Finite.ApplicationMeta
import all Lynth.Finite.ExprFamilyMeta
meta import all Lynth.Finite.ExprFamilyMeta
import all Lynth.Finite.SolverMeta
meta import all Lynth.Finite.SolverMeta
import Lynth.Finite.SolverSpec
import all Lynth.Finite.SlotsEqual
import all Lynth.Finite.SlotsRead
import Lynth.Finite.SlotsSequence
import all Lynth.Finite.ListReadMeta
meta import all Lynth.Finite.ListReadMeta
import all Lynth.Finite.SlotsPairwise
import Lynth.Finite.SlotsZip
import all Lynth.Finite.SlotsMeta
meta import all Lynth.Finite.SlotsMeta
import all Lynth.Finite.SlotRankMeta
meta import all Lynth.Finite.SlotRankMeta
import all Lynth.Finite.TransportMeta
meta import all Lynth.Finite.TransportMeta
import all Lynth.Finite.FiniteSetMeta
meta import all Lynth.Finite.FiniteSetMeta
import all Lynth.Finite.FinsetSupportMeta
meta import all Lynth.Finite.FinsetSupportMeta
import all Lynth.Finite.SetSupportMeta
meta import all Lynth.Finite.SetSupportMeta
import all Lynth.Finite.WordCodec
import all Lynth.Finite.IndexMeta
meta import all Lynth.Finite.IndexMeta
import all Lynth.Finite.StructureMeta
meta import all Lynth.Finite.StructureMeta
import all Lynth.Finite.BoundsMeta
meta import all Lynth.Finite.BoundsMeta
import all Lynth.Finite.ConstraintMeta
meta import all Lynth.Finite.ConstraintMeta
import all Lynth.Finite.DatatypeMeta
meta import all Lynth.Finite.DatatypeMeta
import all Lynth.Finite.CaseMeta
meta import all Lynth.Finite.CaseMeta
import all Lynth.Finite.Refute
import all Lynth.Finite.ReduceMeta
meta import all Lynth.Finite.ReduceMeta
import all Lynth.Arith.Shared.NatExpr
import all Lynth.Arith.Shared.IntExpr
import all Lynth.Arith.Shared.IntSemantics
import all Lynth.Sat.Cdcl

meta section

namespace Lynth.Finite.WordProcedure

open Lean Meta Elab Tactic
open Lynth.Arith.Shared Std.Tactic.BVDecide

initialize registerTraceClass `lynth.word
initialize registerTraceClass `lynth.word.steps

private def finTy (n : Nat) : Expr := mkApp (mkConst ``Fin) (mkNatLit n)
private def finTyExpr (n : Expr) : Expr := mkApp (mkConst ``Fin) n
private def boolTy : Expr := mkConst ``Bool
private def natTy : Expr := mkConst ``Nat
private def intTy : Expr := mkConst ``Int

private structure Word where
  term : Expr
  proof : Expr
  deriving Inhabited

private structure Binding where
  source : Expr
  word : Word
  kind : Nat

private structure EncodedFamily where
  kind : Nat
  head : Option Name
  view : ExprFamilyMeta.View
  word : Word

private def circuitWidth (term : Expr) : MetaM Expr := do
  let some width := (← whnf (← inferType term)).app1? ``BVExpr
    | throwError "word: circuit expression expected"
  return width

private def Word.width (word : Word) : MetaM Expr := circuitWidth word.term

private structure Context where
  inputs : Expr
  bits : Expr
  assignment : Expr
  nodes : Nat := 0
  naturals : Std.HashMap Expr Word := {}
  booleans : Std.HashMap Expr Word := {}
  vectors : Std.HashMap Expr Word := {}
  integers : Std.HashMap Expr Word := {}
  folds : Std.HashMap Expr (Expr × Expr) := {}
  bindings : Array Binding := #[]
  activeBooleans : Std.HashSet Expr := {}
  activeApplications : Std.HashSet Expr := {}
  roots : Array FVarId := #[]
  encodings : Array EncodedFamily := #[]

private abbrev M := StateRefT Context MetaM

@[noinline] private def traceWordEvent (event : String) (source : Expr) : M Unit := do
  if ← isTracingEnabledFor `lynth.word.steps then
    IO.eprintln s!"[word.steps] ms={(← IO.monoMsNow)} {event} nodes={(← get).nodes} hash={hash source} head={source.getAppFn.constName?.getD .anonymous}"

private def tracePhase (event : String) : MetaM Unit := do
  if ← isTracingEnabledFor `lynth.word.steps then
    IO.eprintln s!"[word.phase] ms={(← IO.monoMsNow)} {event}"

private structure Reifiers where
  natural : Expr → M Word
  integer : Expr → M Word
  boolean : Expr → M Word
  vector : Expr → M Word
  index : Expr → M Expr
  presentation : Expr → Option Expr → M (Expr × Option Expr)

-- Keep the common traversal compiled once. Specializing its complete
-- callback record inside this mutually recursive frontend duplicates code.
@[noinline] private def interpretNaturals (algebra : NatAlgebra M Word) (source : Expr) : M Word :=
  foldNat algebra source .extended

@[noinline] private def interpretIntegers (algebra : IntAlgebra M Word) (source : Expr) : M Word :=
  foldInt algebra source

private def eval (term : Expr) : M Expr := do
  mkAppM ``BVExpr.eval #[(← get).assignment, term]

/-- Represented leaves may carry definitionally equal metadata widths. Match
these explicit bindings by type-aware equality, keeping ordinary DAG lookups hashed. -/
@[noinline] private def binding? (source : Expr) (kind : Nat) : M (Option Word) := do
  let context ← getLCtx
  for binding in (← get).bindings do
    unless binding.kind == kind && source.getAppFn == binding.source.getAppFn do continue
    if (binding.source.find? fun e => e.isFVar && !context.contains e.fvarId!).isSome then continue
    let checkpoint ← Meta.saveState
    if ← withOptions (fun options => smartUnfolding.set options false)
        (isDefEq source binding.source) then
      return some binding.word
    checkpoint.restore
  return none

private def typeFormerResult : Expr → Bool
  | .forallE _ _ body _ => typeFormerResult body
  | .mdata _ body => typeFormerResult body
  | .sort _ => true
  | _ => false

/-- Kernel reduction can expose a nonrecursive recursor inside metadata.
The native compiler consumes its definitionally equal casesOn interface. -/
private def compilableRecursors (term : Expr) : MetaM Expr :=
  Meta.transform term (pre := fun e => do
    if !e.hasLooseBVars then
      if ← isProof e then return .done e
      -- Predicate and type families are erased just like ordinary types.
      -- Their bodies need no native recursor conversion.
      if typeFormerResult (← whnf (← inferType e)) then return .done e
    return .continue) (post := fun e => do
    -- Constructor reduction can discharge kernel-only recursion auxiliaries
    -- exposed by staging, while native metadata calls retain their interfaces.
    let environment ← getEnv
    if let some name := e.getAppFn.constName? then
      if isCasesOnLike environment name || (← getProjectionFnInfo? name).isSome then
        return .done e
      if (← Lean.Compiler.LCNF.getImpureSignature? name).isSome then return .done e
    let beta := e.headBeta
    if beta != e then return .visit beta
    let reduced ← whnfCore e
    if reduced != e then return .visit reduced
    let .const name levels := e.getAppFn | return .done e
    let some declaration := environment.find? name | return .done e
    if declaration matches .defnInfo _ then
      if (environment.getModuleIdxFor? name).isSome then
        if (← Lean.Compiler.LCNF.getImpureSignature? name).isNone then
          let reduced ← whnf e
          if reduced != e then return .visit reduced
      return .done e
    let .recInfo recursor := declaration | return .done e
    if recursor.numMotives != 1 then return .done e
    let inductiveInfo ← getConstInfoInduct recursor.getMajorInduct
    if inductiveInfo.isRec then return .done e
    let args := e.getAppArgs
    let major := recursor.getMajorIdx
    let convert (application : Expr) : MetaM Expr := do
      let arguments := application.getAppArgs
      let reordered := arguments.extract 0 recursor.getFirstMinorIdx ++
        arguments.extract recursor.getFirstIndexIdx major ++ #[arguments[major]!] ++
        arguments.extract recursor.getFirstMinorIdx recursor.getFirstIndexIdx ++
        arguments.extract (major + 1) arguments.size
      return mkAppN (mkConst (mkCasesOnName recursor.getMajorInduct) levels) reordered
    let replacement ← if args.size ≤ major then
        forallBoundedTelescope (← inferType e) (some (major + 1 - args.size)) fun remaining _ => do
          mkLambdaFVars remaining (← convert (mkAppN e remaining))
      else convert e
    unless ← isDefEq e replacement do throwError "word: invalid recursor interface conversion"
    return .done replacement)

private def finish (source : Expr) (r : Word) (kind : Nat) : M Word := do
  traceWordEvent "finish.normalize" source
  let r := { r with term := ← compilableRecursors r.term }
  let s ← get
  if s.nodes ≥ Lynth.FinSearch.Detect.maxCells then throwError "word: expression budget"
  if r.term.containsFVar s.bits.fvarId! then throwError "word: source input escaped reflection"
  let expected ← match kind with
    | 0 => mkEq (← mkAppM ``BitVec.toNat #[← eval r.term]) source
    | 1 => mkEq (← eval r.term) (← mkAppM ``BitVec.ofBool #[source])
    | 3 => mkEq (← mkAppM ``BitVec.toInt #[← eval r.term]) source
    | _ => mkEq (← eval r.term) source
  traceWordEvent "finish.check" source
  unless ← withOptions (fun options => smartUnfolding.set options false)
      (isDefEq (← inferType r.proof) expected) do
    let checked ← mkExpectedTypeHint r.proof expected
    checkWithKernel checked
  let name ← mkAuxDeclName `_lynth_word
  traceWordEvent "finish.definition" source
  let term ← CircuitMeta.definition name r.term
  if term.containsFVar s.bits.fvarId! then throwError "word: source input escaped a metadata binding"
  let proof ← mkAuxTheorem expected r.proof (zetaDelta := true) (kind? := `lynth_word_correct)
  traceWordEvent "finish.done" source
  let result := { r with term := term, proof := proof }
  modify fun s => { s with
    nodes := s.nodes + 1
    naturals := if kind == 0 then s.naturals.insert source result else s.naturals
    booleans := if kind == 1 then s.booleans.insert source result else s.booleans
    vectors := if kind == 2 then s.vectors.insert source result else s.vectors
    integers := if kind == 3 then s.integers.insert source result else s.integers }
  return result

private def primitiveRecursion? (recur : Reifiers) (source : Expr) (kind : Nat) :
    M (Option Word) := do
  unless (source.find? (·.isAppOf ``Nat.rec)).isSome do return none
  let state ← get
  let cached := if kind == 0 then state.naturals[source]?
    else if kind == 1 then state.booleans[source]?
    else if kind == 2 then state.vectors[source]? else state.integers[source]?
  if let some word := cached then return some word
  let some (lowered, equality) ← RecursorMeta.lower? source state.bits.fvarId!
    | return none
  let word ← if kind == 0 then recur.natural lowered
    else if kind == 1 then recur.boolean lowered
    else if kind == 2 then recur.vector lowered else recur.integer lowered
  let bridge ← mkAppM ``Eq.symm #[equality]
  let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    else pure bridge
  return some (← finish source
    { word with proof := ← mkAppM ``Eq.trans #[word.proof, bridge] } kind)

private def opExpr : NatBinOp → Expr
  | .add => mkConst ``NatBinOp.add
  | .mul => mkConst ``NatBinOp.mul
  | .sub => mkConst ``NatBinOp.sub
  | .div => mkConst ``NatBinOp.div
  | .mod => mkConst ``NatBinOp.mod

private def bitsOpExpr : NatBitsOp → Expr
  | .bitAnd => mkConst ``NatBitsOp.bitAnd
  | .bitOr => mkConst ``NatBitsOp.bitOr
  | .bitXor => mkConst ``NatBitsOp.bitXor
  | .shiftLeft => mkConst ``NatBitsOp.shiftLeft
  | .shiftRight => mkConst ``NatBitsOp.shiftRight

private def numeral (source : Expr) (n : Nat) : M Word := do
  let term ← mkAppM ``BVWord.natural #[mkNatLit n]
  finish source ⟨term,
    ← mkAppM ``BVWord.eval_natural #[(← get).assignment, mkNatLit n]⟩ 0

private def metadataNatural (source : Expr) : M Word := do
  let value ← mkAppM ``NatWord.ofNat #[source]
  let term ← mkAppM ``BVExpr.const #[← mkAppM ``NatWord.word #[value]]
  finish source ⟨term, ← mkAppM ``NatWord.value_ofNat #[source]⟩ 0

private def natBinary (source : Expr) (op : NatBinOp) (a b : Word) : M Word := do
  let operator := opExpr op
  let term ← mkAppM ``BVWord.natBinary #[operator, a.term, b.term]
  let bridge ← mkAppM ``BVWord.eval_natBinary #[(← get).assignment, operator, a.term, b.term]
  let congruence ← mkAppM ``congrArg₂
    #[mkApp (mkConst ``NatBinOp.eval) operator, a.proof, b.proof]
  finish source ⟨term,
    ← mkAppM ``Eq.trans #[bridge, congruence]⟩ 0

private def intOpExpr : IntBinOp → Expr
  | .add => mkConst ``IntBinOp.add
  | .sub => mkConst ``IntBinOp.sub
  | .mul => mkConst ``IntBinOp.mul

private def intNegative (source : Expr) (a : Word) : M Word := do
  let term ← mkAppM ``BVInt.negative #[a.term]
  let bridge ← mkAppM ``BVInt.eval_negative #[(← get).assignment, a.term]
  let child ← mkAppM ``congrArg #[mkConst ``Int.neg, a.proof]
  finish source ⟨term, ← mkAppM ``Eq.trans #[bridge, child]⟩ 3

private def bitvecWidth (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  let some w := ty.app1? ``BitVec | return none
  return some w

private def hasIndexedValue (source : Expr) : Bool :=
  (source.find? fun value => value.isAppOf ``Guarded.byFiniteIndex ||
    value.isAppOf ``Guarded.fin).isSome

private def booleanPrimitive (bits e : Expr) : MetaM Bool := do
  if e.isAppOfArity ``decide 2 || e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 ||
      e.isAppOfArity ``cond 4 || e.isAppOfArity ``Bool.rec 4 ||
      e.isAppOfArity ``Bool.casesOn 4 || e.isAppOfArity ``Nat.beq 2 ||
      e.isAppOfArity ``Nat.ble 2 || e.isAppOfArity ``Nat.blt 2 || e.getAppFn == bits ||
      e.isAppOfArity ``List.all 3 || e.isAppOfArity ``List.any 3 ||
      e.isAppOfArity ``List.foldl 5 || e.isAppOfArity ``List.getD 4 ||
      e.isAppOfArity ``Reachability.positive 4 ||
      e.isAppOfArity ``Reachability.reflexive 4 ||
      e.isAppOf ``Nat.rec ||
      e.isAppOfArity ``BitVec.getLsbD 3 || e.isAppOfArity ``Nat.testBit 2 then return true
  let binaryTy ← mkArrow boolTy (← mkArrow boolTy boolTy)
  if let .app (.app op _) _ := e then
    if !op.containsFVar bits.fvarId! then
      return ← isDefEq (← inferType op) binaryTy
  return false

private def exposeBoolean (bits source : Expr) : MetaM Expr :=
  whnfHeadPred source fun e => do return !(← booleanPrimitive bits e)

private def exposeNatural (source : Expr) : MetaM Expr :=
  whnfHeadPred source fun e => do
    if (← natHead? e .extended).isSome then return false
    if e.isAppOfArity ``BitVec.toNat 2 || e.getAppFn.isConstOf ``Bool.rec ||
        e.isAppOfArity ``Int.toNat 1 || e.isAppOfArity ``Int.natAbs 1 ||
        e.isAppOf ``List.length || e.isAppOf ``List.sum || e.isAppOf ``List.getD ||
        e.isAppOf ``List.countP ||
        e.isAppOf ``List.findIdx || e.isAppOf ``List.idxOf ||
        e.isAppOf ``Slots.rank ||
        e.isAppOf ``List.foldl || e.isAppOf ``Nat.rec ||
        e.isAppOf ``Finset.card || e.isAppOf ``Finset.sum ||
        e.isAppOf ``Set.ncard then return false
    return true

/-- Expose a primitive conditional inside a computational context. This is
independent of the enclosing helper, datatype, or operation. Proof terms
and binder bodies are not evaluated as data. -/
private partial def conditionalInside (root resultType : Expr) : MetaM (Option (Expr × Expr)) := do
  let primitive (e : Expr) : MetaM Bool := do
    if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2 ||
        e.isAppOfArity ``BVInput.pack 2 || e.isAppOfArity ``Int.toNat 1 ||
        e.isAppOfArity ``Int.natAbs 1 || e.isAppOfArity ``decide 2 then return true
    if e.isAppOf ``List.all || e.isAppOf ``List.any || e.isAppOf ``List.getD then return true
    if e.isAppOf ``List.foldl then
      if e.getAppNumArgs < 5 then return true
      return ← isDefEq e.getAppArgs[0]! boolTy
    if (← natHead? e .extended).isSome then return true
    return (← intHead? e).isSome
  let rec find (e : Expr) : MetaM (Option (Expr × Expr × Option Expr × Expr)) := do
    if e.hasLooseBVars then return none
    if ← isProof e then return none
    if [``Codec.observeWord, ``BVExpr.eval,
        ``BVInput.pack].any e.isAppOf then return none
    let reduced ← withOptions (fun options => smartUnfolding.set options false) do
      whnfHeadPred e fun value => do
        if value.isAppOfArity ``ite 5 || value.isAppOfArity ``cond 4 ||
            value.isAppOfArity ``Bool.rec 4 || value.isAppOfArity ``Bool.casesOn 4 then
          return false
        if let some name := value.getAppFn.constName? then
          if (← getMatcherInfo? name).isSome then
            match ← reduceMatcher? value with
            | .reduced _ => return true
            | _ => return false
          if let some casesInfo ← getCasesInfo? name then
            let args := value.getAppArgs
            if args.size ≤ casesInfo.discrPos then return false
            return ← isConstructorApp (← whnf args[casesInfo.discrPos]!)
        return !(← primitive value)
    if reduced.isAppOfArity ``ite 5 then return some (e, reduced, none, e)
    let arguments := reduced.getAppArgs
    let valueType ← inferType e
    let control? := if reduced.isAppOfArity ``cond 4 then
        some (arguments[0]!, arguments[1]!, arguments[2]!, arguments[3]!)
      else if reduced.isAppOfArity ``Bool.rec 4 then
        some (valueType, arguments[3]!, arguments[2]!, arguments[1]!)
      else if reduced.isAppOfArity ``Bool.casesOn 4 then
        some (valueType, arguments[1]!, arguments[3]!, arguments[2]!)
      else none
    if let some (type, condition, yes, no) := control? then
      let original ← mkAppM ``cond #[condition, yes, no]
      if ← withOptions (fun options => smartUnfolding.set options false) (isDefEq original e) then
        let p ← mkEq condition (mkConst ``Bool.true)
        let iff ← mkAppM ``Eq.to_iff #[← mkEqRefl p]
        let equality ← mkAppOptM ``BVWord.value_conditional
          #[some type, some condition, some p, none, some yes, some no, some iff]
        let equality ← mkAppM ``Eq.symm #[equality]
        let distributed ← mkAppOptM ``ite #[some type, some p, none, some yes, some no]
        return some (e, distributed, some equality, e)
    if let some name := reduced.getAppFn.constName? then
      if let some matcher ← getMatcherInfo? name then
        for i in [:matcher.numDiscrs] do
          let position := matcher.numParams + 1 + i
          if arguments.size ≤ position then continue
          let condition := arguments[position]!
          unless ← isDefEq (← inferType condition) boolTy do continue
          let known ← whnf condition
          if known.isConstOf ``Bool.true || known.isConstOf ``Bool.false then continue
          let candidate ← try
            let context ← withLocalDeclD `discriminant boolTy fun value => do
              mkLambdaFVars #[value] (mkAppN reduced.getAppFn (arguments.set! position value))
            checkWithKernel context
            let yes := mkApp context (mkConst ``Bool.true)
            let no := mkApp context (mkConst ``Bool.false)
            let cases ← mkAppM ``BVWord.boolean_cases #[context, condition]
            let p ← mkEq condition (mkConst ``Bool.true)
            let iff ← mkAppM ``Eq.to_iff #[← mkEqRefl p]
            let conditional ← mkAppOptM ``BVWord.value_conditional
              #[some valueType, some condition, some p, none, some yes, some no, some iff]
            let bridge ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[conditional], cases]
            let distributed ← mkAppOptM ``ite #[some valueType, some p, none, some yes, some no]
            pure (some (e, distributed, some bridge, e))
            catch _ => pure none
          if let some found := candidate then return some found
    -- Their own interpreters handle the children without unfolding the
    -- implementation of arithmetic, decisions, or bit packing into recursors.
    let collection := reduced.isAppOf ``List.all || reduced.isAppOf ``List.any ||
      reduced.isAppOf ``List.foldl
    if !(reduced.isAppOfArity ``Fin.val 2) && !collection && (← primitive reduced) then return none
    match reduced with
    | .app fn arg =>
      if let some (original, branch, equality, rebuilt) ← find arg then
        return some (original, branch, equality, mkApp fn rebuilt)
      if let some (original, branch, equality, rebuilt) ← find fn then
        return some (original, branch, equality, mkApp rebuilt arg)
      return none
    | .mdata data body =>
      if let some (original, branch, equality, rebuilt) ← find body then
        return some (original, branch, equality, .mdata data rebuilt)
      return none
    | .proj name index value =>
      if let some (original, branch, equality, rebuilt) ← find value then
        return some (original, branch, equality, .proj name index rebuilt)
      return none
    | _ => return none
  let some (original, branch, normalization?, rebuilt) ← find root | return none
  if original == root && branch == root && normalization?.isNone then return none
  let args := branch.getAppArgs
  let checkpoint ← Meta.saveState
  let context? ← try
    let context ← withLocalDeclD `value args[0]! fun value => do
      let body := rebuilt.replace fun e => if e == original then some value else none
      mkLambdaFVars #[value] body
    checkWithKernel context
    pure (some context)
  catch _ =>
    checkpoint.restore
    pure none
  let some context := context? | return none
  let yes := mkApp context args[3]!
  let no := mkApp context args[4]!
  let distributed ← mkAppOptM ``ite
    #[some resultType, some args[1]!, some args[2]!, some yes, some no]
  let bridge ← mkAppOptM ``Reflection.applyConditional
    #[some args[0]!, some resultType, some context, some args[1]!, some args[2]!,
      some args[3]!, some args[4]!]
  let bridge ← match normalization? with
    | none => pure bridge
    | some normalization =>
      mkAppM ``Eq.trans #[bridge, ← mkAppM ``congrArg #[context, normalization]]
  return some (distributed, bridge)

private partial def finiteProof (n : Nat) (predicate : Expr) (proofs : Array Expr) : MetaM Expr := do
  if n == 0 then
    return ← withLocalDeclD `i (finTy 0) fun i => do
      let body ← mkAppOptM ``Fin.elim0 #[some (mkApp predicate i), some i]
      mkLambdaFVars #[i] body
  let zero ← Lynth.Finite.Procedure.finLit n 0
  let first ← mkExpectedTypeHint proofs[0]! (mkApp predicate zero)
  let tailPredicate ← withLocalDeclD `i (finTy (n - 1)) fun i => do
    mkLambdaFVars #[i] (mkApp predicate (← mkAppM ``Fin.succ #[i]))
  let tail ← finiteProof (n - 1) tailPredicate (proofs.extract 1 proofs.size)
  withLocalDeclD `i (finTy n) fun i => do
    let body ← mkAppOptM ``Fin.cases #[some (mkNatLit (n - 1)), some predicate,
      some first, some tail, some i]
    mkLambdaFVars #[i] body


@[noinline] private partial def comparison (recur : Reifiers) (source : Expr) (kind : Nat) (a b : Expr) : M Word := do
  let x ← recur.natural a
  let y ← recur.natural b
  let width ← mkAppM ``Nat.max #[← x.width, ← y.width]
  let lhs ← mkAppM ``BVWord.resize #[width, x.term]
  let rhs ← mkAppM ``BVWord.resize #[width, y.term]
  let operation := if kind == 0 || kind == 3 then ``BVWord.equal
    else if kind == 1 || kind == 5 then ``BVWord.less else ``BVWord.lessEqual
  let theoremName := match kind with
    | 0 => ``BVWord.nat_equal
    | 1 => ``BVWord.nat_less
    | 2 => ``BVWord.nat_lessEqual
    | 3 => ``BVWord.nat_beq
    | 4 => ``BVWord.nat_ble
    | _ => ``BVWord.nat_blt
  let term ← mkAppM operation #[lhs, rhs]
  let proof ← mkAppM theoremName
    #[(← get).assignment, x.term, y.term, a, b, x.proof, y.proof]
  finish source ⟨term, proof⟩ 1

@[noinline] private partial def intComparison (recur : Reifiers) (source : Expr) (kind : Nat) (a b : Expr) : M Word := do
  let x ← recur.integer a
  let y ← recur.integer b
  let operation := if kind == 0 then ``BVInt.equal
    else if kind == 1 then ``BVInt.less else ``BVInt.lessEqual
  let theoremName := if kind == 0 then ``BVInt.eval_equal
    else if kind == 1 then ``BVInt.eval_less else ``BVInt.eval_lessEqual
  let term ← mkAppM operation #[x.term, y.term]
  let proof ← mkAppM theoremName
    #[(← get).assignment, x.term, y.term, a, b, x.proof, y.proof]
  finish source ⟨term, proof⟩ 1

@[noinline] private partial def booleanList (recur : Reifiers) (source : Expr) : M (Option Word) := do
  let args := source.getAppArgs
  let s ← get
  if source.isAppOfArity ``List.all 3 || source.isAppOfArity ``List.any 3 then
    let values := args[1]!
    let predicate := args[2]!
    if values.containsFVar s.bits.fvarId! then
      let view ← SlotsMeta.reify s.bits.fvarId! values
      let isAll := source.isAppOfArity ``List.all 3
      let (rows, meanings, connected) ← withLocalDeclD `i (finTyExpr view.size) fun i => do
        let item ← mkAppM ``Slots.get #[view.slots, i]
        let meaning ← mkAppM (if isAll then ``Option.all else ``Option.any) #[predicate, item]
        let row ← recur.boolean meaning
        return (← mkLambdaFVars #[i] row.term, ← mkLambdaFVars #[i] meaning,
          ← mkLambdaFVars #[i] row.proof)
      let indices ← mkAppM ``List.finRange #[view.size]
      let term ← mkAppM (if isAll then ``BVFold.allList else ``BVFold.anyList) #[indices, rows]
      let evaluated ← mkAppM (if isAll then ``BVFold.eval_allList else ``BVFold.eval_anyList)
        #[s.assignment, indices, rows, meanings, connected]
      let layout ← mkAppM (if isAll then ``Slots.all_toList else ``Slots.any_toList)
        #[view.slots, predicate]
      let context ← withLocalDeclD `values (← inferType values) fun value => do
        mkLambdaFVars #[value] (← mkAppM (if isAll then ``List.all else ``List.any) #[value, predicate])
      let meaning ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[layout],
        ← mkAppM ``congrArg #[context, view.proof]]
      let proof ← mkAppM ``Eq.trans #[evaluated,
        ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, meaning]]
      return some (← finish source ⟨term, proof⟩ 1)
    let (rows, connected) ← withLocalDeclD `item args[0]! fun item => do
      let r ← recur.boolean (mkApp predicate item)
      return (← mkLambdaFVars #[item] r.term, ← mkLambdaFVars #[item] r.proof)
    let isAll := source.isAppOfArity ``List.all 3
    let term ← mkAppM (if isAll then ``BVFold.allList else ``BVFold.anyList) #[values, rows]
    let proof ← mkAppM (if isAll then ``BVFold.eval_allList else ``BVFold.eval_anyList)
      #[s.assignment, values, rows, predicate, connected]
    return some (← finish source ⟨term, proof⟩ 1)
  if source.isAppOfArity ``List.foldl 5 then
    unless ← isDefEq args[0]! boolTy do return none
    let values := args[4]!
    let step := args[2]!
    let (values, step, meaning?) ← if values.containsFVar s.bits.fvarId! then do
        let view ← SlotsMeta.reify s.bits.fvarId! values
        let indices ← mkAppM ``List.finRange #[view.size]
        let lifted ← withLocalDeclD `accumulator boolTy fun accumulator =>
          withLocalDeclD `i (finTyExpr view.size) fun i => do
            let item ← mkAppM ``Slots.get #[view.slots, i]
            mkLambdaFVars #[accumulator, i]
              (← mkAppM ``Option.elim #[item, accumulator, mkApp step accumulator])
        let layout ← mkAppM ``Slots.foldl_toList #[view.slots, step, args[3]!]
        let context ← withLocalDeclD `values (← inferType values) fun value => do
          mkLambdaFVars #[value] (← mkAppM ``List.foldl #[step, args[3]!, value])
        let meaning ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[layout],
          ← mkAppM ``congrArg #[context, view.proof]]
        pure (indices, lifted, some meaning)
      else pure (values, step, (none : Option Expr))
    let initial ← recur.boolean args[3]!
    let itemType := (← inferType values).getAppArgs[0]!
    let (whenFalse, whenTrue, hf, ht) ← withLocalDeclD `item itemType fun item => do
      let f ← recur.boolean (mkApp2 step (mkConst ``Bool.false) item)
      let t ← recur.boolean (mkApp2 step (mkConst ``Bool.true) item)
      return (← mkLambdaFVars #[item] f.term, ← mkLambdaFVars #[item] t.term,
        ← mkLambdaFVars #[item] f.proof, ← mkLambdaFVars #[item] t.proof)
    let term ← mkAppM ``BVFold.foldList #[values, whenFalse, whenTrue, initial.term]
    let proof ← mkAppM ``BVFold.eval_foldList
      #[s.assignment, values, whenFalse, whenTrue, initial.term, step, args[3]!, hf, ht, initial.proof]
    let proof ← match meaning? with
      | none => pure proof
      | some meaning => do
        mkAppM ``Eq.trans #[proof, ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, meaning]]
    return some (← finish source ⟨term, proof⟩ 1)
  return none

@[noinline] private def naturalList? (recur : Reifiers) (source : Expr) : M (Option Word) := do
  let args := source.getAppArgs
  if source.isAppOfArity ``List.countP 3 then
    let equation ← mkAppOptM ``List.countP_eq_length_filter (args.map some)
    let some (_, _, length) := (← inferType equation).eq?
      | throwError "word: list count bridge is not an equality"
    let result ← recur.natural length
    let proof ← mkAppM ``Eq.trans #[result.proof, ← mkAppM ``Eq.symm #[equation]]
    return some (← finish source { result with proof } 0)
  let findIndex := source.isAppOfArity ``List.findIdx 3
  let indexOf := source.isAppOfArity ``List.idxOf 4
  if findIndex || indexOf then
    let values := args.back!
    let predicate ← if findIndex then pure args[1]! else
      withLocalDeclD `value args[0]! fun value => do
        mkLambdaFVars #[value] (← mkAppOptM ``BEq.beq
          #[some args[0]!, some args[1]!, some value, some args[2]!])
    let negative ← withLocalDeclD `value args[0]! fun value => do
      mkLambdaFVars #[value] (← mkAppM ``Bool.not #[mkApp predicate value])
    let prefixValues ← mkAppM ``List.takeWhile #[negative, values]
    let lowered ← mkAppM ``List.length #[prefixValues]
    let bridge ← mkExpectedTypeHint (← mkAppM ``findIdx_eq_prefix #[values, predicate])
      (← mkEq source lowered)
    let result ← recur.natural lowered
    return some (← finish source
      { result with proof := ← mkAppM ``Eq.trans #[result.proof, ← mkAppM ``Eq.symm #[bridge]] } 0)
  let length := source.isAppOfArity ``List.length 2
  let sum := source.isAppOfArity ``List.sum 4
  unless length || sum do return none
  if sum then
    unless ← isDefEq args[0]! natTy do return none
    unless ← isDefEq args[1]! (mkConst ``instAddNat) do return none
    unless ← isDefEq (← mkAppOptM ``Zero.zero #[some natTy, some args[2]!]) (mkNatLit 0) do return none
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let values := args.back!
    let view ← SlotsMeta.reify state.bits.fvarId! values
    let (widths, rows, meanings, connected) ← withLocalDeclD `i (finTyExpr view.size) fun i => do
      let item ← mkAppM ``Slots.get #[view.slots, i]
      let meaning ← if length then
          mkAppM ``Bool.toNat #[← mkAppM ``Option.isSome #[item]]
        else mkAppM ``Option.getD #[item, mkNatLit 0]
      let row ← recur.natural meaning
      return (← mkLambdaFVars #[i] (← row.width), ← mkLambdaFVars #[i] row.term,
        ← mkLambdaFVars #[i] meaning, ← mkLambdaFVars #[i] row.proof)
    let term ← mkAppM ``BVNatFold.sum #[view.size, widths, rows]
    let evaluated ← mkAppM ``BVNatFold.eval_sum
      #[state.assignment, widths, rows, meanings, connected]
    let layout ← mkAppM (if length then ``Slots.length_toList else ``Slots.sum_toList) #[view.slots]
    let context ← withLocalDeclD `values (← inferType values) fun value => do
      mkLambdaFVars #[value] (mkAppN source.getAppFn (args.set! (args.size - 1) value))
    let meaning ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[layout],
      ← mkAppM ``congrArg #[context, view.proof]]
    return some (← finish source ⟨term, ← mkAppM ``Eq.trans #[evaluated, meaning]⟩ 0)
  catch ex =>
    trace[lynth.word] "list arithmetic: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def listRead? (recur : Reifiers) (source : Expr)
    (kind : Nat) : M (Option Word) := do
  unless source.isAppOfArity ``List.getD 4 do return none
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let arguments := source.getAppArgs
    let unused ← match kind with
      | 0 => pure (mkNatLit 0)
      | 1 => pure (mkConst ``Bool.false)
      | 2 => do
        let some width ← bitvecWidth arguments[0]! | throwError "word: vector read expected"
        mkAppM ``BitVec.ofNat #[width, mkNatLit 0]
      | 3 => mkAppM ``Int.ofNat #[mkNatLit 0]
      | _ => throwError "word: unsupported read result"
    let reifyValue := match kind with
      | 0 => recur.natural
      | 1 => recur.boolean
      | 3 => recur.integer
      | _ => recur.vector
    let view ← SlotsMeta.reify state.bits.fvarId! arguments[1]!
    let fallback ← reifyValue arguments[3]!
    let (widths, rows, guards, values, present, rowProof, guardProof) ←
        withLocalDeclD `i (finTyExpr view.size) fun i => do
      let item ← mkAppM ``Slots.get #[view.slots, i]
      let value ← mkAppM ``Option.getD #[item, unused]
      let equal ← mkAppM ``BEq.beq #[← mkAppM ``Slots.rank #[view.slots, i], arguments[2]!]
      let condition ← mkAppM ``Bool.and #[← mkAppM ``Option.isSome #[item], equal]
      let guard ← recur.boolean condition
      let row ← reifyValue value
      return (← mkLambdaFVars #[i] (← row.width), ← mkLambdaFVars #[i] row.term,
        ← mkLambdaFVars #[i] guard.term, ← mkLambdaFVars #[i] value,
        ← mkLambdaFVars #[i] condition, ← mkLambdaFVars #[i] row.proof,
        ← mkLambdaFVars #[i] guard.proof)
    let items ← mkAppM ``List.finRange #[view.size]
    let term ← if kind == 0 || kind == 3 then
        mkAppM (if kind == 0 then ``BVNatFold.selection else ``BVIntFold.selection)
          #[view.size, widths, guards, rows, fallback.term]
      else mkAppM ``BVFold.selectionList #[items, guards, rows, fallback.term]
    let evaluated ← if kind == 0 || kind == 3 then
        mkAppM (if kind == 0 then ``BVNatFold.eval_selection else ``BVIntFold.eval_selection)
          #[state.assignment, widths, guards, rows, fallback.term, present, values,
            arguments[3]!, guardProof, rowProof, fallback.proof]
      else
        mkAppM (if kind == 1 then ``BVFold.eval_selectionBool else ``BVFold.eval_selectionList)
          #[state.assignment, items, guards, rows, fallback.term, present, values,
            arguments[3]!, guardProof, rowProof, fallback.proof]
    let layout ← mkAppM ``Slots.getD_toList
      #[view.slots, arguments[2]!, arguments[3]!, unused]
    let context ← withLocalDeclD `values (← inferType arguments[1]!) fun values => do
      mkLambdaFVars #[values] (← mkAppM ``List.getD #[values, arguments[2]!, arguments[3]!])
    let bridge ← mkAppM ``Eq.trans
      #[layout, ← mkAppM ``congrArg #[context, view.proof]]
    let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
      else pure bridge
    return some (← finish source ⟨term, ← mkAppM ``Eq.trans #[evaluated, bridge]⟩ kind)
  catch ex =>
    trace[lynth.word] "list read: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def observedListRead? (recur : Reifiers) (source : Expr)
    (kind : Nat) : M (Option Word) := do
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let some (lowered, equality) ← ListReadMeta.lower? source state.bits.fvarId!
      | return none
    let result ← match kind with
      | 0 => recur.natural lowered
      | 1 => recur.boolean lowered
      | 3 => recur.integer lowered
      | _ => recur.vector lowered
    let bridge ← if kind == 1 then
        mkAppM ``congrArg #[mkConst ``BitVec.ofBool, equality]
      else pure equality
    return some (← finish source
      { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } kind)
  catch ex =>
    trace[lynth.word] "observed list read: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def finiteSetCard? (recur : Reifiers) (source : Expr) : M (Option Word) := do
  unless source.isAppOfArity ``Finset.card 2 do return none
  let arguments := source.getAppArgs
  let values := arguments[1]!
  let checkpoint ← Meta.saveState
  let index? ← try pure (some (← Lynth.Finite.IndexMeta.derive arguments[0]!)) catch _ =>
    checkpoint.restore
    pure none
  let some index := index? | do
    let primary := (← get).bits.fvarId!
    let some support ← FinsetSupportMeta.derive? values primary | return none
    let (predicate, correct) ← withLocalDeclD `value arguments[0]! fun value => do
      let membership ← mkAppM ``Membership.mem #[values, value]
      let reflected ← Lynth.Finite.Procedure.reflectPropRuntime membership (some primary)
        (some fun type => Lynth.Finite.IndexMeta.derive type)
      return (← mkLambdaFVars #[value] reflected.value, ← mkLambdaFVars #[value] reflected.proof)
    let equation ← mkAppM ``FinsetSupport.cardinality
      #[values, support.support, support.bounded, predicate, correct]
    let some (_, _, length) := (← inferType equation).eq?
      | throwError "word: finite set support cardinality is not an equality"
    let result ← recur.natural length
    let proof ← mkAppM ``Eq.trans #[result.proof, ← mkAppM ``Eq.symm #[equation]]
    return some (← finish source { result with proof } 0)
  let elements ← mkAppM ``Index.elements #[index]
  let predicate ← withLocalDeclD `value arguments[0]! fun value => do
    mkLambdaFVars #[value] (← mkDecide (← mkAppM ``Membership.mem #[values, value]))
  let selected ← mkAppM ``List.filter #[predicate, elements]
  let length ← mkAppM ``List.length #[selected]
  let result ← recur.natural length
  let bridge ← mkAppM ``Eq.symm #[← mkAppM ``Index.card_eq_filter #[index, values]]
  return some (← finish source
    { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 0)

private def opaqueApplication (function : Expr) : MetaM Bool := do
  let function ← withOptions (fun options => smartUnfolding.set options false) do
    whnf function
  if function.isLambda then return false
  if let some name := function.getAppFn.constName? then
    if (← getMatcherInfo? name).isSome || isCasesOnLike (← getEnv) name then return false
    if (← getEnv).find? name matches some (.recInfo _) then return false
  return true

private def canonicalNatural? (recur : Reifiers) (source expanded : Expr) : M (Option Word) := do
  let some (normalized, equality) ← GuardedNormalizeMeta.normalize?
      expanded (some (← get).bits.fvarId!) | return none
  let equality ← mkExpectedTypeHint equality (← mkEq source normalized)
  let result ← recur.natural normalized
  let proof ← mkAppM ``Eq.trans #[result.proof, ← mkAppM ``Eq.symm #[equality]]
  return some { result with proof }

private def tableOrdinal (recur : Reifiers) (chosen : Expr) : M Word := do
  let source ← mkAppM ``Fin.val #[chosen]
  if let some (_, expanded, _) := (← whnf chosen).app3? ``Fin.mk then
    if let some result ← canonicalNatural? recur source expanded then return result
  recur.natural source

private def guardedValue? (source : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let exposed ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred source fun value => pure (!value.isAppOf ``Guarded.value)
  unless exposed.isAppOf ``Guarded.value do return none
  let args := exposed.getAppArgs
  if args.size < 4 then return none
  let mut guarded := args[1]!
  let mut raw := args[2]!
  let mut valid := args[3]!
  for argument in args.extract 4 args.size do
    let function ← withOptions (fun options => smartUnfolding.set options false) do
      whnfHeadPred guarded fun value => pure (!value.isAppOf ``Guarded.function)
    unless function.isAppOf ``Guarded.function do return none
    guarded := function.getAppArgs.back!
    raw := mkApp raw argument
    valid := mkApp valid argument
  return some (guarded, raw, valid)

private partial def guardedFiniteIndex? (guarded : Expr) : MetaM (Option Expr) :=
    withTransparency .default do
  let guarded ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred guarded fun value => pure
      (!(value.isAppOf ``Guarded.byFiniteIndex || GuardedNormalizeMeta.primitive value))
  if guarded.isAppOfArity ``Guarded.byFiniteIndex 2 then
    return some guarded.getAppArgs.back!
  if guarded.isAppOfArity ``Guarded.fin 1 then
    return some (← mkAppM ``Index.fin #[guarded.getAppArgs[0]!])
  if guarded.isAppOfArity ``Guarded.equiv 4 then
    let arguments := guarded.getAppArgs
    if let some index ← guardedFiniteIndex? arguments[2]! then
      return some (← mkAppM ``Index.transport #[index, arguments[3]!])
  return none

private def indexedGuardedValue? (source : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some (guarded, raw, valid) ← guardedValue? source | return none
  let some index ← guardedFiniteIndex? guarded | return none
  return some (guarded, index, raw, valid)

private def reifiedFamily (source : Expr) (kind : Nat) (compute : M Word) : M Word := do
  let state ← get
  let view? ← ExprFamilyMeta.prepare source state.roots
  if let some view := view? then
    for previous in state.encodings do
      if previous.kind != kind || previous.head != source.getAppFn.constName? then continue
      let checkpoint ← Meta.saveState
      try
        if let some (term, proof) ← ExprFamilyMeta.rebase?
            previous.view view previous.word.term previous.word.proof then
          let result ← finish source ⟨term, proof⟩ kind
          tracePhase "reification.family.reused"
          return result
      catch _ =>
        checkpoint.restore
        set state
  let result ← compute
  if let some view := view? then
    let family := EncodedFamily.mk kind source.getAppFn.constName? view result
    modify fun context => { context with encodings := context.encodings.push family }
  return result

private def encodedArgument (recur : Reifiers) (argument : Expr) : M (Expr × Word) := do
  let provenance? ← guardedValue? argument
  let (codec, guarded?) ← recur.presentation (← inferType argument) (provenance?.map (·.1))
  let source ← mkAppM ``BVEncodedTable.word #[codec, argument]
  if let some guarded := guarded? then
    let encoded ← mkAppM ``Guarded.encode #[guarded, argument]
    let normalization? ← if let some (_, raw, valid) := provenance? then do
        let checkpoint ← Meta.saveState
        try
          let law ← GuardedNormalizeMeta.derive guarded
          let equality ← mkExpectedTypeHint (mkApp2 law raw valid) (← mkEq encoded raw)
          checkWithKernel equality
          pure (some (raw, equality))
        catch _ =>
          checkpoint.restore
          GuardedNormalizeMeta.normalize? encoded (some (← get).bits.fvarId!)
      else GuardedNormalizeMeta.normalize? encoded (some (← get).bits.fvarId!)
    let raw := normalization?.map (·.1) |>.getD encoded
    let rawCodec ← mkAppM ``Guarded.codec #[guarded]
    let packed ← mkAppM ``BVInput.pack #[← mkAppM ``Codec.encode #[rawCodec, raw]]
    let result ← recur.vector packed
    let proof ← if let some (_, equality) := normalization? then do
        let function ← withLocalDeclD `raw (← inferType raw) fun value => do
          mkLambdaFVars #[value]
            (← mkAppM ``BVInput.pack #[← mkAppM ``Codec.encode #[rawCodec, value]])
        let bridge ← mkAppM ``congrArg #[function, ← mkAppM ``Eq.symm #[equality]]
        mkAppM ``Eq.trans #[result.proof, bridge]
      else pure result.proof
    return (codec, ← finish source { result with proof } 2)
  let packed ← mkAppM ``BVInput.pack #[← mkAppM ``Codec.encode #[codec, argument]]
  return (codec, ← finish source (← recur.vector packed) 2)

private def encodedApplication (recur : Reifiers) (source argument index context : Expr)
    (kind : Nat) (encoding? : Option (Expr × Word) := none) : M Word := do
  let state ← get
  let (codec, encoded) ← match encoding? with
    | some value => pure value
    | none => encodedArgument recur argument
  let size ← mkAppM ``Index.size #[index]
  let (widths, rows, connected) ← withLocalDeclD `i (finTyExpr size) fun i => do
    let item ← mkAppM ``Index.get #[index, i]
    let value := mkApp context item
    let row ← match kind with
      | 0 => recur.natural value
      | 1 => recur.boolean value
      | 3 => recur.integer value
      | _ => recur.vector value
    return (← mkLambdaFVars #[i] (← row.width), ← mkLambdaFVars #[i] row.term,
      ← mkLambdaFVars #[i] row.proof)
  let (term, proof) ← if kind == 0 || kind == 3 then do
      let term ← mkAppM (if kind == 0 then ``BVEncodedTable.natural else ``BVEncodedTable.integer)
        #[codec, index, encoded.term, widths, rows]
      let proof ← mkAppM
        (if kind == 0 then ``BVEncodedTable.eval_natural else ``BVEncodedTable.eval_integer)
        #[state.assignment, codec, index, encoded.term, argument, widths, rows,
          context, encoded.proof, connected]
      pure (term, proof)
    else do
      let term ← mkAppM (if kind == 1 then ``BVEncodedTable.boolean else ``BVEncodedTable.vector)
        #[codec, index, encoded.term, rows]
      let proof ← mkAppM
        (if kind == 1 then ``BVEncodedTable.eval_boolean else ``BVEncodedTable.eval_vector)
        #[state.assignment, codec, index, encoded.term, argument, rows,
          context, encoded.proof, connected]
      pure (term, proof)
  finish source ⟨term, proof⟩ kind

private def indexedApplication? (recur : Reifiers) (source argument context : Expr)
    (kind : Nat) : M (Option Word) := do
  let some (guarded, index, raw, valid) ← indexedGuardedValue? argument | return none
  if guarded.containsFVar (← get).bits.fvarId! then return none
  let fallback ← mkAppOptM ``default #[some (← inferType source), none]
  let observe ← mkAppM ``Index.observe #[index, context, fallback]
  let lowered := mkApp observe raw
  let rawIndex ← recur.index (← inferType raw)
  let rawCodec ← mkAppM ``Guarded.codec #[guarded]
  let packed ← mkAppM ``BVInput.pack #[← mkAppM ``Codec.encode #[rawCodec, raw]]
  let encoded ← recur.vector packed
  let encodedSource ← mkAppM ``BVEncodedTable.word #[rawCodec, raw]
  let encoded ← finish encodedSource encoded 2
  let result ← encodedApplication recur lowered raw rawIndex observe kind
    (some (rawCodec, encoded))
  let equality ← mkAppM ``Guarded.observe_byFiniteIndex
    #[index, context, fallback, raw, valid]
  let equality ← mkExpectedTypeHint equality (← mkEq source lowered)
  checkWithKernel equality
  let bridge ← mkAppM ``Eq.symm #[equality]
  let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    else pure bridge
  return some (← finish source
    { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } kind)

@[noinline] private partial def finiteApplication (recur : Reifiers) (source : Expr)
    (kind : Nat := 1) (onlyIndexed : Bool := false) : M (Option Word) := do
  let s ← get
  let hasIndexed := hasIndexedValue source
  if onlyIndexed && !hasIndexed then return none
  let indexed (argument : Expr) : MetaM Bool := do
    if !hasIndexed then return false
    unless (argument.find? (·.isAppOf ``Guarded.value)).isSome do return false
    return (← indexedGuardedValue? argument).isSome
  let presented (argument : Expr) : MetaM Bool := do
    unless (argument.find? (·.isAppOf ``Guarded.value)).isSome do return false
    return (← guardedValue? argument).isSome
  let some (argument, index, context) ← ApplicationMeta.select? source s.bits
      s.activeApplications kind onlyIndexed recur.index indexed presented opaqueApplication
    | return none
  let size ← mkAppM ``Index.size #[index]
  if let some n ← getNatValue? (← whnf size) then
    if (n == 0 && !hasIndexed) || n > Lynth.FinSearch.Detect.maxCells then return none
  let active := (← get).activeApplications
  modify fun state => { state with activeApplications := active.insert argument }
  let operation : M (Option Word) := do
    if hasIndexed then
      let before ← get
      let checkpoint ← Meta.saveState
      try
        if let some result ← indexedApplication? recur source argument context kind then
          return some result
      catch _ =>
        checkpoint.restore
        set before
    -- A represented value already supplies its encoding and validity proof.
    -- Recovering a semantic ordinal can return to the same dependent eliminator.
    if (← guardedValue? argument).isSome then
      tracePhase "application.encoded.direct"
      return some (← encodedApplication recur source argument index context kind)
    let before ← get
    let checkpoint ← Meta.saveState
    try
      let chosen ← mkAppM ``Index.find #[index, argument]
      let ordinal ← tableOrdinal recur chosen
      let (widths, rows, values, connected) ← withLocalDeclD `i (finTyExpr size) fun i => do
        let item ← mkAppM ``Index.get #[index, i]
        let value := mkApp context item
        let reflected ← match kind with
          | 0 => recur.natural value
          | 1 => recur.boolean value
          | 3 => recur.integer value
          | _ => recur.vector value
        return (← mkLambdaFVars #[i] (← reflected.width), ← mkLambdaFVars #[i] reflected.term,
          ← mkLambdaFVars #[i] value, ← mkLambdaFVars #[i] reflected.proof)
      let (term, proof) ← if kind == 0 || kind == 3 then do
          let term ← mkAppM (if kind == 0 then ``BVTable.natural else ``BVTable.integer)
            #[widths, rows, ordinal.term]
          let proof ← mkAppM (if kind == 0 then ``BVTable.eval_natural else ``BVTable.eval_integer)
            #[s.assignment, widths, rows, values, ordinal.term, chosen, ordinal.proof, connected]
          pure (term, proof)
        else do
          let term ← mkAppM (if kind == 1 then ``BVWord.table else ``BVTable.vector) #[rows, ordinal.term]
          let proof ← mkAppM (if kind == 1 then ``BVWord.eval_table else ``BVTable.eval_vector)
            #[s.assignment, rows, values, ordinal.term, chosen, ordinal.proof, connected]
          pure (term, proof)
      let inverse ← mkAppM ``Index.inverse #[index, argument]
      let bridge ← mkAppM ``congrArg #[context, inverse]
      let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
        else pure bridge
      let result ← finish source ⟨term, ← mkAppM ``Eq.trans #[proof, bridge]⟩ kind
      return some result
    catch _ =>
      checkpoint.restore
      set before
      tracePhase "application.encoded"
      return some (← encodedApplication recur source argument index context kind)
  try
    operation
  finally
    modify fun state => { state with activeApplications := active }

private def exposedApplication? (recur : Reifiers) (source : Expr) (kind : Nat) :
    M (Option Word) := do
  let before ← get
  let checkpoint ← Meta.saveState
  try
    let expanded ← ComputationMeta.expand source before.bits.fvarId!
    if expanded != source then
      if let some result ← finiteApplication recur expanded kind then
        return some (← finish source result kind)
  catch exception =>
    trace[lynth.word] "expanded application: {exception.toMessageData}"
  checkpoint.restore
  set before
  return none

@[noinline] private def listEquality? (recur : Reifiers)
    (source proposition decision left right : Expr) : M (Option Word) := do
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let leftView ← SlotsMeta.reify state.bits.fvarId! left
    let rightView ← SlotsMeta.reify state.bits.fvarId! right
    let value ← mkAppM ``Slots.equal #[leftView.slots, rightView.slots]
    let type ← inferType left
    let comparison ← withLocalDeclD `left type fun a =>
      withLocalDeclD `right type fun b => do
        mkLambdaFVars #[a, b] (← mkEq a b)
    let equality ← mkAppM ``congrArg₂ #[comparison, leftView.proof, rightView.proof]
    let connected ← mkAppM ``Iff.trans
      #[← mkAppM ``Slots.equal_correct #[leftView.slots, rightView.slots],
        ← mkAppM ``Eq.to_iff #[equality]]
    let result ← recur.boolean value
    let bridge ← mkAppOptM ``Reflection.decision_equal
      #[some proposition, some decision, some value, some connected]
    let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    return some (← finish source
      { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1)
  catch ex =>
    trace[lynth.word] "list equality: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def transport? (recur : Reifiers) (source : Expr) (kind : Nat) : M (Option Word) := do
  let some (normalized, equality) ← TransportMeta.normalize? source | return none
  let result ← match kind with
    | 0 => recur.natural normalized
    | 1 => recur.boolean normalized
    | 3 => recur.integer normalized
    | _ => recur.vector normalized
  let bridge ← mkAppM ``Eq.symm #[equality]
  let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    else pure bridge
  return some (← finish source { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } kind)

@[noinline] private def metadataDependent? (recur : Reifiers) (source : Expr)
    (kind : Nat) : M (Option Word) := do
  unless source.isAppOfArity ``dite 5 do return none
  let arguments := source.getAppArgs
  let state ← get
  if arguments[1]!.containsFVar state.bits.fvarId! ||
      arguments[2]!.containsFVar state.bits.fvarId! then return none
  let environment ← getEnv
  if (arguments[2]!.find? fun value =>
      value.getAppFn.constName?.any (Lean.isNoncomputable environment ·)).isSome then return none
  let checkpoint ← Meta.saveState
  try
    let decision ← whnf arguments[2]!
    let chosen? := if decision.isAppOf ``Decidable.isTrue then
        some (mkApp arguments[3]! decision.getAppArgs.back!)
      else if decision.isAppOf ``Decidable.isFalse then
        some (mkApp arguments[4]! decision.getAppArgs.back!)
      else none
    if let some chosen := chosen? then
      let result ← match kind with
        | 0 => recur.natural chosen
        | 1 => recur.boolean chosen
        | 3 => recur.integer chosen
        | _ => recur.vector chosen
      return some (← finish source result kind)
    let packed := kind == 0 || kind == 3
    let target ← if packed then mkAppM ``Sigma #[mkConst ``BVExpr]
      else if kind == 1 then pure (mkApp (mkConst ``BVExpr) (mkNatLit 1))
      else do
        let some width ← bitvecWidth arguments[0]! | throwError "word: vector choice expected"
        pure (mkApp (mkConst ``BVExpr) width)
    let unpack (value : Expr) : MetaM Expr :=
      if packed then mkAppM ``Sigma.snd #[value] else pure value
    let branch (condition function : Expr) : M (Expr × Expr × Nat) :=
      withLocalDeclD `proof condition fun proof => do
        let result ← match kind with
          | 0 => recur.natural (mkApp function proof)
          | 1 => recur.boolean (mkApp function proof)
          | 3 => recur.integer (mkApp function proof)
          | _ => recur.vector (mkApp function proof)
        let value ← if packed then
            mkAppOptM ``Sigma.mk
              #[some natTy, some (mkConst ``BVExpr), some (← result.width), some result.term]
          else pure result.term
        return (← mkLambdaFVars #[proof] value, ← mkLambdaFVars #[proof] result.proof,
          (← get).nodes)
    let (yes, correctYes, count) ← branch arguments[1]! arguments[3]!
    set { state with nodes := count }
    let (no, correctNo, count) ← branch (← mkAppM ``Not #[arguments[1]!]) arguments[4]!
    set { state with nodes := count }
    let program ← mkAppOptM ``dite
      #[some target, some arguments[1]!, some arguments[2]!, some yes, some no]
    let observe ← withLocalDeclD `program target fun program => do
      let evaluated ← mkAppM ``BVExpr.eval #[state.assignment, ← unpack program]
      let value ← if kind == 0 then mkAppM ``BitVec.toNat #[evaluated]
        else if kind == 3 then mkAppM ``BitVec.toInt #[evaluated] else pure evaluated
      mkLambdaFVars #[program] value
    let convert ← if kind == 1 then pure (mkConst ``BitVec.ofBool)
      else withLocalDeclD `value arguments[0]! fun value => mkLambdaFVars #[value] value
    let proof ← mkAppOptM ``dependentChoice
      #[some target, some arguments[0]!, none, some observe, some convert,
        some arguments[1]!, some arguments[2]!, some yes, some no,
        some arguments[3]!, some arguments[4]!, some correctYes, some correctNo]
    return some (← finish source ⟨← unpack program, proof⟩ kind)
  catch ex =>
    trace[lynth.word] "metadata dependent choice: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def metadataCase? (recur : Reifiers) (source : Expr) (kind : Nat)
    (openHelpers : Bool := false) : M (Option Word) := do
  if let some result ← metadataDependent? recur source kind then return some result
  tracePhase s!"case.begin.kind={kind}.helpers={openHelpers}.hash={hash source}"
  if openHelpers && (← isTracingEnabledFor `lynth.word.steps) then
    IO.eprintln s!"[word.case.source] {← ppExpr source}"
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let independent ← CaseMeta.discardUnused source state.bits.fvarId!
    let some discriminant ← CaseMeta.find? independent (some state.bits.fvarId!) openHelpers
      | return none
    let discriminantType ← whnf (← inferType discriminant.value)
    if discriminantType.isConstOf ``Bool then return none
    for localId in (Lean.collectFVars {} source).fvarIds do
      let type ← inferType (mkFVar localId)
      if (type.find? fun value => value == discriminant.value).isSome then return none
    let packed := kind == 0 || kind == 3
    let target ← if packed then mkAppM ``Sigma #[mkConst ``BVExpr]
      else if kind == 1 then pure (mkApp (mkConst ``BVExpr) (mkNatLit 1))
      else do
        let some width ← bitvecWidth (← inferType source) | throwError "word: vector expected"
        pure (mkApp (mkConst ``BVExpr) width)
    let unpack (value : Expr) : MetaM Expr :=
      if packed then mkAppM ``Sigma.snd #[value] else pure value
    let specification (source value : Expr) : MetaM Expr := do
      let value ← mkAppM ``BVExpr.eval #[state.assignment, ← unpack value]
      match kind with
      | 0 => mkEq (← mkAppM ``BitVec.toNat #[value]) source
      | 3 => mkEq (← mkAppM ``BitVec.toInt #[value]) source
      | 1 => mkEq value (← mkAppM ``BitVec.ofBool #[source])
      | _ => mkEq value source
    let result ← CaseMeta.translate source discriminant target specification fun branch => do
      let result ← match kind with
        | 0 => recur.natural branch
        | 1 => recur.boolean branch
        | 3 => recur.integer branch
        | _ => recur.vector branch
      let value ← if packed then
          mkAppOptM ``Sigma.mk #[some natTy, some (mkConst ``BVExpr),
            some (← result.width), some result.term]
        else pure result.term
      return ⟨value, result.proof⟩
    let result ← finish source ⟨← unpack result.value, result.proof⟩ kind
    return some result
  catch ex =>
    trace[lynth.word] "metadata case: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

private partial def metadataListCandidate? (source : Expr) (primary : FVarId) : MetaM (Option Expr) := do
  if source.hasLooseBVars || source.isFVar then return none
  if ← isProof source then return none
  if ← isType source then return none
  let type ← whnf (← inferType source)
  if type.isAppOfArity ``List 1 && !type.containsFVar primary && !source.containsFVar primary then
    return some source
  match source with
  | .app function argument =>
    if let some candidate ← metadataListCandidate? argument primary then return some candidate
    metadataListCandidate? function primary
  | .mdata _ body | .proj _ _ body => metadataListCandidate? body primary
  | _ => return none

/-- Stage pure collection arguments before constructing row callbacks, keeping
metadata traversal outside the generated inner loops. -/
@[noinline] private def metadataCollection? (recur : Reifiers) (source : Expr) (kind : Nat) : M (Option Word) := do
  let state ← get
  let some candidate ← metadataListCandidate? source state.bits.fvarId! | return none
  -- A collection mentioned by an existing local index type cannot be replaced
  -- with an arbitrary list without also transporting that index.
  for fvar in (Lean.collectFVars {} source).fvarIds do
    let type ← inferType (mkFVar fvar)
    if (type.find? fun value => value == candidate).isSome then return none
  let checkpoint ← Meta.saveState
  try
    let (result, count) ← withLocalDeclD `metadataValues (← inferType candidate) fun metadata => do
      let staged := source.replace fun e => if e == candidate then some metadata else none
      checkWithKernel staged
      let result ← match kind with
        | 0 => recur.natural staged
        | 1 => recur.boolean staged
        | 3 => recur.integer staged
        | _ => recur.vector staged
      let function ← mkLambdaFVars #[metadata] result.term
      let name ← mkAuxDeclName `_lynth_collection
      let function ← mkAuxDefinitionFor name function (zetaDelta := true)
      match Lean.Compiler.setInlineAttribute (← getEnv) name .noinline with
      | .ok environment => setEnv environment
      | .error message => throwError "{message}"
      let proof ← mkLambdaFVars #[metadata] result.proof
      let proof ← mkAuxTheorem (← inferType proof) proof
        (zetaDelta := true) (kind? := `lynth_collection_correct)
      return (Word.mk (mkApp function candidate) (mkApp proof candidate), (← get).nodes)
    set { state with nodes := count }
    return some (← finish source result kind)
  catch ex =>
    trace[lynth.word] "collection staging: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

private structure Domain where
  codec : Expr
  decode : Expr
  total : Expr

private partial def index (ty : Expr) : MetaM (Nat × Expr) := do
  let ty ← whnf ty
  if let some n ← Lynth.Finite.Procedure.finBound ty then
    return (n, ← mkAppM ``Equiv.refl #[ty])
  if let some (a, b) := ty.app2? ``Prod then
    let (n, ea) ← index a
    let (m, eb) ← index b
    return (n * m, ← mkAppM ``productIndex #[ea, eb])
  throwError "word: index type has no finite representation {ty}"

private def Domain.width (layout : Domain) : MetaM Expr := do
  whnf (← mkAppM ``Codec.width #[layout.codec])

private def reflexiveTotal (codec decode : Expr) : MetaM Expr := do
  let width ← whnf (← mkAppM ``Codec.width #[codec])
  withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
    let value ← mkAppM ``Codec.decode #[codec, bits]
    let expected ← mkEq value (← mkAppM ``Option.some #[mkApp decode bits])
    mkLambdaFVars #[bits] (← mkExpectedTypeHint (← mkEqRefl value) expected)

private partial def domainCore (resolve : Expr → MetaM Expr) (ty : Expr)
    (ancestors : List Expr := []) : MetaM Domain := do
  let ty ← whnf ty
  if ancestors.contains ty then throwError "word: recursive datatype has no finite bound"
  let ancestors := ty :: ancestors
  if ty.isConstOf ``Bool then
    let codec := mkConst ``Codec.bool
    let decode ← withLocalDeclD `bits (← mkArrow (finTy 1) boolTy) fun bits => do
      mkLambdaFVars #[bits] (mkApp bits (← Lynth.Finite.Procedure.finLit 1 0))
    return ⟨codec, decode, ← reflexiveTotal codec decode⟩
  if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then
    let codec := mkConst ``Codec.unit
    let decode ← withLocalDeclD `bits (← mkArrow (finTy 0) boolTy) fun bits =>
      mkLambdaFVars #[bits] (mkConst ``Unit.unit)
    return ⟨codec, decode, ← reflexiveTotal codec decode⟩
  if let some n := ty.app1? ``Fin then
    let n ← whnf n
    let value? ← getNatValue? n
    let n := value?.map mkNatLit |>.getD n
    let codec ← mkAppOptM ``Codec.finBinary #[some n, none]
    let width ← whnf (← mkAppM ``Codec.width #[codec])
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
      let encoded ← mkAppM ``Codec.decode #[codec, bits]
      let value ← mkAppM ``Option.get #[encoded, ← mkEqRefl (mkConst ``Bool.true)]
      mkLambdaFVars #[bits] value
    return ⟨codec, decode, ← reflexiveTotal codec decode⟩
  if let some n ← bitvecWidth ty then
    let codec ← mkAppM ``Codec.bitvec #[n]
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr n) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``BVInput.pack #[bits])
    return ⟨codec, decode, ← reflexiveTotal codec decode⟩
  if let some (element, size) := ty.app2? ``Vector then
    let raw ← domainCore resolve (← mkArrow (finTyExpr size) element) ancestors
    let equivalence ← mkAppOptM ``vectorEquiv #[some element, some size]
    let codec ← mkAppM ``Codec.equiv #[raw.codec, equivalence]
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``Equiv.toFun #[equivalence, mkApp raw.decode bits])
    let total ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``Codec.equiv_total
        #[raw.codec, equivalence, raw.decode, raw.total, bits])
    return ⟨codec, decode, total⟩
  if let some element := ty.app1? ``Finset then
    let index ← Lynth.Finite.IndexMeta.derive element
    let codec ← mkAppM ``Codec.finset #[index]
    let width ← mkAppM ``Codec.width #[codec]
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
      let predicate ← withLocalDeclD `value element fun value => do
        mkLambdaFVars #[value] (mkApp bits (← mkAppM ``Index.find #[index, value]))
      mkLambdaFVars #[bits] (← mkAppM ``Index.selectFinset #[index, predicate])
    return ⟨codec, decode, ← reflexiveTotal codec decode⟩
  if let some (a, b) := ty.app2? ``Prod then
    let x ← domainCore resolve a ancestors
    let y ← domainCore resolve b ancestors
    let codec ← mkAppM ``Codec.prod #[x.codec, y.codec]
    let width ← whnf (← mkAppM ``Codec.width #[codec])
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
      let left ← withLocalDeclD `i (finTyExpr (← x.width)) fun i => do
        mkLambdaFVars #[i] (mkApp bits (← mkAppM ``Fin.castAdd #[← y.width, i]))
      let right ← withLocalDeclD `i (finTyExpr (← y.width)) fun i => do
        mkLambdaFVars #[i] (mkApp bits (← mkAppM ``Fin.natAdd #[← x.width, i]))
      mkLambdaFVars #[bits] (← mkAppM ``Prod.mk #[mkApp x.decode left, mkApp y.decode right])
    let total ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``Codec.prod_total
        #[x.codec, y.codec, x.decode, y.decode, x.total, y.total, bits])
    return ⟨codec, decode, total⟩
  if let some (a, b) := ty.app2? ``Sum then
    let x ← domainCore resolve a ancestors
    let y ← domainCore resolve b ancestors
    let codec ← mkAppM ``Codec.sum #[x.codec, y.codec]
    let width ← whnf (← mkAppM ``Codec.width #[codec])
    let decode ← mkAppM ``decodeSum #[x.decode, y.decode]
    let total ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``Codec.sum_total
        #[x.codec, y.codec, x.decode, y.decode, x.total, y.total, bits])
    return ⟨codec, decode, total⟩
  if let some payload := ty.app1? ``Option then
    let raw ← domainCore resolve (← mkAppM ``Sum #[mkConst ``Unit, payload]) ancestors
    let equivalence ← mkAppOptM ``optionSum #[some payload]
    let codec ← mkAppM ``Codec.equiv #[raw.codec, equivalence]
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``Equiv.toFun #[equivalence, mkApp raw.decode bits])
    let total ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
      mkLambdaFVars #[bits] (← mkAppM ``Codec.equiv_total
        #[raw.codec, equivalence, raw.decode, raw.total, bits])
    return ⟨codec, decode, total⟩
  if let .forallE name argument body info := ty then
    if body.hasLooseBVars then
      let some n ← Lynth.Finite.Procedure.finBound argument
        | throwError "word: dependent function index needs a finite ordinal representation"
      let family := mkLambda name info argument body
      if n == 0 then
        let codec ← mkAppM ``Codec.piEmpty #[family]
        let decode ← withLocalDeclD `bits (← mkArrow (finTy 0) boolTy) fun bits => do
          let value ← withLocalDeclD name argument fun i => do
            mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some (mkApp family i), some i])
          mkLambdaFVars #[bits] value
        return ⟨codec, decode, ← reflexiveTotal codec decode⟩
      let leadingType ← withLocalDeclD name (finTy (n - 1)) fun i => do
        mkForallFVars #[i] (mkApp family (← mkAppM ``Fin.castSucc #[i]))
      let last := mkApp family (← mkAppM ``Fin.last #[mkNatLit (n - 1)])
      let raw ← domainCore resolve (← mkAppM ``Prod #[leadingType, last]) ancestors
      let equivalence ← mkAppM ``tupleEquiv #[family]
      let codec ← mkAppM ``Codec.equiv #[raw.codec, equivalence]
      let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
        mkLambdaFVars #[bits] (← mkAppM ``Equiv.toFun #[equivalence, mkApp raw.decode bits])
      let total ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
        mkLambdaFVars #[bits] (← mkAppM ``Codec.equiv_total
          #[raw.codec, equivalence, raw.decode, raw.total, bits])
      return ⟨codec, decode, total⟩
    let indices ← resolve argument
    let size ← mkAppM ``Index.size #[indices]
    if (← getNatValue? (← whnf size)) == some 0 then
      let empty ← mkExpectedTypeHint (← mkEqRefl (mkNatLit 0)) (← mkEq size (mkNatLit 0))
      let codec ← mkAppOptM ``Codec.emptyFunction
        #[some argument, some body, some indices, some empty]
      let decode ← withLocalDeclD `bits (← mkArrow (finTy 0) boolTy) fun bits => do
        let raw ← mkAppM ``Codec.decode #[codec, bits]
        mkLambdaFVars #[bits] (← mkAppM ``Option.get #[raw, ← mkEqRefl (mkConst ``Bool.true)])
      return ⟨codec, decode, ← reflexiveTotal codec decode⟩
    let field ← domainCore resolve body ancestors
    let codec ← mkAppM ``Codec.byIndex #[indices, field.codec, field.decode, field.total]
    let width ← whnf (← mkAppM ``Codec.width #[codec])
    let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
      let raw ← mkAppM ``Codec.decode #[codec, bits]
      let value ← mkAppM ``Option.get #[raw, ← mkEqRefl (mkConst ``Bool.true)]
      mkLambdaFVars #[bits] value
    return ⟨codec, decode, ← reflexiveTotal codec decode⟩
  let view? ← try pure (some (← Lynth.Finite.StructureMeta.derive ty)) catch _ => pure none
  if let some view := view? then
    unless ← isDefEq view.representation ty do
      let raw ← domainCore resolve view.representation ancestors
      let codec ← mkAppM ``Codec.equiv #[raw.codec, view.equivalence]
      let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
        mkLambdaFVars #[bits] (← mkAppM ``Equiv.toFun #[view.equivalence, mkApp raw.decode bits])
      let total ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
        mkLambdaFVars #[bits] (← mkAppM ``Codec.equiv_total
          #[raw.codec, view.equivalence, raw.decode, raw.total, bits])
      return ⟨codec, decode, total⟩
  if let some name := ty.getAppFn.constName? then
    if (← getEnv).find? name matches some (.inductInfo _) then
      unless ← isEnumType name do
        let view ← Lynth.Finite.DatatypeMeta.derive ty
        let raw ← domainCore resolve view.representation ancestors
        let codec ← mkAppM ``Codec.equiv #[raw.codec, view.equivalence]
        let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
          mkLambdaFVars #[bits] (← mkAppM ``Equiv.toFun #[view.equivalence, mkApp raw.decode bits])
        let total ← withLocalDeclD `bits (← mkArrow (finTyExpr (← raw.width)) boolTy) fun bits => do
          mkLambdaFVars #[bits] (← mkAppM ``Codec.equiv_total
            #[raw.codec, view.equivalence, raw.decode, raw.total, bits])
        return ⟨codec, decode, total⟩
  let indices ← Lynth.Finite.IndexMeta.derive ty
  let n ← Lynth.Finite.IndexMeta.size indices
  if n == 0 then throwError "word: empty constructor type"
  let size ← mkAppM ``Index.size #[indices]
  let positive ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, size])
  let nonzero ← mkAppM ``Index.nonzero #[indices, positive]
  let codec ← mkAppOptM ``Codec.index #[some ty, some indices, some nonzero]
  let width ← whnf (← mkAppM ``Codec.width #[codec])
  let decode ← withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
    let raw ← mkAppM ``Codec.decode #[codec, bits]
    mkLambdaFVars #[bits] (← mkAppM ``Option.get #[raw, ← mkEqRefl (mkConst ``Bool.true)])
  return ⟨codec, decode, ← reflexiveTotal codec decode⟩

private partial def noncomputableData (source : Expr) : MetaM Bool := do
  if !source.hasLooseBVars then
    if ← isProof source then return false
    if ← isType source then return false
  match source with
  | .const name _ =>
    let environment ← getEnv
    if let some replacement ← Lean.Compiler.CSimp.replaceConstant? environment source then
      return ← noncomputableData replacement
    if Lean.isExtern environment name ||
        (Lean.Compiler.getImplementedBy? environment name).isSome then return false
    return Lean.isNoncomputable environment name
  | .app function argument =>
    if ← noncomputableData function then return true
    noncomputableData argument
  | .lam name type body info =>
    withLocalDecl name info type fun value => noncomputableData (body.instantiate1 value)
  | .letE name type value body _ =>
    if ← noncomputableData value then return true
    withLetDecl name type value fun value => noncomputableData (body.instantiate1 value)
  | .mdata _ body => noncomputableData body
  | .proj _ _ value => noncomputableData value
  | _ => return false

private def boolBinary (source op : Expr) (a b : Word) (x y : Expr) : M Word := do
  let state ← get
  let staged (operation : Expr) (word : Word) (value : Expr) : M Word := do
    let delayed ← withLocalDeclD `unit (mkConst ``Unit) fun unit =>
      mkLambdaFVars #[unit] word.term
    let delayed ← mkAppM ``Thunk.mk #[delayed]
    let term ← mkAppM ``BVWord.hostUnary #[operation, delayed]
    let proof ← mkAppM ``BVWord.eval_hostUnary
      #[state.assignment, operation, word.term, value, word.proof]
    finish source ⟨term, proof⟩ 1
  if !op.containsFVar state.bits.fvarId! then
    if !x.containsFVar state.bits.fvarId! && !(← noncomputableData x) then
      return ← staged (mkApp op x) b y
    if !y.containsFVar state.bits.fvarId! && !(← noncomputableData y) then
      let operation ← withLocalDeclD `value boolTy fun value =>
        mkLambdaFVars #[value] (mkApp2 op value y)
      return ← staged operation a x
  let term ← mkAppM ``BVWord.booleanBinary #[op, a.term, b.term]
  let proof ← mkAppM ``BVWord.eval_booleanBinary
    #[state.assignment, op, a.term, b.term, x, y, a.proof, b.proof]
  finish source ⟨term, proof⟩ 1

private def guardedDecision (guarded : Expr) (resolve : Expr → MetaM Expr) : MetaM Expr := do
  let rawType ← whnf (← mkAppM ``Guarded.Raw #[guarded])
  let decision ← withLocalDeclD `raw rawType fun raw => do
    let proposition ← mkAppM ``Guarded.valid #[guarded, raw]
    let reflected ← Lynth.Finite.Procedure.reflectPropRuntime proposition none (some resolve)
    let decision ← mkAppM ``Reflection.decidableOf #[reflected.value, reflected.proof]
    mkLambdaFVars #[raw] decision
  let decision ← compilableRecursors decision
  if ← noncomputableData decision then
    throwError "word: finite presentation requires a computable validity predicate"
  return decision

mutual

  private partial def guardedDomain (type : Expr) (ancestors : List Expr := []) : MetaM Expr := do
    let type ← instantiateMVars (← whnf type)
    if ancestors.contains type then throwError "word: recursive guarded representation"
    let ancestors := type :: ancestors
    let checkpoint ← Meta.saveState
    try
      let layout ← domainCore (fun child => finiteIndexCore child ancestors) type
      return ← mkAppM ``Guarded.total #[layout.codec]
    catch _ => checkpoint.restore
    if let some bound := type.app1? ``Fin then return ← mkAppM ``Guarded.fin #[bound]
    if let some (element, size) := type.app2? ``Vector then
      let raw ← guardedDomain (← mkArrow (finTyExpr size) element) ancestors
      let equivalence ← mkAppOptM ``vectorEquiv #[some element, some size]
      return ← mkAppM ``Guarded.equiv #[raw, equivalence]
    if let some (left, right) := type.app2? ``Prod then
      return ← mkAppM ``Guarded.prod #[← guardedDomain left ancestors, ← guardedDomain right ancestors]
    if let some (left, right) := type.app2? ``Sum then
      return ← mkAppM ``Guarded.sum #[← guardedDomain left ancestors, ← guardedDomain right ancestors]
    if let .forallE _ argument body _ := type then
      if body.hasLooseBVars then throwError "word: guarded dependent family needs a representation"
      let index ← finiteIndexCore argument ancestors
      return ← mkAppM ``Guarded.function #[index, ← guardedDomain body ancestors]
    if let some (base, predicate) := type.app2? ``Subtype then
      if (← whnf base).isAppOfArity ``Finset 1 then
        let support? ← withLocalDeclD `values base fun values => do
          let body ← whnfHeadPred (mkApp predicate values) fun e =>
            pure (!e.isAppOf ``FinsetSupport.within)
          let args := body.getAppArgs
          if body.isAppOfArity ``FinsetSupport.within 3 && args.back! == values &&
              !args[1]!.containsFVar values.fvarId! then return some args[1]!
          return none
        if let some support := support? then return ← mkAppM ``Guarded.boundedFinset #[support]
      if let some (leftType, rightType) := (← whnf base).app2? ``Prod then
        let productCheckpoint ← Meta.saveState
        try
          let (leftPredicate, rightPredicate) ← withLocalDeclD `pair base fun pair => do
            let some (left, right) := (← whnf (mkApp predicate pair)).app2? ``And
              | throwError "word: product refinement is not a conjunction"
            let extract (statement fieldType projection : Expr) : MetaM Expr := do
              withLocalDeclD `field fieldType fun field => do
                let statement := statement.replace fun value =>
                  if value == projection then some field else none
                if statement.containsFVar pair.fvarId! then
                  throwError "word: product refinement couples its fields"
                mkLambdaFVars #[field] statement
            return (← extract left leftType (← mkAppM ``Prod.fst #[pair]),
              ← extract right rightType (← mkAppM ``Prod.snd #[pair]))
          let left ← guardedDomain (← mkAppM ``Subtype #[leftPredicate]) ancestors
          let right ← guardedDomain (← mkAppM ``Subtype #[rightPredicate]) ancestors
          let raw ← mkAppM ``Guarded.prod #[left, right]
          let equivalence ← mkAppM ``productSubtypeEquiv #[leftPredicate, rightPredicate]
          let result ← mkAppM ``Guarded.equiv #[raw, equivalence]
          let result ← mkExpectedTypeHint result (← mkAppM ``Guarded #[type])
          checkWithKernel result
          return result
        catch _ => productCheckpoint.restore
      if let .forallE _ argument body _ ← whnf base then
        if !body.hasLooseBVars then
          let pointwiseCheckpoint ← Meta.saveState
          try
            let fieldPredicate ← withLocalDeclD `function base fun function => do
              let proposition ← whnf (mkApp predicate function)
              let .forallE name domain consequence info := proposition
                | throwError "word: function refinement is not pointwise"
              unless ← isDefEq argument domain do
                throwError "word: function refinement has a different argument domain"
              withLocalDecl name info domain fun input => do
                let statement := consequence.instantiate1 input
                let application := mkApp function input
                withLocalDeclD `field body fun field => do
                  let statement := statement.replace fun value =>
                    if value == application then some field else none
                  if statement.containsFVar function.fvarId! || statement.containsFVar input.fvarId! then
                    throwError "word: field refinement requires a dependent representation"
                  mkLambdaFVars #[field] statement
            let index ← finiteIndexCore argument ancestors
            let field ← guardedDomain (← mkAppM ``Subtype #[fieldPredicate]) ancestors
            let representation ← mkAppM ``Guarded.function #[index, field]
            let equivalence ← mkAppM ``piSubtypeEquiv #[argument, fieldPredicate]
            let result ← mkAppM ``Guarded.equiv #[representation, equivalence]
            let result ← mkExpectedTypeHint result (← mkAppM ``Guarded #[type])
            checkWithKernel result
            return result
          catch _ => pointwiseCheckpoint.restore
      if ← isDefEq base natTy then
        let result? ← withLocalDeclD `value natTy fun value => do
          let proposition := mkApp predicate value
          let candidates ← Lynth.Finite.BoundsMeta.candidates value proposition
          for bound in candidates do
            let checkpoint ← Meta.saveState
            try
              let proof ← withLocalDeclD `valid proposition fun valid => do
                let proof ← Lynth.Finite.StructureMeta.prove
                  (← mkAppM ``Nat.le #[value, bound])
                  #[← mkExpectedTypeHint valid (← whnf proposition)]
                mkLambdaFVars #[value, valid] proof
              checkWithKernel proof
              return some (← mkAppM ``Guarded.boundedSubtype #[bound, predicate, proof])
            catch _ => checkpoint.restore
          return none
        if let some result := result? then return result
      if let some element := base.app1? ``List then
        let result? ← withLocalDeclD `values base fun values => do
          let proposition := mkApp predicate values
          let candidates ← Lynth.Finite.BoundsMeta.candidates values proposition
          for size in candidates do
            let checkpoint ← Meta.saveState
            try
              let length ← mkAppM ``List.length #[values]
              let proof ← withLocalDeclD `valid proposition fun valid => do
                let proof ← Lynth.Finite.StructureMeta.prove (← mkEq length size)
                  #[← mkExpectedTypeHint valid (← whnf proposition)]
                mkLambdaFVars #[values, valid] proof
              checkWithKernel proof
              let index ← Lynth.Finite.IndexMeta.derive (finTyExpr size)
              let fieldCheckpoint ← Meta.saveState
              let field? ← try pure (some (← guardedDomain element ancestors)) catch _ => pure none
              if let some field := field? then
                return some (← mkAppM ``Guarded.fixedList #[index, field, predicate, proof])
              fieldCheckpoint.restore
              if ← isDefEq element natTy then
                if let some (upper, bounded) ← Lynth.Finite.BoundsMeta.members predicate then
                  return some (← mkAppM ``Guarded.boundedNatList
                    #[size, upper, predicate, proof, bounded])
            catch _ => checkpoint.restore
          return none
        if let some result := result? then return result
        if let some (size, bounded) ← Lynth.Finite.BoundsMeta.listUpper base predicate
            (fun child => finiteIndexCore child ancestors) then
          let fieldCheckpoint ← Meta.saveState
          let field? ← try pure (some (← guardedDomain element ancestors)) catch _ => pure none
          if let some field := field? then
            return ← mkAppM ``Guarded.boundedList #[size, field, predicate, bounded]
          fieldCheckpoint.restore
          if ← isDefEq element natTy then
            if let some (upper, members) ← Lynth.Finite.BoundsMeta.members predicate then
              return ← mkAppM ``Guarded.boundedNatListLE
                #[size, upper, predicate, bounded, members]
      let fieldCheckpoint ← Meta.saveState
      try
        let field ← guardedDomain base ancestors
        return ← mkAppM ``Guarded.subtype #[field, predicate]
      catch _ => fieldCheckpoint.restore
      let index ← Lynth.Finite.IndexMeta.derive type
      return ← mkAppM ``Guarded.byFiniteIndex #[index]
    if let some name := type.getAppFn.constName? then
      if (getStructureInfo? (← getEnv) name).isSome then
        let view ← Lynth.Finite.ConstraintMeta.derive type
        let raw ← guardedDomain view.representation ancestors
        return ← mkAppM ``Guarded.equiv #[raw, view.equivalence]
    let checkpoint ← Meta.saveState
    try
      let empty ← synthInstance (← mkAppM ``IsEmpty #[type])
      return ← mkAppOptM ``Guarded.empty #[some type, some empty]
    catch _ => checkpoint.restore
    if let some name := type.getAppFn.constName? then
      if (← getEnv).find? name matches some (.inductInfo _) then
        let view ← Lynth.Finite.DatatypeMeta.derive type
        let raw ← guardedDomain view.representation ancestors
        return ← mkAppM ``Guarded.equiv #[raw, view.equivalence]
    throwError "word: no guarded representation for {type}"

  private partial def finiteIndexCore (type : Expr) (ancestors : List Expr) : MetaM Expr := do
    let type ← whnf type
    if type.isConstOf ``Nat || type.isConstOf ``Int then
      throwError "word: an unbounded scalar has no finite table support"
    let checkpoint ← Meta.saveState
    try return ← Lynth.Finite.IndexMeta.derive type
    catch _ => checkpoint.restore
    if ancestors.contains type then throwError "word: recursive finite support needs a bound"
    let nested := type :: ancestors
    if let some (left, right) := type.app2? ``Prod then
      return ← mkAppM ``Index.prod
        #[← finiteIndexCore left nested, ← finiteIndexCore right nested]
    if let some (left, right) := type.app2? ``Sum then
      return ← mkAppM ``Index.sum
        #[← finiteIndexCore left nested, ← finiteIndexCore right nested]
    if let .forallE _ argument body _ := type then
      if !body.hasLooseBVars then
        return ← mkAppM ``Index.function
          #[← finiteIndexCore argument nested, ← finiteIndexCore body nested]
    if let some name := type.getAppFn.constName? then
      if (getStructureInfo? (← getEnv) name).isNone then
        if (← getEnv).find? name matches some (.inductInfo _) then
          let view ← Lynth.Finite.DatatypeMeta.derive type
          let raw ← finiteIndexCore view.representation nested
          return ← mkAppM ``Index.transport #[raw, view.equivalence]
    let guarded ← guardedDomain type ancestors
    let rawType ← whnf (← mkAppM ``Guarded.Raw #[guarded])
    let rawIndex ← finiteIndexCore rawType nested
    let decision ← guardedDecision guarded (fun child => finiteIndexCore child nested)
    let result ← mkAppOptM ``Guarded.index #[some type, some guarded, some rawIndex, some decision]
    checkWithKernel result
    return result

end

private def domain (type : Expr) (ancestors : List Expr := []) : MetaM Domain :=
  domainCore (fun child => finiteIndexCore child []) type ancestors

private def finiteIndex (type : Expr) : MetaM Expr := finiteIndexCore type []

private def lowerFiniteSetNCard? (source : Expr) (primary? : Option FVarId := none) :
    MetaM (Option (Expr × Expr)) := withTransparency .default do
  unless source.isAppOfArity ``Set.ncard 2 do return none
  let arguments := source.getAppArgs
  let values := arguments[1]!
  let support? ← SetSupportMeta.derive? arguments[0]! values primary? finiteIndex
  let index? ← if support?.isNone then pure (some (← finiteIndex arguments[0]!))
    else pure none
  let equality ← if let some index := index? then mkAppM ``Index.decEq #[index]
    else
      try synthInstance (← mkAppM ``DecidableEq #[arguments[0]!])
      catch _ => mkAppM ``Index.decEq #[← finiteIndex arguments[0]!]
  let (predicate, correct) ← withLocalDeclD `value arguments[0]! fun value => do
    let membership ← mkAppM ``Membership.mem #[values, value]
    let exposed ← withOptions (fun options => smartUnfolding.set options false) do
      whnf membership
    let reflected ← Lynth.Finite.Procedure.reflectPropRuntime exposed
      primary? (some finiteIndex)
    let holds ← mkEq reflected.value (mkConst ``Bool.true)
    let proof ← mkExpectedTypeHint reflected.proof (← mkAppM ``Iff #[holds, membership])
    return (← mkLambdaFVars #[value] reflected.value,
      ← mkLambdaFVars #[value] proof)
  let cardinality ← if let some support := support? then
      pure (mkAppN (mkConst ``SetSupport.cardinality)
        #[arguments[0]!, equality, values, support.support, support.bounded, predicate, correct])
    else do
      let some index := index? | throwError "word: cardinality has no certified support"
      pure (mkAppN (mkConst ``Index.ncard_eq_filter)
        #[arguments[0]!, equality, index, values, predicate, correct])
  let some (_, _, lowered) := (← inferType cardinality).eq?
    | throwError "word: cardinality bridge is not an equality"
  return some (lowered, cardinality)

private def unfoldableMetadata (source : Expr) : MetaM Bool := do
  let function := source.getAppFn
  let .const name _ := function | return false
  let environment ← getEnv
  if !Lean.isNoncomputable environment name || Lean.isExtern environment name ||
      (Lean.Compiler.getImplementedBy? environment name).isSome then return false
  return (← Lean.Compiler.CSimp.replaceConstant? environment function).isNone

/-- Lower cardinalities before evaluating a metadata expression. Congruence
preserves arbitrary surrounding computations, including lambda bodies. -/
private def normalizeMetadataNCards? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ← noncomputableData source do return none
  let context ← Simp.mkContext
    { instances := true, zetaDelta := true, letToHave := false,
      implicitDefEqProofs := false } #[] {}
  let defaults := Simp.mkDefaultMethodsCore #[]
  let methods := { defaults with
    pre := fun value => do
      if let some (lowered, proof) ← lowerFiniteSetNCard? value then
        return .visit { expr := lowered, proof? := some proof }
      if ← unfoldableMetadata value then
        if let some unfolded ← unfoldDefinition? value (ignoreTransparency := true) then
          if unfolded != value then return .visit { expr := unfolded }
      defaults.pre value }
  let (result, _) ← Simp.mainCore source context {} (methods := methods)
  if result.expr == source then return none
  let proof ← mkExpectedTypeHint (← result.getProof) (← mkEq source result.expr)
  checkWithKernel proof
  return some (result.expr, proof)

@[noinline] private def metadataComputation? (recur : Reifiers) (source : Expr) (kind : Nat) :
    M (Option Word) := do
  if source.containsFVar (← get).bits.fvarId! then return none
  let checkpoint ← Meta.saveState
  let normalized? ← try normalizeMetadataNCards? source catch _ => do
    checkpoint.restore
    pure none
  let some (normalized, equality) := normalized? | return none
  if ← noncomputableData normalized then
    checkpoint.restore
    return none
  let result ← if kind == 0 then recur.natural normalized
    else if kind == 1 then recur.boolean normalized
    else if kind == 2 then recur.vector normalized else recur.integer normalized
  let bridge ← mkAppM ``Eq.symm #[equality]
  let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    else pure bridge
  return some (← finish source
    { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } kind)

@[noinline] private def finiteSetNCard? (recur : Reifiers) (source : Expr) : M (Option Word) := do
  let some (lowered, cardinality) ←
    lowerFiniteSetNCard? source (some (← get).bits.fvarId!) | return none
  let result ← recur.natural lowered
  let bridge ← mkAppM ``Eq.symm #[cardinality]
  return some (← finish source
    { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 0)

private def lowerFiniteSum? (source : Expr) (fold : Bool) (primary : FVarId) :
    MetaM (Option (Expr × Expr)) := withTransparency .default do
  unless source.isAppOfArity ``Finset.sum 5 do return none
  let arguments := source.getAppArgs
  let checkpoint ← Meta.saveState
  let index? ← try pure (some (← finiteIndex arguments[0]!)) catch _ =>
    checkpoint.restore
    pure none
  let values := arguments[3]!
  let function := arguments[4]!
  let support? ← if index?.isSome then pure none else FinsetSupportMeta.derive? values primary
  if index?.isNone && support?.isNone then return none
  let equality ← if let some index := index? then mkAppM ``Index.decEq #[index]
    else synthInstance (← mkAppM ``DecidableEq #[arguments[0]!])
  let (predicate, correct) ← withLocalDeclD `value arguments[0]! fun value => do
    let membership ← mkAppM ``Membership.mem #[values, value]
    let decision := mkAppN (mkConst ``Finset.decidableMem [.zero])
      #[arguments[0]!, equality, value, values]
    let selected ← mkAppOptM ``decide #[some membership, some decision]
    let correct ← mkAppOptM ``Reflection.decision #[some membership, some decision]
    return (← mkLambdaFVars #[value] selected, ← mkLambdaFVars #[value] correct)
  let proof ← if let some support := support? then
      let equation := if fold then ``FinsetSupport.sum_eq_fold else ``FinsetSupport.sum_eq_filter
      pure (mkAppN (mkConst equation)
        #[arguments[0]!, arguments[1]!, equality, arguments[2]!, values,
          support.support, support.bounded, function, predicate, correct])
    else do
      let some index := index? | return none
      let equation := if fold then ``Index.sum_eq_fold else ``Index.sum_eq_filter
      pure (mkAppN (mkConst equation)
        #[arguments[0]!, arguments[1]!, equality, arguments[2]!, index, values,
          function, predicate, correct])
  let some (_, _, lowered) := (← inferType proof).eq? | return none
  return some (lowered, proof)

@[noinline] private def finiteSetSum? (recur : Reifiers) (source : Expr) (kind : Nat) :
    M (Option Word) := do
  unless source.isAppOfArity ``Finset.sum 5 do return none
  let primary := (← get).bits.fvarId!
  if !source.containsFVar primary then return none
  let some (lowered, equality) ← lowerFiniteSum? source (kind != 0) primary | return none
  let result ← if kind == 0 then recur.natural lowered
    else if kind == 1 then recur.boolean lowered
    else if kind == 2 then recur.vector lowered else recur.integer lowered
  let bridge ← mkAppM ``Eq.symm #[equality]
  let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    else pure bridge
  return some (← finish source
    { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } kind)

private def sourcePresentation (type : Expr) : MetaM (Expr × Option Expr) := do
  let checkpoint ← Meta.saveState
  try return ((← domain type).codec, none)
  catch _ => checkpoint.restore
  let guarded ← guardedDomain type
  let decision ← guardedDecision guarded finiteIndex
  let codec ← mkAppOptM ``Guarded.toCodec #[some type, some guarded, some decision]
  checkWithKernel codec
  return (codec, some guarded)

/-- Record an existing syntax word and the packed view of its denotation. -/
@[noinline] private def recordVector (term : Expr) : M Unit := do
  let state ← get
  let term ← instantiateMVars term
  if term.containsFVar state.bits.fvarId! then
    throwError "word: source input escaped a state word"
  let value ← instantiateMVars (← eval term)
  let width ← circuitWidth term
  let bits ← withLocalDeclD `i (finTyExpr width) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``BitVec.getLsbD #[value, ← mkAppM ``Fin.val #[i]])
  let packed ← instantiateMVars (← mkAppM ``BVInput.pack #[bits])
  let direct := Word.mk term (← mkEqRefl value)
  let inverse := Word.mk term (← mkAppM ``Eq.symm #[← mkAppM ``BVInput.pack_roundtrip #[value]])
  modify fun s => { s with
    vectors := s.vectors.insert value direct |>.insert packed inverse
    bindings := s.bindings.push ⟨value, direct, 2⟩ |>.push ⟨packed, inverse, 2⟩ }

/-- Compile the compositional encoder of a finite value, rather than
encoding an enumerated label for the whole value. -/
@[noinline] private def finiteValue (recur : Reifiers) (layout : Domain)
    (value : Expr) : M (Expr × Expr) := do
  let width ← layout.width
  let (rows, connected) ← withLocalDeclD `i (finTyExpr width) fun i => do
    let source ← mkAppM ``Codec.encode #[layout.codec, value, i]
    let row ← recur.boolean source
    return (← mkLambdaFVars #[i] row.term, ← mkLambdaFVars #[i] row.proof)
  let term ← mkAppM ``BVWord.assemble #[width, rows]
  let proof ← mkAppM ``Codec.observe_encode
    #[layout.codec, layout.decode, layout.total, (← get).assignment, rows, value, connected]
  return (term, proof)

private inductive StateView where
  | numeric : Nat → StateView
  | finite : Domain → StateView
  | record : Expr → Array Name → Array StateView → StateView
  deriving Inhabited

private partial def stateView (type : Expr) (ancestors : List Expr := []) : MetaM StateView := do
  let type ← instantiateMVars (← whnf type)
  if type.isConstOf ``Nat then return .numeric 0
  if type.isConstOf ``Int then return .numeric 3
  if ancestors.contains type then throwError "word: recursive accumulator needs a representation"
  let checkpoint ← Meta.saveState
  try return .finite (← domain type) catch _ => checkpoint.restore
  let some name := type.getAppFn.constName? | throwError "word: unsupported accumulator type"
  let some structureInfo := getStructureInfo? (← getEnv) name
    | throwError "word: accumulator requires a scalar, codec, or structure"
  let information ← getConstInfoInduct name
  unless information.ctors.length == 1 && !information.isRec do
    throwError "word: recursive accumulator structure"
  let constructorInfo ← getConstInfoCtor information.ctors.head!
  let constructor := mkAppN (mkConst constructorInfo.name type.getAppFn.constLevels!)
    (type.getAppArgs.extract 0 constructorInfo.numParams)
  forallTelescope (← inferType constructor) fun fields _ => do
    unless fields.size == structureInfo.fieldNames.size do throwError "word: accumulator field metadata"
    let mut views := #[]
    let mut projections := #[]
    for i in [:fields.size] do
      let fieldType ← inferType fields[i]!
      if ← isProp fieldType then throwError "word: guarded accumulator proof fields need a layout"
      if fields.any (fieldType.containsFVar ·.fvarId!) then
        throwError "word: dependent accumulator field needs a layout"
      views := views.push (← stateView fieldType (type :: ancestors))
      projections := projections.push ((structureInfo.getProjFn? i).getD (name ++ structureInfo.fieldNames[i]!))
    return .record constructor projections views

private def stateParts (count : Nat) (source : Expr) : MetaM (Array Expr) := do
  let mut result := #[]
  let mut rest := source
  for i in [:count] do
    if i + 1 == count then result := result.push rest
    else
      result := result.push (← mkAppM ``Prod.fst #[rest])
      rest ← mkAppM ``Prod.snd #[rest]
  return result

private partial def stateType : StateView → MetaM Expr
  | .numeric _ => mkAppM ``Sigma #[mkConst ``BVExpr]
  | .finite layout => return mkApp (mkConst ``BVExpr) (← layout.width)
  | .record _ _ fields => do
    let types ← fields.mapM stateType
    if types.isEmpty then return mkConst ``Unit
    return types.toList.dropLast.foldr
      (fun type rest => mkApp2 (mkConst ``Prod [0, 0]) type rest) types.back!

private partial def observeState (view : StateView) (source : Expr) : M Expr := do
  match view with
  | .numeric kind =>
    let term ← mkAppM ``Sigma.snd #[source]
    mkAppM (if kind == 0 then ``BitVec.toNat else ``BitVec.toInt) #[← eval term]
  | .finite layout =>
    mkAppM ``Codec.observeWord #[layout.codec, layout.decode, (← get).assignment, source]
  | .record constructor _ fields =>
    let parts ← stateParts fields.size source
    let mut values := #[]
    for i in [:fields.size] do values := values.push (← observeState fields[i]! parts[i]!)
    return mkAppN constructor values

@[noinline] private partial def bindState (view : StateView) (source : Expr) : M Unit := do
  match view with
  | .numeric kind =>
    let term ← mkAppM ``Sigma.snd #[source]
    let value ← instantiateMVars (← observeState view source)
    let word := Word.mk term (← mkEqRefl value)
    modify fun s => if kind == 0 then
        { s with
          naturals := s.naturals.insert value word
          bindings := s.bindings.push ⟨value, word, kind⟩ }
      else { s with
        integers := s.integers.insert value word
        bindings := s.bindings.push ⟨value, word, kind⟩ }
  | .finite _ => recordVector source
  | .record _ _ fields =>
    let parts ← stateParts fields.size source
    for i in [:fields.size] do bindState fields[i]! parts[i]!

@[noinline] private partial def compileState (recur : Reifiers) (view : StateView)
    (source : Expr) : M (Expr × Expr) := do
  match view with
  | .numeric kind =>
    let word ← if kind == 0 then recur.natural source else recur.integer source
    let packed ← mkAppOptM ``Sigma.mk
      #[some natTy, some (mkConst ``BVExpr), some (← word.width), some word.term]
    return (packed, word.proof)
  | .finite layout => finiteValue recur layout source
  | .record constructor projections fields =>
    let mut values := #[]
    let mut equality ← mkEqRefl constructor
    for i in [:fields.size] do
      let value ← mkAppM projections[i]! #[source]
      let (term, proof) ← compileState recur fields[i]! value
      values := values.push term
      equality ← mkAppM ``congr #[equality, proof]
    let packed ← Lynth.Finite.StructureMeta.productValue values
    let expected ← mkEq (← observeState view packed) source
    let proof ← mkExpectedTypeHint equality expected
    checkWithKernel proof
    return (packed, proof)

@[noinline] private def finiteFoldValue? (recur : Reifiers)
    (source : Expr) : M (Option (Expr × Expr)) := do
  let state ← get
  if let some cached := state.folds[source]? then
    let context ← getLCtx
    if ((cached.1.find? fun e => e.isFVar && !context.contains e.fvarId!).isNone &&
        (cached.2.find? fun e => e.isFVar && !context.contains e.fvarId!).isNone) then
      return some cached
  let checkpoint ← Meta.saveState
  try
    let arguments := source.getAppArgs
    let representation ← stateView arguments[0]!
    let rawType ← stateType representation
    if rawType.containsFVar state.bits.fvarId! then
      throwError "word: state allocation depends on a synthesized value"
    let view ← SlotsMeta.reify state.bits.fvarId! arguments[4]!
    let observe ← withLocalDeclD `state rawType fun word => do
      mkLambdaFVars #[word] (← observeState representation word)
    let lifted ← withLocalDeclD `accumulator arguments[0]! fun accumulator => do
      withLocalDeclD `i (finTyExpr view.size) fun i => do
        let item ← mkAppM ``Slots.get #[view.slots, i]
        mkLambdaFVars #[accumulator, i]
          (← mkAppM ``Option.elim #[item, accumulator, mkApp arguments[2]! accumulator])
    let (initial, initialProof) ← compileState recur representation arguments[3]!
    let base ← get
    let (program, connected, nodes) ← withLocalDeclD `i (finTyExpr view.size) fun i => do
      withLocalDeclD `state rawType fun word => do
        bindState representation word
        let value := mkApp2 lifted (mkApp observe word) i
        let (term, proof) ← compileState recur representation value
        return (← mkLambdaFVars #[i, word] term,
          ← mkLambdaFVars #[i, word] proof, (← get).nodes)
    set { base with nodes := nodes }
    let program ← compilableRecursors program
    if program.containsFVar state.bits.fvarId! then
      throwError "word: source input escaped a finite fold step"
    let name ← mkAuxDeclName `_lynth_finite_fold_step
    let program ← mkAuxDefinitionFor name program (zetaDelta := true)
    match Lean.Compiler.setInlineAttribute (← getEnv) name .noinline with
    | .ok environment => setEnv environment
    | .error message => throwError "{message}"
    let connected ← mkAuxTheorem (← inferType connected) connected
      (zetaDelta := true) (kind? := `lynth_finite_fold_step_correct)
    let indices ← mkAppM ``List.finRange #[view.size]
    let folded ← mkAppM ``ReifiedFold.foldList #[indices, program, initial]
    bindState representation folded
    let evaluated ← mkAppM ``ReifiedFold.correct
      #[indices, program, observe, lifted, initial, arguments[3]!, connected, initialProof]
    let layoutProof ← mkAppM ``Slots.foldl_toList #[view.slots, arguments[2]!, arguments[3]!]
    let context ← withLocalDeclD `values (← inferType arguments[4]!) fun values => do
      mkLambdaFVars #[values] (← mkAppM ``List.foldl #[arguments[2]!, arguments[3]!, values])
    let meaning ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[layoutProof],
      ← mkAppM ``congrArg #[context, view.proof]]
    let result := (mkApp observe folded, ← mkAppM ``Eq.trans #[evaluated, meaning])
    modify fun s => { s with folds := s.folds.insert source result }
    return some result
  catch ex =>
    trace[lynth.word] "finite fold: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

private partial def findFold? (source : Expr) (primary : FVarId) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let source := source.headBeta
  if source.hasLooseBVars || !source.containsFVar primary then return none
  if ← isProof source then return none
  if ← isType source then return none
  if source.isAppOf ``List.foldl && source.getAppNumArgs ≥ 5 then
    let accumulator ← whnf source.getAppArgs[0]!
    if [``Bool, ``Nat, ``Int].any accumulator.isConstOf then return none
    return some (source, mkAppN source.getAppFn (source.getAppArgs.extract 0 5),
      ← mkEqRefl source)
  if source.isAppOf ``Nat.rec then
    if let some (lowered, equality) ← RecursorMeta.lower? source primary then
      if let some (exposed, fold, connected) ← findFold? lowered primary then
        return some (exposed, fold, ← mkAppM ``Eq.trans #[equality, connected])
  if (← natHead? source .extended).isSome && !source.isAppOfArity ``Fin.val 2 then return none
  if (← intHead? source).isSome then return none
  if [``BitVec.toNat, ``BitVec.toInt, ``BitVec.ofNat, ``BitVec.ofInt, ``BitVec.ofBool,
      ``BitVec.getLsbD, ``Nat.testBit, ``BVInput.pack, ``List.getD, ``List.all,
      ``List.any, ``List.length, ``List.sum].any source.isAppOf then return none
  if ← booleanPrimitive (mkFVar primary) source then return none
  match source with
  | .app function argument =>
    if let some (body, fold, equality) ← findFold? argument primary then
      return some (mkApp function body, fold, ← mkAppM ``congrArg #[function, equality])
    if let some (body, fold, equality) ← findFold? function primary then
      let context ← withLocalDeclD `function (← inferType function) fun value =>
        mkLambdaFVars #[value] (mkApp value argument)
      return some (mkApp body argument, fold, ← mkAppM ``congrArg #[context, equality])
  | .proj name index value =>
    if let some (body, fold, equality) ← findFold? value primary then
      let context ← withLocalDeclD `record (← inferType value) fun value =>
        mkLambdaFVars #[value] (.proj name index value)
      return some (.proj name index body, fold, ← mkAppM ``congrArg #[context, equality])
  | .mdata metadata value =>
    if let some (body, fold, equality) ← findFold? value primary then
      return some (.mdata metadata body, fold, equality)
  | _ => pure ()
  let reduced? ← withOptions (fun options => smartUnfolding.set options false) do
    unfoldDefinition? source
  if let some reduced := reduced? then
    if reduced != source then
      if let some (exposed, fold, equality) ← findFold? reduced primary then
        let equality ← mkExpectedTypeHint equality (← mkEq source exposed)
        return some (exposed, fold, equality)
  return none

@[noinline] private def finiteFoldInside? (recur : Reifiers) (source : Expr)
    (kind : Nat) : M (Option Word) := do
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let some (exposed, fold, exposure) ← findFold? source state.bits.fvarId! | return none
    let some (value, equality) ← finiteFoldValue? recur fold | return none
    let context ← withLocalDeclD `accumulator (← inferType fold) fun accumulator => do
      mkLambdaFVars #[accumulator] (exposed.replace fun e => if e == fold then some accumulator else none)
    checkWithKernel context
    let result ← match kind with
      | 0 => recur.natural (mkApp context value)
      | 1 => recur.boolean (mkApp context value)
      | 3 => recur.integer (mkApp context value)
      | _ => recur.vector (mkApp context value)
    let bridge ← mkAppM ``congrArg #[context, equality]
    let bridge ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``Eq.symm #[exposure]]
    let bridge ← if kind == 1 then mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
      else pure bridge
    return some (← finish source
      { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } kind)
  catch ex =>
    trace[lynth.word] "fold context: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

/-- Compile a scalar fold step once, parameterized by its current word syntax.
The source accumulator is its denotation, registered as an existing word. -/
@[noinline] private def scalarFold? (recur : Reifiers) (source : Expr)
    (kind : Nat) : M (Option Word) := do
  unless source.isAppOfArity ``List.foldl 5 do return none
  let arguments := source.getAppArgs
  unless kind == 0 || kind == 3 do return none
  unless ← isDefEq arguments[0]! (if kind == 0 then natTy else intTy) do return none
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let view ← SlotsMeta.reify state.bits.fvarId! arguments[4]!
    let reifyValue := if kind == 0 then recur.natural else recur.integer
    let initial ← reifyValue arguments[3]!
    let base ← get
    let rawType ← mkAppM ``Sigma #[mkConst ``BVExpr]
    let observe ← withLocalDeclD `state rawType fun accumulator => do
      let term ← mkAppM ``Sigma.snd #[accumulator]
      let value ← eval term
      let value ← mkAppM (if kind == 0 then ``BitVec.toNat else ``BitVec.toInt) #[value]
      mkLambdaFVars #[accumulator] value
    let lifted ← withLocalDeclD `accumulator arguments[0]! fun accumulator => do
      withLocalDeclD `i (finTyExpr view.size) fun i => do
        let item ← mkAppM ``Slots.get #[view.slots, i]
        let value ← mkAppM ``Option.elim #[item, accumulator, mkApp arguments[2]! accumulator]
        mkLambdaFVars #[accumulator, i] value
    let (program, connected, nodes) ← withLocalDeclD `i (finTyExpr view.size) fun i => do
      withLocalDeclD `state rawType fun accumulator => do
        let term ← mkAppM ``Sigma.snd #[accumulator]
        let value := (mkApp observe accumulator).headBeta
        let representation := Word.mk term (← mkEqRefl value)
        modify fun s => if kind == 0 then
            { s with
              naturals := s.naturals.insert value representation
              bindings := s.bindings.push ⟨value, representation, kind⟩ }
          else { s with
            integers := s.integers.insert value representation
            bindings := s.bindings.push ⟨value, representation, kind⟩ }
        let row ← reifyValue (mkApp2 lifted value i)
        let packed ← mkAppOptM ``Sigma.mk
          #[some natTy, some (mkConst ``BVExpr), some (← row.width), some row.term]
        return (← mkLambdaFVars #[i, accumulator] packed,
          ← mkLambdaFVars #[i, accumulator] row.proof, (← get).nodes)
    set { base with nodes := nodes }
    if program.containsFVar state.bits.fvarId! then
      throwError "word: source input escaped a fold step"
    let name ← mkAuxDeclName `_lynth_fold_step
    let program ← mkAuxDefinitionFor name program (zetaDelta := true)
    match Lean.Compiler.setInlineAttribute (← getEnv) name .noinline with
    | .ok environment => setEnv environment
    | .error message => throwError "{message}"
    let connected ← mkAuxTheorem (← inferType connected) connected
      (zetaDelta := true) (kind? := `lynth_fold_step_correct)
    let initialState ← mkAppOptM ``Sigma.mk
      #[some natTy, some (mkConst ``BVExpr), some (← initial.width), some initial.term]
    let indices ← mkAppM ``List.finRange #[view.size]
    let folded ← mkAppM ``ReifiedFold.foldList #[indices, program, initialState]
    let term ← mkAppM ``Sigma.snd #[folded]
    let evaluated ← mkAppM ``ReifiedFold.correct
      #[indices, program, observe, lifted, initialState, arguments[3]!, connected, initial.proof]
    let layout ← mkAppM ``Slots.foldl_toList #[view.slots, arguments[2]!, arguments[3]!]
    let context ← withLocalDeclD `values (← inferType arguments[4]!) fun values => do
      mkLambdaFVars #[values] (← mkAppM ``List.foldl #[arguments[2]!, arguments[3]!, values])
    let meaning ← mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[layout],
      ← mkAppM ``congrArg #[context, view.proof]]
    return some (← finish source ⟨term, ← mkAppM ``Eq.trans #[evaluated, meaning]⟩ kind)
  catch ex =>
    trace[lynth.word] "scalar fold: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private partial def reifyInteger (recur : Reifiers) (source : Expr) : M Word := do
  if let some result := (← get).integers[source]? then return result
  interpretIntegers {
    lookup? := some fun e => do
      if let some result := (← get).integers[e]? then return some result
      if let some result ← binding? e 3 then return some (← finish e result 3)
      if let some result ← primitiveRecursion? recur e 3 then return some result
      if (← intHead? e).isNone then
        if let some result ← observedListRead? recur e 3 then return some result
      if let some result ← finiteSetSum? recur e 3 then return some result
      if hasIndexedValue e then
        if (← intHead? e).isNone then
          if let some result ← finiteApplication recur e 3 true then return some result
      if let some result ← metadataComputation? recur e 3 then return some result
      return none
    save? := some fun e r => modify fun s => { s with integers := s.integers.insert e r }
    natural := fun e value => do
      let a ← recur.natural value
      let term ← mkAppM ``BVInt.fromNat #[a.term]
      let bridge ← mkAppM ``BVInt.eval_fromNat #[(← get).assignment, a.term]
      let child ← mkAppM ``congrArg #[mkConst ``Int.ofNat, a.proof]
      finish e ⟨term, ← mkAppM ``Eq.trans #[bridge, child]⟩ 3
    numeral := fun e value => do
      let positive := mkApp (mkConst ``Int.ofNat) (mkNatLit value.natAbs)
      let a ← recur.integer positive
      if value < 0 then intNegative e a else finish e a 3
    negative := fun e _ a => intNegative e a
    binary := fun e op _ _ a b => do
      let operator := intOpExpr op
      let term ← mkAppM ``BVInt.binary #[operator, a.term, b.term]
      let bridge ← mkAppM ``BVInt.eval_binary #[(← get).assignment, operator, a.term, b.term]
      let children ← mkAppM ``congrArg₂
        #[mkApp (mkConst ``IntBinOp.eval) operator, a.proof, b.proof]
      finish e ⟨term,
        ← mkAppM ``Eq.trans #[bridge, children]⟩ 3
    division := fun e remainder _ _ a b => do
      let term ← mkAppM (if remainder then ``BVInt.emod else ``BVInt.ediv) #[a.term, b.term]
      let bridge ← mkAppM (if remainder then ``BVInt.eval_emod else ``BVInt.eval_ediv)
        #[(← get).assignment, a.term, b.term]
      let children ← mkAppM ``congrArg₂
        #[mkConst (if remainder then ``Int.emod else ``Int.ediv), a.proof, b.proof]
      finish e ⟨term, ← mkAppM ``Eq.trans #[bridge, children]⟩ 3
    power := fun e a exponent _ => do
      let r ← recur.integer (← mkAppM ``powExpansion #[a, exponent])
      let bridge ← mkAppM ``powExpansion_eq #[a, exponent]
      finish e { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 3
    conditional := fun e p inst yes no a b => do
      let reflected ← Lynth.Finite.Procedure.reflectPropRuntime p
        (some (← get).bits.fvarId!) (some finiteIndex)
      let c ← recur.boolean reflected.value
      let term ← mkAppM ``BVInt.select #[c.term, a.term, b.term]
      let bridge ← mkAppM ``BVInt.eval_select
        #[(← get).assignment, c.term, a.term, b.term, reflected.value, c.proof]
      let operation ← withLocalDeclD `x intTy fun x => withLocalDeclD `y intTy fun y => do
        mkLambdaFVars #[x, y] (← mkAppM ``cond #[reflected.value, x, y])
      let children ← mkAppM ``congrArg₂ #[operation, a.proof, b.proof]
      let conditional ← mkAppOptM ``BVWord.value_conditional
        #[some intTy, some reflected.value, some p, some inst, some yes, some no,
          some reflected.proof]
      finish e ⟨term,
        ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``Eq.trans #[children, conditional]]⟩ 3
    atom := fun e => do
      if e.isAppOf ``List.foldl then
        if let some result ← metadataCollection? recur e 3 then return result
        if let some result ← scalarFold? recur e 3 then return result
      if e.isAppOf ``List.getD then
        if let some result ← metadataCollection? recur e 3 then return result
        if let some result ← listRead? recur e 3 then return result
      if let some (_, a) := e.app2? ``BitVec.toInt then
        let r ← recur.vector a
        let proof ← mkAppM ``congrArg #[mkApp (mkConst ``BitVec.toInt) (← r.width), r.proof]
        return ← finish e ⟨r.term, proof⟩ 3
      if !e.containsFVar (← get).bits.fvarId! then
        let reduced ← whnfHeadPred e fun value => return (← intHead? value).isNone
        if reduced != e && (← intHead? reduced).isSome then return ← finish e (← recur.integer reduced) 3
        let expanded ← mkAppM ``signedMagnitude #[e]
        let r ← recur.integer expanded
        let bridge ← mkAppM ``signedMagnitude_eq #[e]
        return ← finish e { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 3
      let primitive ← whnfHeadPred e fun value =>
        return (← intHead? value).isNone && !value.isAppOf ``List.getD &&
          !value.isAppOf ``List.foldl && !value.isAppOf ``Finset.sum
      if primitive != e then
        if (← intHead? primitive).isSome || primitive.isAppOf ``List.getD ||
            primitive.isAppOf ``List.foldl || primitive.isAppOf ``Finset.sum then
          return ← finish e (← recur.integer primitive) 3
      if let some result ← finiteFoldInside? recur e 3 then return result
      if let some result ← transport? recur primitive 3 then return ← finish e result 3
      if let some (distributed, bridge) ← conditionalInside e intTy then
        let r ← recur.integer distributed
        return ← finish e { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 3
      if let some result ← exposedApplication? recur e 3 then return result
      if let some result ← finiteApplication recur e 3 then return result
      if let some result ← metadataCase? recur e 3 then return result
      let reduced ← whnfHeadPred e fun value => do
        return (← intHead? value).isNone && !value.isAppOfArity ``BitVec.toInt 2 &&
          !value.isAppOf ``List.getD && !value.isAppOf ``List.foldl
      if reduced == e then throwError "word: no bounded integer representation for {e}"
      finish e (← recur.integer reduced) 3
  } source

@[noinline] private partial def reifyNatural (recur : Reifiers) (source : Expr) : M Word := do
  if let some result := (← get).naturals[source]? then return result
  let result ← interpretNaturals {
    lookup? := some fun e => do
      if let some result := (← get).naturals[e]? then return some result
      if let some result ← binding? e 0 then return some (← finish e result 0)
      if let some (lowered, equality) ← SlotRankMeta.lower? e then
        let result ← recur.natural lowered
        let connected ← mkAppM ``Eq.trans #[result.proof, ← mkAppM ``Eq.symm #[equality]]
        return some (← finish e { result with proof := connected } 0)
      if let some result ← primitiveRecursion? recur e 0 then return some result
      if (← natHead? e .extended).isNone then
        if let some result ← observedListRead? recur e 0 then return some result
      if let some result ← finiteSetNCard? recur e then return some result
      if let some result ← finiteSetSum? recur e 0 then return some result
      if hasIndexedValue e then
        if (← natHead? e .extended).isNone then
          if let some result ← finiteApplication recur e 0 true then return some result
      if !e.containsFVar (← get).bits.fvarId! &&
          !e.isAppOfArity ``Fin.val 2 && !e.isAppOfArity ``BitVec.toNat 2 then
        if let some result ← metadataComputation? recur e 0 then return some result
        return some (← metadataNatural e)
      return none
    save? := some fun e r => modify fun s => { s with naturals := s.naturals.insert e r }
    numeral := numeral
    binary := fun e op _ _ a b => natBinary e op a b
    bitwise? := some fun e operation _ _ a b => do
      let operator := bitsOpExpr operation
      let term ← mkAppM ``BVNatBits.binary #[operator, a.term, b.term]
      if operation == .shiftLeft then
        if let some width ← getNatValue? (← whnf (← circuitWidth term)) then
          if width > Lynth.FinSearch.Detect.maxCells then throwError "word: shift capacity budget"
      let proof ← mkAppM ``BVNatBits.eval_binary
        #[(← get).assignment, operator, a.term, b.term]
      let children ← mkAppM ``congrArg₂
        #[mkApp (mkConst ``NatBitsOp.eval) operator, a.proof, b.proof]
      finish e ⟨term, ← mkAppM ``Eq.trans #[proof, children]⟩ 0
    finValue := fun e _ a => do
      if let some (width, value) := a.app2? ``BitVec.toFin then
        let result ← recur.vector value
        let projection := mkApp (mkConst ``BitVec.toNat) width
        let proof ← mkAppM ``congrArg #[projection, result.proof]
        return ← finish e ⟨result.term, proof⟩ 0
      if !e.containsFVar (← get).bits.fvarId! then
        let value ← mkAppM ``NatWord.ofFin #[a]
        let term ← mkAppM ``BVExpr.const #[← mkAppM ``NatWord.word #[value]]
        finish e ⟨term, ← mkAppM ``NatWord.value_ofFin #[a]⟩ 0
      else
        let primary := (← get).bits.fvarId!
        let value ← whnfHeadPred a fun value => pure (value.containsFVar primary)
        if !value.containsFVar primary then
          let encoded ← mkAppM ``NatWord.ofFin #[value]
          let term ← mkAppM ``BVExpr.const #[← mkAppM ``NatWord.word #[encoded]]
          return ← finish e ⟨term, ← mkAppM ``NatWord.value_ofFin #[value]⟩ 0
        let reduced := match value.app3? ``Fin.mk with
          | some (_, raw, _) => raw
          | none => e
        if reduced == e then
          if let some result ← finiteFoldInside? recur e 0 then return result
          if let some (distributed, bridge) ← conditionalInside e natTy then
            let r ← recur.natural distributed
            return ← finish e { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 0
          if let some result ← finiteApplication recur e 0 then return result
          if let some result ← metadataCase? recur e 0 true then return result
          if value.isAppOfArity ``ite 5 then
            let args := value.getAppArgs
            let yes := mkApp e.appFn! args[3]!
            let no := mkApp e.appFn! args[4]!
            let distributed ← mkAppOptM ``ite
              #[some natTy, some args[1]!, some args[2]!, some yes, some no]
            let r ← recur.natural distributed
            let bridge ← mkAppOptM ``Reflection.applyConditional
              #[some args[0]!, some natTy, some e.appFn!, some args[1]!, some args[2]!,
                some args[3]!, some args[4]!]
            return ← finish e { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 0
          throwError "word: finite projection did not reduce {e}; head {value.getAppFn} / {value.getAppNumArgs}: {value}"
        if let some result ← canonicalNatural? recur e reduced then return ← finish e result 0
        finish e (← recur.natural reduced) 0
    conditional := fun e p inst yes no a b => do
      let reflected ← Lynth.Finite.Procedure.reflectPropRuntime p
        (some (← get).bits.fvarId!) (some finiteIndex)
      let c ← recur.boolean reflected.value
      let term ← mkAppM ``BVWord.natSelect #[c.term, a.term, b.term]
      let bridge ← mkAppM ``BVWord.eval_natSelect
        #[(← get).assignment, c.term, a.term, b.term, reflected.value, c.proof]
      let operation ← withLocalDeclD `x natTy fun x => withLocalDeclD `y natTy fun y => do
        mkLambdaFVars #[x, y] (← mkAppM ``cond #[reflected.value, x, y])
      let children ← mkAppM ``congrArg₂ #[operation, a.proof, b.proof]
      let conditional ← mkAppOptM ``BVWord.value_conditional
        #[some natTy, some reflected.value, some p, some inst, some yes, some no,
          some reflected.proof]
      let proof ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``Eq.trans #[children, conditional]]
      finish e ⟨term, proof⟩ 0
    power := fun e a exponent base => do
      let count? ← getNatValue? (← whnf exponent)
      if count?.isNone then
        let exponent ← recur.natural exponent
        let term ← mkAppM ``BVWord.natPower #[base.term, exponent.term]
        let some width ← getNatValue? (← whnf (← circuitWidth term))
          | throwError "word: symbolic exponent capacity needs a typed bound"
        if width > Lynth.FinSearch.Detect.maxCells then throwError "word: exponent capacity budget"
        let bridge ← mkAppM ``BVWord.eval_natPower #[(← get).assignment, base.term, exponent.term]
        let children ← mkAppM ``congrArg₂ #[mkConst ``Nat.pow, base.proof, exponent.proof]
        return ← finish e ⟨term, ← mkAppM ``Eq.trans #[bridge, children]⟩ 0
      let count := count?.getD 0
      if count > Lynth.FinSearch.Detect.maxCells then throwError "word: power budget"
      let mut result ← numeral (mkNatLit 1) 1
      for i in [:count] do
        let value := mkApp2 (mkConst ``Nat.pow) a (mkNatLit (i + 1))
        let product := mkApp2 (mkConst ``Nat.mul)
          (mkApp2 (mkConst ``Nat.pow) a (mkNatLit i)) a
        let r ← natBinary product .mul result base
        let bridge ← mkAppM ``Eq.symm #[← mkAppM ``Nat.pow_succ #[a, mkNatLit i]]
        result ← finish value { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 0
      finish e result 0
    atom := fun e => do
      let cleaned ← CaseMeta.discardUnused e (← get).bits.fvarId!
      if cleaned != e then return ← finish e (← recur.natural cleaned) 0
      if let some result ← finiteSetNCard? recur e then return result
      if !e.containsFVar (← get).bits.fvarId! && !e.isAppOfArity ``BitVec.toNat 2 then
        return ← metadataNatural e
      if let some result ← finiteSetCard? recur e then return result
      if e.isAppOf ``List.length || e.isAppOf ``List.sum || e.isAppOf ``List.getD ||
          e.isAppOf ``List.foldl || e.isAppOf ``List.findIdx || e.isAppOf ``List.idxOf then
        if let some result ← metadataCollection? recur e 0 then return result
      if let some result ← scalarFold? recur e 0 then return result
      if let some result ← listRead? recur e 0 then return result
      if let some result ← naturalList? recur e then return result
      if e.isAppOfArity ``Int.toNat 1 || e.isAppOfArity ``Int.natAbs 1 then
        let a := e.appArg!
        let r ← recur.integer a
        let isAbs := e.isAppOfArity ``Int.natAbs 1
        let term ← mkAppM (if isAbs then ``BVInt.natAbs else ``BVInt.toNat) #[r.term]
        let bridge ← mkAppM (if isAbs then ``BVInt.eval_natAbs else ``BVInt.eval_toNat)
          #[(← get).assignment, r.term]
        let child ← mkAppM ``congrArg
          #[mkConst (if isAbs then ``Int.natAbs else ``Int.toNat), r.proof]
        return ← finish e ⟨term, ← mkAppM ``Eq.trans #[bridge, child]⟩ 0
      if let some (_, a) := e.app2? ``BitVec.toNat then
        let r ← recur.vector a
        let proof ← mkAppM ``congrArg #[mkApp (mkConst ``BitVec.toNat) (← r.width), r.proof]
        return ← finish e ⟨r.term, proof⟩ 0
      let primitive ← exposeNatural e
      if primitive != e then
        if (← natHead? primitive .extended).isSome || primitive.isAppOf ``List.length ||
            primitive.isAppOf ``List.sum || primitive.isAppOf ``List.getD ||
            primitive.isAppOf ``List.countP ||
            primitive.isAppOf ``List.foldl || primitive.isAppOf ``List.findIdx ||
            primitive.isAppOf ``List.idxOf || primitive.isAppOf ``Finset.card ||
            primitive.isAppOf ``Slots.rank ||
            primitive.isAppOf ``Finset.sum || primitive.isAppOf ``Set.ncard then
          return ← finish e (← recur.natural primitive) 0
      if let some result ← finiteFoldInside? recur e 0 then return result
      if let some result ← transport? recur primitive 0 then return ← finish e result 0
      if let some (distributed, bridge) ← conditionalInside e natTy then
        let r ← recur.natural distributed
        return ← finish e { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 0
      if let some result ← exposedApplication? recur e 0 then return result
      if let some result ← finiteApplication recur e 0 then return result
      if let some result ← metadataCase? recur e 0 then return result
      let reduced ← exposeNatural e
      if reduced.getAppFn.isConstOf ``Bool.rec then
        let args := reduced.getAppArgs
        if args.size == 4 then
          if !(← isDefEq (← inferType args[1]!) natTy) ||
              !(← isDefEq (← inferType args[2]!) natTy) then
            throwError "word: natural Boolean eliminator expected"
          let c ← recur.boolean args[3]!
          let a ← recur.natural args[2]!
          let b ← recur.natural args[1]!
          let term ← mkAppM ``BVWord.natSelect #[c.term, a.term, b.term]
          let bridge ← mkAppM ``BVWord.eval_natSelect
            #[(← get).assignment, c.term, a.term, b.term, args[3]!, c.proof]
          let operation ← withLocalDeclD `x natTy fun x => withLocalDeclD `y natTy fun y => do
            mkLambdaFVars #[x, y] (← mkAppM ``cond #[args[3]!, x, y])
          let children ← mkAppM ``congrArg₂ #[operation, a.proof, b.proof]
          return ← finish e ⟨term, ← mkAppM ``Eq.trans #[bridge, children]⟩ 0
      if reduced == e then throwError "word: no bounded representation for {e}"
      finish e (← recur.natural reduced) 0
  } source
  return result

@[noinline] private def pairwiseList? (recur : Reifiers) (source : Expr) : M (Option Word) := do
  unless source.isAppOfArity ``Reflection.pairwise 3 do return none
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let arguments := source.getAppArgs
    let view ← SlotsMeta.reify state.bits.fvarId! arguments[1]!
    let lowered ← mkAppM ``Slots.pairwise #[view.slots, arguments[2]!]
    let result ← recur.boolean lowered
    let layout ← mkAppM ``Slots.pairwise_toList #[view.slots, arguments[2]!]
    let context ← withLocalDeclD `values (← inferType arguments[1]!) fun values => do
      mkLambdaFVars #[values] (← mkAppM ``Reflection.pairwise #[values, arguments[2]!])
    let equality ← mkAppM ``Eq.trans #[layout, ← mkAppM ``congrArg #[context, view.proof]]
    let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, equality]
    return some (← finish source
      { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1)
  catch ex =>
    trace[lynth.word] "pairwise list: {ex.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def zipAll? (recur : Reifiers) (source : Expr) : M (Option Word) := do
  unless source.isAppOfArity ``List.all 3 do return none
  let arguments := source.getAppArgs
  let values ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred arguments[1]! fun value => pure (!value.isAppOf ``List.zip)
  unless values.isAppOfArity ``List.zip 4 do return none
  let state ← get
  let checkpoint ← Meta.saveState
  try
    let zipped := values.getAppArgs
    let left ← SlotsMeta.reify state.bits.fvarId! zipped[2]!
    let right ← SlotsMeta.reify state.bits.fvarId! zipped[3]!
    let lowered ← mkAppM ``Slots.allZip #[left.slots, right.slots, arguments[2]!]
    let result ← recur.boolean lowered
    let layout ← mkAppM ``Slots.allZip_toList #[left.slots, right.slots, arguments[2]!]
    let context ← withLocalDeclD `left (← inferType zipped[2]!) fun left => do
      withLocalDeclD `right (← inferType zipped[3]!) fun right => do
        mkLambdaFVars #[left, right] (← mkAppM ``List.all
          #[← mkAppM ``List.zip #[left, right], arguments[2]!])
    let meaning ← mkAppM ``congrArg₂ #[context, left.proof, right.proof]
    let equality ← mkExpectedTypeHint (← mkAppM ``Eq.trans #[layout, meaning])
      (← mkEq lowered source)
    checkWithKernel equality
    let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, equality]
    return some (← finish source
      { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1)
  catch exception =>
    trace[lynth.word] "zip predicate: {exception.toMessageData}"
    checkpoint.restore
    set state
    return none

@[noinline] private def dependentBoolean (recur : Reifiers) (source : Expr) : M Word := do
  let arguments := source.getAppArgs
  let state ← get
  let reflected ← Lynth.Finite.Procedure.reflectPropRuntime arguments[1]!
    (some state.bits.fvarId!) (some finiteIndex)
  let condition ← recur.boolean reflected.value
  let base ← get
  let branch (predicate function : Expr) : M (Expr × Expr × Nat) := do
    withLocalDeclD `proof predicate fun proof => do
      let result ← recur.boolean (mkApp function proof)
      let term ← instantiateMVars result.term
      if term.containsFVar proof.fvarId! || (← inferType term).containsFVar proof.fvarId! then
        throwError "word: dependent branch retains a proof in its circuit"
      return (term, ← mkLambdaFVars #[proof] result.proof, (← get).nodes)
  let (yes, yesProof, count) ← branch arguments[1]! arguments[3]!
  set { base with nodes := count }
  let (no, noProof, count) ← branch (← mkAppM ``Not #[arguments[1]!]) arguments[4]!
  set { base with nodes := count }
  let term ← mkAppM ``BVWord.select #[condition.term, yes, no]
  let proof ← mkAppOptM ``BVWord.eval_dependentSelect
    #[some state.assignment, some condition.term, some yes, some no, some arguments[1]!,
      some arguments[2]!, some reflected.value, some arguments[3]!, some arguments[4]!,
      some condition.proof, some reflected.proof, some yesProof, some noProof]
  finish source ⟨term, proof⟩ 1

@[noinline] private partial def reifyBoolean (recur : Reifiers) (source : Expr) : M Word := do
  let s ← get
  if let some result := s.booleans[source]? then return result
  if hasIndexedValue source then
    if !(← booleanPrimitive s.bits source) then
      if let some result ← finiteApplication recur source 1 true then return result
  let cleaned ← CaseMeta.discardUnused source s.bits.fvarId!
  if cleaned != source then return ← finish source (← recur.boolean cleaned) 1
  if s.activeBooleans.contains source then throwError "word: cyclic Boolean reduction for {source}"
  modify fun s => { s with activeBooleans := s.activeBooleans.insert source }
  if source.isAppOfArity ``decide 2 || !(← booleanPrimitive s.bits source) then
    if let some result ← observedListRead? recur source 1 then return result
  if let some result ← finiteSetSum? recur source 1 then return result
  if !source.containsFVar s.bits.fvarId! then
    if let some result ← metadataComputation? recur source 1 then return result
    unless ← noncomputableData source do
      let term ← mkAppM ``BVWord.bool #[source]
      return ← finish source ⟨term,
        ← mkAppM ``BVWord.eval_bool #[s.assignment, source]⟩ 1
  if source.isAppOfArity ``Reachability.positive 4 ||
      source.isAppOfArity ``Reachability.reflexive 4 then
    let arguments := source.getAppArgs
    if !arguments[3]!.containsFVar s.bits.fvarId! then
      let index := arguments[1]!
      let mut edges := arguments[2]!
      if source.isAppOf ``Reachability.reflexive then
        edges ← withLocalDeclD `fromVertex arguments[0]! fun fromVertex => do
          withLocalDeclD `toVertex arguments[0]! fun toVertex => do
            let same ← mkDecide (← mkEq (← mkAppM ``Index.find #[index, fromVertex])
              (← mkAppM ``Index.find #[index, toVertex]))
            mkLambdaFVars #[fromVertex, toVertex]
              (← mkAppM ``Bool.or #[same, mkApp2 edges fromVertex toVertex])
      let size ← mkAppM ``Index.size #[index]
      let (rows, correct) ← withLocalDeclD `fromIndex (finTyExpr size) fun fromIndex => do
        withLocalDeclD `toIndex (finTyExpr size) fun toIndex => do
          let fromVertex ← mkAppM ``Index.get #[index, fromIndex]
          let toVertex ← mkAppM ``Index.get #[index, toIndex]
          let row ← recur.boolean (mkApp2 edges fromVertex toVertex)
          return (← mkLambdaFVars #[fromIndex, toIndex] row.term,
            ← mkLambdaFVars #[fromIndex, toIndex] row.proof)
      let matrix ← mkAppM ``BVReachability.compute #[index, rows]
      let fromVertex ← mkAppM ``Prod.fst #[arguments[3]!]
      let toVertex ← mkAppM ``Prod.snd #[arguments[3]!]
      let term ← mkAppM ``BVReachability.query #[index, matrix, fromVertex, toVertex]
      let proof ← mkAppM ``BVReachability.eval_query
        #[s.assignment, index, rows, edges, correct, fromVertex, toVertex]
      return ← finish source ⟨term, proof⟩ 1
    let theoremName := if source.isAppOf ``Reachability.positive then
        ``Reachability.positive_eq_fold else ``Reachability.reflexive_eq_fold
    let equation ← mkAppM theoremName #[arguments[1]!, arguments[2]!]
    let equation ← mkAppM ``congrFun #[equation, arguments[3]!]
    let some (_, _, lowered) := (← inferType equation).eq?
      | throwError "word: finite closure bridge is not an equality"
    let result ← recur.boolean lowered
    let bridge ← mkAppM ``congrArg
      #[mkConst ``BitVec.ofBool, ← mkAppM ``Eq.symm #[equation]]
    return ← finish source { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1
  if source.isAppOfArity ``dite 5 then
    if !source.getAppArgs[1]!.containsFVar s.bits.fvarId! then
      if let some result ← metadataCase? recur source 1 then return result
    return ← dependentBoolean recur source
  if source.isAppOf ``List.getD then
    if let some result ← metadataCollection? recur source 1 then return result
    if let some result ← listRead? recur source 1 then return result
  if source.getAppFn == s.bits then
    let args := source.getAppArgs
    unless args.size == 1 do throwError "word: input application arity"
    let index ← mkAppM ``Fin.val #[args[0]!]
    let r ← recur.natural index
    let term ← mkAppM ``BVWord.read #[s.inputs, r.term]
    let proof ← mkAppM ``BVWord.eval_read #[s.bits, r.term, args[0]!, r.proof]
    return ← finish source ⟨term, proof⟩ 1
  if let some (_, value, position) := source.app3? ``BitVec.getLsbD then
    let word ← recur.vector value
    let index ← recur.natural position
    let term ← mkAppM ``BVWord.readBit #[word.term, index.term]
    let proof ← mkAppM ``BVWord.eval_readBit
      #[s.assignment, word.term, index.term, value, position, word.proof, index.proof]
    return ← finish source ⟨term, proof⟩ 1
  if let some (value, position) := source.app2? ``Nat.testBit then
    let word ← recur.natural value
    let index ← recur.natural position
    let term ← mkAppM ``BVWord.readBit #[word.term, index.term]
    let proof ← mkAppM ``BVWord.eval_natBit
      #[s.assignment, word.term, index.term, value, position, word.proof, index.proof]
    return ← finish source ⟨term, proof⟩ 1
  -- Retain the native consumer while its finite argument is selected. Its
  -- kernel recursion auxiliaries are proof-reduction artifacts, not native functions.
  if source.isAppOfArity ``Reflection.pairwise 3 then
    if let some result ← pairwiseList? recur source then return result
    if let some result ← finiteApplication recur source then return result
  if source.isAppOfArity ``List.all 3 then
    if let some result ← zipAll? recur source then return result
  if source.isAppOfArity ``List.all 3 || source.isAppOfArity ``List.any 3 ||
      source.isAppOfArity ``List.foldl 5 then
    if let some result ← metadataCollection? recur source 1 then return result
    let context ← get
    let checkpoint ← Meta.saveState
    let result ← try booleanList recur source catch ex => do
      trace[lynth.word] "list Boolean: {ex.toMessageData}"
      checkpoint.restore
      set context
      pure none
    if let some result := result then return result
    if let some result ← finiteApplication recur source then return result
  if source.isAppOfArity ``Decidable.rec 5 then
    let args := source.getAppArgs
    let decision ← mkAppOptM ``decide #[some args[0]!, some args[4]!]
    if ← isDefEq source decision then
      return ← finish source (← recur.boolean decision) 1
  if let some (a, b) := source.app2? ``Nat.beq then
    return ← comparison recur source 3 a b
  if let some (a, b) := source.app2? ``Nat.ble then return ← comparison recur source 4 a b
  if let some (a, b) := source.app2? ``Nat.blt then return ← comparison recur source 5 a b
  if let some (p, decision) := source.app2? ``decide then
    let p ← whnfHeadPred p fun value => do
      if (← FiniteSetMeta.membership? value).isSome then return false
      pure (!(value.isAppOfArity ``Eq 3 || value.isAppOfArity ``Nat.lt 2 ||
        value.isAppOfArity ``Nat.le 2 || value.isAppOfArity ``Int.lt 2 ||
        value.isAppOfArity ``Int.le 2))
    if let some (normalized, equality) ← FiniteSetMeta.normalize? p then
      let reflected ← Lynth.Finite.Procedure.reflectPropRuntime normalized
        (some s.bits.fvarId!) (some finiteIndex)
      let result ← recur.boolean reflected.value
      let bridge ← mkAppM ``Iff.symm #[← mkAppM ``Eq.to_iff #[equality]]
      let connected ← mkAppM ``Iff.trans #[reflected.proof, bridge]
      let equal ← mkAppOptM ``Reflection.decision_equal
        #[some p, some decision, some reflected.value, some connected]
      let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, equal]
      return ← finish source { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1
    if let some (values, item) ← FiniteSetMeta.membership? p then
      if !values.containsFVar s.bits.fvarId! then
        let context ← withLocalDeclD `value (← inferType item) fun value => do
          mkLambdaFVars #[value] (← mkDecide (← mkAppM ``Membership.mem #[values, value]))
        if let some result ← finiteApplication recur (mkApp context item) then
          return ← finish source result 1
    if let some (ty, a, b) := p.eq? then
      if ← isDefEq ty natTy then return ← comparison recur source 0 a b
      if ← isDefEq ty intTy then return ← intComparison recur source 0 a b
      if (← bitvecWidth ty).isSome then
        let left ← recur.vector a
        let right ← recur.vector b
        let term ← mkAppM ``BVWord.equal #[left.term, right.term]
        let proof ← mkAppM ``BVWord.vector_equal
          #[s.assignment, left.term, right.term, a, b, decision, left.proof, right.proof]
        return ← finish source ⟨term, proof⟩ 1
      if (← whnf ty).isAppOfArity ``List 1 then
        if let some result ← listEquality? recur source p decision a b then return result
      if (← whnf ty).isAppOfArity ``Fin 1 then
        let x ← mkAppM ``Fin.val #[a]
        let y ← mkAppM ``Fin.val #[b]
        let value ← mkDecide (← mkEq x y)
        let r ← comparison recur value 0 x y
        let bridge ← mkAppM ``BVWord.fin_decision_equal #[a, b]
        return ← finish source { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 1
      let index? ← try pure (some (← Lynth.Finite.IndexMeta.derive ty)) catch _ => pure none
      if let some index := index? then
        let left ← mkAppM ``Index.find #[index, a]
        let right ← mkAppM ``Index.find #[index, b]
        let x ← mkAppM ``Fin.val #[left]
        let y ← mkAppM ``Fin.val #[right]
        let r ← comparison recur (← mkDecide (← mkEq x y)) 0 x y
        let bridge ← mkAppM ``BVWord.index_decision_equal #[index, a, b, decision]
        return ← finish source { r with proof := ← mkAppM ``Eq.trans #[r.proof, bridge] } 1
      let before ← get
      let checkpoint ← Meta.saveState
      try
        let left ← ComputationMeta.expose a
        let right ← ComputationMeta.expose b
        let proposition ← mkEq left right
        let equality ← synthInstance (← mkAppM ``DecidableEq #[ty])
        let canonicalDecision := mkApp2 equality left right
        let expanded ← mkAppOptM ``decide #[some proposition, some canonicalDecision]
        if let some result ← finiteApplication recur expanded then
          let correct ← mkAppOptM ``Reflection.decision
            #[some proposition, some canonicalDecision]
          let correct ← mkExpectedTypeHint correct
            (← mkAppM ``Iff #[← mkEq expanded (mkConst ``Bool.true), p])
          let connected ← mkAppOptM ``Reflection.decision_equal
            #[some p, some decision, some expanded, some correct]
          let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, connected]
          return ← finish source
            { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1
      catch exception =>
        trace[lynth.word] "applied computation: {exception.toMessageData}"
      checkpoint.restore
      set before
    if let some (a, b) := p.app2? ``Nat.lt then return ← comparison recur source 1 a b
    if let some (a, b) := p.app2? ``Nat.le then
      return ← comparison recur source 2 a b
    if let some (a, b) := p.app2? ``Int.lt then return ← intComparison recur source 1 a b
    if let some (a, b) := p.app2? ``Int.le then return ← intComparison recur source 2 a b
    -- Decisions of composed propositions use the same logical reflection as
    -- top-level predicates. Unfolding their Decidable instances can otherwise
    -- return to the original decision through a kernel recursor.
    let reflected ← Lynth.Finite.Procedure.reflectPropRuntime p
      (some s.bits.fvarId!) (some finiteIndex)
    unless reflected.value == source || (← get).activeBooleans.contains reflected.value do
      let result ← recur.boolean reflected.value
      let equal ← mkAppOptM ``Reflection.decision_equal
        #[some p, some decision, some reflected.value, some reflected.proof]
      let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, equal]
      return ← finish source { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1
  if let some result ← finiteFoldInside? recur source 1 then return result
  let plan? ← try
    pure (some (← Lynth.Finite.Procedure.classifyBool s.bits source))
    catch _ => pure none
  let some plan := plan? | do
    if let some result ← transport? recur source 1 then return result
    if let some (distributed, bridge) ← conditionalInside source boolTy then
      let r ← recur.boolean distributed
      let h ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
      return ← finish source { r with proof := ← mkAppM ``Eq.trans #[r.proof, h] } 1
    unless ← booleanPrimitive s.bits source do
      if let some result ← finiteApplication recur source then return result
    if let some result ← exposedApplication? recur source 1 then return result
    if let some result ← metadataCase? recur source 1 then return result
    throwError "word: unsupported Boolean primitive {source}"
  match plan with
  | .constant value =>
    let term ← mkAppM ``BVWord.bool #[value]
    finish source ⟨term, ← mkAppM ``BVWord.eval_bool #[s.assignment, value]⟩ 1
  | .input _ => throwError "word: input was not connected"
  | .binary op a b => boolBinary source op (← recur.boolean a) (← recur.boolean b) a b
  | .alias reduced =>
    let preserved ← exposeBoolean s.bits source
    if preserved != source then
      if ← booleanPrimitive s.bits preserved then return ← finish source (← recur.boolean preserved) 1
    unless (source.find? (·.isAppOf ``Guarded.value)).isSome do
      if let some result ← metadataCase? recur source 1 then return result
    if let some (distributed, bridge) ← conditionalInside source boolTy then
      let result ← recur.boolean distributed
      let bridge ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
      return ← finish source { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 1
    if let some result ← finiteApplication recur source then return result
    if let some result ← exposedApplication? recur source 1 then return result
    finish source (← recur.boolean (if preserved != source then preserved else reduced)) 1
  | .conditional c yes no bridge =>
    let condition ← recur.boolean c
    let a ← recur.boolean yes
    let b ← recur.boolean no
    let term ← mkAppM ``BVWord.select #[condition.term, a.term, b.term]
    let semantic ← mkAppM ``BVWord.eval_booleanSelect
      #[s.assignment, condition.term, a.term, b.term, c, yes, no, condition.proof, a.proof, b.proof]
    let transported ← mkAppM ``congrArg #[mkConst ``BitVec.ofBool, bridge]
    finish source ⟨term, ← mkAppM ``Eq.trans #[semantic, transported]⟩ 1

@[noinline] private partial def reifyVector (recur : Reifiers) (source : Expr) : M Word := do
  let s ← get
  if let some result := s.vectors[source]? then return result
  -- A fold can expose a scalar accumulator as the evaluation of its
  -- existing circuit, including through integer representation changes.
  if let some (_, assignment, circuit) := source.app3? ``BVExpr.eval then
    unless circuit.containsFVar s.bits.fvarId! ||
        (← inferType circuit).containsFVar s.bits.fvarId! do
      if ← isDefEq assignment s.assignment then
        return ← finish source ⟨circuit, ← mkEqRefl source⟩ 2
  if let some result ← observedListRead? recur source 2 then return result
  if let some result ← binding? source 2 then return ← finish source result 2
  if let some result ← finiteSetSum? recur source 2 then return result
  let some width ← bitvecWidth (← inferType source) | throwError "word: symbolic word width"
  if ← isDefEq source (← mkAppM ``BVInput.pack #[s.bits]) then
    let term ← mkAppOptM ``BVExpr.var #[some width, some (mkNatLit 0)]
    return ← finish source ⟨term, ← mkAppM ``BVInput.eval_input #[s.bits]⟩ 2
  if !source.containsFVar s.bits.fvarId! then
    if let some result ← metadataComputation? recur source 2 then return result
    let term ← mkAppM ``BVExpr.const #[source]
    return ← finish source ⟨term, ← mkEqRefl source⟩ 2
  if let some value := source.app1? ``BitVec.ofBool then
    return ← finish source (← recur.boolean value) 2
  if let some (width, value) := source.app2? ``BitVec.ofFin then
    let natural ← mkAppM ``Fin.val #[value]
    let word ← recur.natural natural
    let term ← mkAppM ``BVWord.resize #[width, word.term]
    let proof ← mkAppM ``BVWord.eval_ofFin #[s.assignment, word.term, value, word.proof]
    return ← finish source ⟨term, proof⟩ 2
  if let some (width, value) := source.app2? ``BitVec.ofNat then
    let word ← recur.natural value
    let term ← mkAppM ``BVWord.resize #[width, word.term]
    let proof ← mkAppM ``BVWord.eval_ofNat #[s.assignment, width, word.term, value, word.proof]
    return ← finish source ⟨term, proof⟩ 2
  if let some (width, value) := source.app2? ``BitVec.ofInt then
    let word ← recur.integer value
    let term ← mkAppM ``BVInt.signResize #[width, word.term]
    let proof ← mkAppM ``BVWord.eval_ofInt #[s.assignment, width, word.term, value, word.proof]
    return ← finish source ⟨term, proof⟩ 2
  if source.isAppOfArity ``ite 5 || source.isAppOfArity ``cond 4 then
    let arguments := source.getAppArgs
    let propositional := source.isAppOfArity ``ite 5
    let condition ← if propositional then
        pure (some (← Lynth.Finite.Procedure.reflectPropRuntime arguments[1]!
          (some s.bits.fvarId!) (some finiteIndex)))
      else pure none
    let value := condition.map (·.value) |>.getD arguments[1]!
    let yes := arguments[if propositional then 3 else 2]!
    let no := arguments[if propositional then 4 else 3]!
    let c ← recur.boolean value
    let a ← recur.vector yes
    let b ← recur.vector no
    let term ← mkAppM ``BVWord.select #[c.term, a.term, b.term]
    let proof ← mkAppM ``BVWord.eval_valueSelect
      #[s.assignment, c.term, a.term, b.term, value, yes, no, c.proof, a.proof, b.proof]
    let proof ← if let some condition := condition then do
        let bridge ← mkAppOptM ``BVWord.value_conditional
          #[some arguments[0]!, some value, some arguments[1]!, some arguments[2]!,
            some yes, some no, some condition.proof]
        mkAppM ``Eq.trans #[proof, bridge]
      else pure proof
    return ← finish source ⟨term, proof⟩ 2
  if source.isAppOf ``List.getD then
    if let some result ← metadataCollection? recur source 2 then return result
    if let some result ← listRead? recur source 2 then return result
  if let some (_, bits) := source.app2? ``BVInput.pack then
    let (function, connected) ← withLocalDeclD `i (finTyExpr width) fun i => do
      let row ← recur.boolean (mkApp bits i)
      return (← mkLambdaFVars #[i] row.term, ← mkLambdaFVars #[i] row.proof)
    let term ← mkAppM ``BVWord.assemble #[width, function]
    let proof ← mkAppM ``BVWord.assemble_correct #[s.assignment, function, bits, connected]
    return ← finish source ⟨term, proof⟩ 2
  let reduced ← whnfHeadPred source fun value =>
    pure (!([``List.getD, ``ite, ``cond, ``Bool.rec, ``Bool.casesOn, ``BVInput.pack,
      ``BitVec.ofNat, ``BitVec.ofInt, ``BitVec.ofBool, ``Finset.sum,
      ``Nat.rec].any value.isAppOf))
  if reduced != source then
    if [``List.getD, ``ite, ``cond, ``BVInput.pack, ``BitVec.ofNat,
        ``BitVec.ofInt, ``BitVec.ofBool, ``Finset.sum, ``Nat.rec].any reduced.isAppOf then
      return ← finish source (← recur.vector reduced) 2
  if let some result ← transport? recur reduced 2 then return ← finish source result 2
  if let some (distributed, bridge) ← conditionalInside source (mkApp (mkConst ``BitVec) width) then
    let result ← recur.vector distributed
    return ← finish source { result with proof := ← mkAppM ``Eq.trans #[result.proof, bridge] } 2
  if let some result ← finiteFoldInside? recur source 2 then return result
  if let some result ← finiteApplication recur source 2 then return result
  if let some result ← metadataCase? recur source 2 then return result
  if reduced == source then throwError "word: unsupported word primitive {source}"
  finish source (← recur.vector reduced) 2

private inductive ReifyKind where
  | natural | integer | boolean | vector

private partial def reify (kind : ReifyKind) (source : Expr) : M Word := do
  let source := (← instantiateMVars source).headBeta
  let source ← SlotsMeta.normalizeRows source
  let label := match kind with
    | .natural => "Nat" | .integer => "Int" | .boolean => "Bool" | .vector => "BitVec"
  traceWordEvent s!"enter.{label}" source
  let recur : Reifiers := {
    natural := reify .natural
    integer := reify .integer
    boolean := reify .boolean
    vector := reify .vector
    index := fun type => do
      let index ← finiteIndex type
      if index.containsFVar (← get).bits.fvarId! then
        throwError "word: finite table support depends on the SAT assignment"
      return index
    presentation := fun type origin? => do
      let result ← if let some guarded := origin? then do
          let decision ← guardedDecision guarded finiteIndex
          let codec ← mkAppOptM ``Guarded.toCodec #[some type, some guarded, some decision]
          checkWithKernel codec
          pure (codec, some guarded)
        else sourcePresentation type
      if result.1.containsFVar (← get).bits.fvarId! then
        throwError "word: source presentation depends on the SAT assignment"
      return result }
  let kindCode := match kind with
    | .natural => 0 | .boolean => 1 | .vector => 2 | .integer => 3
  let state ← get
  let cached := match kind with
    | .natural => state.naturals[source]?
    | .integer => state.integers[source]?
    | .boolean => state.booleans[source]?
    | .vector => state.vectors[source]?
  if let some word := cached then return word
  reifiedFamily source kindCode do
    if let some word ← metadataDependent? recur source kindCode then return word
    if let some word ← primitiveRecursion? recur source kindCode then return word
    match kind with
    | .natural => reifyNatural recur source
    | .integer => reifyInteger recur source
    | .boolean => reifyBoolean recur source
    | .vector => reifyVector recur source

private def boolean (source : Expr) : M Word := reify .boolean source

/-- Keep a shared semantic interface and give the compiler its kernel-proved
executable presentation. Both declarations have the same closed telescope. -/
private def decoderPresentations (source : Expr) : MetaM (Expr × Expr × Expr) := do
  let semanticName ← mkAuxDeclName `_lynth_source_decode
  let semantic ← mkAuxDefinitionFor semanticName source (zetaDelta := true) (compile := false)
  let information ← getConstInfoDefn semanticName
  let nativeName ← mkAuxDeclName `_lynth_decode
  let nativeValue ← compilableRecursors information.value
  let nativeDefinition ← mkDefinitionValInferringUnsafe nativeName information.levelParams
    information.type nativeValue information.hints
  let declaration := Declaration.defnDecl nativeDefinition
  addDecl declaration
  compileDecl declaration
  let levels := information.levelParams.map Level.param
  let oldConstant := mkConst semanticName levels
  let newConstant := mkConst nativeName levels
  let expected ← mkEq oldConstant newConstant
  let proof ← mkExpectedTypeHint (← mkEqRefl oldConstant) expected
  checkWithKernel proof
  let certificate ← mkAuxTheorem expected proof (kind? := `lynth_decoder_correct)
  Lean.Compiler.CSimp.add certificate.getAppFn.constName! .local
  let native := mkAppN (mkConst nativeName semantic.getAppFn.constLevels!) semantic.getAppArgs
  let equality ← mkExpectedTypeHint (← mkEqRefl semantic) (← mkEq semantic native)
  return (semantic, native, equality)


private def translateCore (shape : Lynth.Witness.WitShape) :
    MetaM (Domain × Expr × Expr × Expr) := do
  tracePhase "domain.begin"
  let initialLayout ← domain shape.dom
  tracePhase "domain.end"
  let (semanticDecode, decode, decoderEquality) ← decoderPresentations initialLayout.decode
  let width ← initialLayout.width
  if let some n ← getNatValue? width then
    if n > Lynth.FinSearch.Detect.maxCells then throwError "word: input budget"
  withLocalDeclD `bits (← mkArrow (finTyExpr width) boolTy) fun bits => do
    tracePhase "logic.begin"
    let reflected ← Lynth.Finite.Procedure.reflectPropRuntime
      (mkApp shape.pred (mkApp semanticDecode bits)) (some bits.fvarId!) (some finiteIndex)
    tracePhase "logic.end"
    let initial : Context := {
      inputs := width
      bits := bits
      roots := ← ExprFamilyMeta.layoutRoots bits
      assignment := ← mkAppM ``BVInput.assignment #[bits] }
    let (word, state) ← (boolean reflected.value).run initial
    tracePhase "words.end"
    trace[lynth.word] "reflected {state.nodes} shared word nodes on {width} input bits"
    let literal ← mkAppM ``BVPred.getLsbD #[word.term, mkNatLit 0]
    let expr ← mkAppM ``BoolExpr.literal #[literal]
    let output ← mkAppM ``BVWord.output #[bits, word.term, reflected.value, word.proof]
    let he ← mkAppM ``congrArg #[← withLocalDeclD `b boolTy fun b => do
      mkLambdaFVars #[b] (← mkEq b (mkConst ``Bool.true)), output]
    let iff ← mkAppM ``Eq.to_iff #[he]
    let correct ← mkLambdaFVars #[bits] (← mkAppM ``Iff.trans #[iff, reflected.proof])
    let result ← mkAppOptM ``ReifiedBV.ofTotal
      #[some shape.dom, some shape.pred, some initialLayout.codec, some semanticDecode,
        some initialLayout.total,
        some expr, some correct]
    let valueEquality ← mkAppM ``congrFun #[decoderEquality, bits]
    let someFunction ← withLocalDeclD `value shape.dom fun value => do
      mkLambdaFVars #[value] (← mkAppM ``Option.some #[value])
    let total ← mkLambdaFVars #[bits] (← mkAppM ``Eq.trans
      #[mkApp initialLayout.total bits, ← mkAppM ``congrArg #[someFunction, valueEquality]])
    let layout := { initialLayout with decode := decode, total := total }
    let predicateEquality ← mkAppM ``congrArg #[shape.pred, valueEquality]
    let reflectedCorrect ← mkAppM ``Iff.trans
      #[reflected.proof, ← mkAppM ``Eq.to_iff #[predicateEquality]]
    tracePhase "reified.end"
    return (layout, result, ← mkLambdaFVars #[bits] reflected.value,
      ← mkLambdaFVars #[bits] reflectedCorrect)

private partial def metadataCandidate? (source : Expr) : MetaM (Option Expr) := do
  if !source.hasFVar && !source.hasLooseBVars && !source.hasExprMVar then
    let type ← whnf (← inferType source)
    if let some name := type.getAppFn.constName? then
      let environment ← getEnv
      if !([``Nat, ``Int, ``Bool, ``Unit, ``PUnit].contains name) &&
          !Lean.isClass environment name then
        if environment.find? name matches some (.inductInfo _) then
          let computable := source.getAppFn.constName?.all fun name =>
            !Lean.isNoncomputable environment name
          if computable then return some source
  match source with
  | .app function argument =>
    if let some candidate ← metadataCandidate? argument then return some candidate
    metadataCandidate? function
  | .lam _ type body _ | .forallE _ type body _ =>
    if let some candidate ← metadataCandidate? type then return some candidate
    metadataCandidate? body
  | .mdata _ body | .proj _ _ body => metadataCandidate? body
  | .letE _ _ value body _ =>
    if let some candidate ← metadataCandidate? value then return some candidate
    metadataCandidate? body
  | _ => return none

/-- Keep closed metadata computations out of symbolic type normalization.
The generated family is checked for every metadata value before application. -/
private def translate (shape : Lynth.Witness.WitShape) :
    MetaM (Domain × Expr × Expr × Expr) := do
  let candidate? ← metadataCandidate? shape.dom
  let candidate? ← if candidate?.isSome then pure candidate? else metadataCandidate? shape.pred
  if let some candidate := candidate? then
    let checkpoint ← Meta.saveState
    try
      return ← withLocalDeclD `metadata (← inferType candidate) fun metadata => do
        let predicate ← whnf shape.pred
        let predicate := predicate.replace fun e => if e == candidate then some metadata else none
        let subtype ← mkAppM ``Subtype #[predicate]
        let some stagedShape ← Lynth.Witness.classify subtype | throwError "word: staged relation"
        let (layout, reified, reflected, correct) ← translateCore stagedShape
        tracePhase "metadata.close.begin"
        let close (expression : Expr) : MetaM Expr := do
          let function ← mkLambdaFVars #[metadata] expression
          if ← isProof function then
            let function ← mkAuxTheorem (← inferType function) function
              (zetaDelta := true) (kind? := `lynth_metadata_correct)
            return mkApp function candidate
          let name ← mkAuxDeclName `_lynth_metadata
          let function ← mkAuxDefinitionFor name function (zetaDelta := true)
          return mkApp function candidate
        let layout := Domain.mk (← close layout.codec) (← close layout.decode) (← close layout.total)
        let result := (layout, ← close reified, ← close reflected, ← close correct)
        checkWithKernel result.2.1
        tracePhase "metadata.close.end"
        return result
    catch ex =>
      trace[lynth.word] "metadata staging: {ex.toMessageData}"
      checkpoint.restore
  translateCore shape

private unsafe def evalCnfUnsafe (e : Expr) : MetaM Lynth.Sat.CNF :=
  evalExpr Lynth.Sat.CNF (mkConst ``Lynth.Sat.CNF) e

@[implemented_by evalCnfUnsafe] private opaque evalCnf (e : Expr) : MetaM Lynth.Sat.CNF

private unsafe def evalNatUnsafe (e : Expr) : MetaM Nat := evalExpr Nat natTy e
@[implemented_by evalNatUnsafe] private opaque evalNat (e : Expr) : MetaM Nat

private def compiler (shape : Lynth.Witness.WitShape) (reified : Expr) : MetaM Expr := do
  tracePhase "compiler.begin"
  let reified ← mkAppM ``ReifiedBV.share #[reified]
  let family ← withLocalDeclD `input (mkConst ``Unit) fun input => mkLambdaFVars #[input] reified
  let outputs ← withLocalDeclD `input (mkConst ``Unit) fun input => mkLambdaFVars #[input] shape.dom
  let predicate ← withLocalDeclD `input (mkConst ``Unit) fun input => mkLambdaFVars #[input] shape.pred
  let result ← mkAppOptM ``ReifiedBV.compiled
    #[some (mkConst ``Unit), some outputs, some predicate, some family]
  tracePhase "compiler.end"
  return result

private def refinement (shape : Lynth.Witness.WitShape) :
    MetaM (Option (Lynth.Witness.WitShape × Lynth.Finite.BoundsMeta.View)) := do
  let bound? ← Lynth.Finite.BoundsMeta.derive shape.dom shape.pred
  let bound? ← if bound?.isSome then pure bound? else
    Lynth.Finite.BoundsMeta.deriveAdditional shape.dom shape.pred finiteIndex
  let some bound := bound? | return none
  let mut bound := bound
  if let some element := (← whnf shape.dom).app1? ``List then
    let checkpoint ← Meta.saveState
    let finite ← try
      discard <| guardedDomain element
      pure true
    catch _ => pure false
    checkpoint.restore
    unless finite do
      bound ← withLocalDeclD `value shape.dom fun value => do
        let source := mkApp shape.pred value
        let predicate ← mkLambdaFVars #[value]
          (← mkAppM ``And #[mkApp bound.predicate value, source])
        let implied ← withLocalDeclD `valid source fun valid => do
          let proof ← mkAppM ``And.intro #[mkApp2 bound.implied value valid, valid]
          mkLambdaFVars #[value, valid] proof
        pure { predicate, implied }
  let type ← mkAppM ``Subtype #[bound.predicate]
  let predicate ← withLocalDeclD `bounded type fun value => do
    mkLambdaFVars #[value] (mkApp shape.pred (← mkAppM ``Subtype.val #[value]))
  let subtype ← mkAppM ``Subtype #[predicate]
  let some refined ← Lynth.Witness.classify subtype | throwError "word: refined relation"
  return some (refined, bound)

/-- A guarded fallback is used only when the source type has no total layout.
The raw relation retains every proof field needed to construct the source value. -/
private partial def compileShape (shape : Lynth.Witness.WitShape)
    (ancestors : List Expr := []) : MetaM Expr := do
  let checkpoint ← Meta.saveState
  try
    let (_, reified, _, _) ← translate shape
    return ← compiler shape reified
  catch original =>
    checkpoint.restore
    let domainCheckpoint ← Meta.saveState
    let total ← try
      let _ ← domain shape.dom
      pure true
    catch _ => pure false
    domainCheckpoint.restore
    if total then throw original
    if ancestors.contains shape.dom then throwError "word: guarded compilation did not reach a finite raw layout"
    let guarded? ← try pure (some (← guardedDomain shape.dom)) catch _ => pure none
    let some guarded := guarded? | do
      let some (refined, bound) ← refinement shape | throw original
      let compiled ← compileShape refined (shape.dom :: ancestors)
      let output ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] shape.dom
      let relation ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] shape.pred
      let restriction ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] bound.predicate
      let implied ← withLocalDeclD `input (mkConst ``Unit) fun input =>
        mkLambdaFVars #[input] bound.implied
      return ← mkAppOptM ``Compiled.ofRefinement
        #[some (mkConst ``Unit), some output, some relation, some restriction,
          some implied, some compiled]
    let rawType ← whnf (← mkAppM ``Guarded.Raw #[guarded])
    let predicate ← withLocalDeclD `raw rawType fun raw => do
      mkLambdaFVars #[raw] (← mkAppM ``Guarded.predicate #[guarded, shape.pred, raw])
    let subtype ← mkAppM ``Subtype #[predicate]
    let some rawShape ← Lynth.Witness.classify subtype | throwError "word: guarded raw relation"
    let compiled ← compileShape rawShape (shape.dom :: ancestors)
    let family ← withLocalDeclD `input (mkConst ``Unit) fun input => mkLambdaFVars #[input] guarded
    let output ← withLocalDeclD `input (mkConst ``Unit) fun input => mkLambdaFVars #[input] shape.dom
    let relation ← withLocalDeclD `input (mkConst ``Unit) fun input => mkLambdaFVars #[input] shape.pred
    mkAppOptM ``Guarded.compiled
      #[some (mkConst ``Unit), some output, some relation, some family, some compiled]

private def refute (goal : Expr) : TacticM Bool := do
  unless ← isProp goal do return false
  let .forallE name ty body info := goal | return false
  if ← isProp ty then return false
  let predicate := mkLambda name info ty body
  let counterexamples ← withLocalDeclD name ty fun value => do
    mkLambdaFVars #[value] (← mkAppM ``Not #[mkApp predicate value])
  let subtype ← mkAppM ``Subtype #[counterexamples]
  let some shape ← Lynth.Witness.classify subtype | return false
  let c ← compileShape shape
  let encoded ← mkAppM ``Compiled.encode #[c, mkConst ``Unit.unit]
  let cnf ← evalCnf encoded
  let fuel := mkNatLit Lynth.FinSearch.Detect.solveFuel
  let restart := mkNatLit 100
  let some .unsat := (Lynth.Sat.Cdcl.cdclSolve cnf
    Lynth.FinSearch.Detect.solveFuel 100).result | return false
  trace[lynth.word] "certifying refutation of {cnf.length} clauses"
  let quoted := toExpr cnf
  let equality ← mkEq encoded quoted
  let exposed ← whnfHeadPred encoded fun value => pure (!value.isAppOf ``List.map)
  let exposure ← mkExpectedTypeHint (← mkEqRefl encoded) (← mkEq encoded exposed)
  checkWithKernel exposure
  let reduced ← ReduceMeta.reduce exposed
  let checked ← mkExpectedTypeHint (← mkEqRefl quoted) (← mkEq reduced.expr quoted)
  checkWithKernel checked
  let proofEquality ← mkExpectedTypeHint
    (← mkAppM ``Eq.trans
      #[exposure, ← mkAppM ``Eq.trans #[← reduced.getProof, checked]]) equality
  checkWithKernel proofEquality
  let equality ← mkAuxTheorem equality proofEquality
    (zetaDelta := true) (kind? := `lynth_word_cnf)
  let checked ← mkAppM ``reportedUnsat #[quoted, fuel, restart]
  let check ← mkDecideProof (← mkEq checked (mkConst ``Bool.true))
  checkWithKernel check
  let proof ← mkAppM ``Compiled.refute_of_reported
    #[c, mkConst ``Unit.unit, quoted, fuel, restart, equality, check]
  let proof ← mkAppM ``forall_of_no_counterexample #[predicate, proof]
  (← getMainGoal).assign proof
  return true

private def threeConjuncts (e : Expr) : Option (Expr × Expr × Expr) := do
  let (a, rest) ← e.app2? ``And
  let (b, c) ← rest.app2? ``And
  return (a, b, c)

private def compileSolver (shape : Lynth.Witness.WitShape) (relation : Expr) :
    TacticM (Expr × Expr) := do
  let fuel := mkNatLit Lynth.FinSearch.Detect.solveFuel
  let restart := mkNatLit 100
  forallTelescopeReducing shape.dom fun inputs _ => do
    let predicate := mkAppN relation inputs
    let subtype ← mkAppM ``Subtype #[predicate]
    let some outputShape ← Lynth.Witness.classify subtype | throwError "word: solver output relation"
    let c ← compileShape outputShape
    let solved ← compilableRecursors (← mkAppM ``Compiled.solve
      #[c, fuel, restart, mkConst ``Unit.unit])
    return (← mkLambdaFVars inputs c, ← mkLambdaFVars inputs solved)

/-- Infer the relation by unifying the user's proposition with the semantics
of Option elimination. No solver or puzzle declaration name is inspected. -/
private def solverCases (shape : Lynth.Witness.WitShape) : TacticM Bool := do
  let relationType? ← forallTelescopeReducing shape.dom fun inputs result => do
    let some output := result.app1? ``Option | return none
    return some (← mkForallFVars inputs (← mkArrow output (mkSort .zero)))
  let some relationType := relationType? | return false
  let checkpoint ← Meta.saveState
  let relation ← mkFreshExprMVar relationType
  let matchedSpec? ← withLocalDeclD `solver shape.dom fun solver => do
    let expected ← forallTelescopeReducing shape.dom fun inputs _ => do
      let predicate := mkAppN relation inputs
      let absent ← mkAppM ``Not #[← mkAppM ``Exists #[predicate]]
      let result ← mkAppM ``Option.elim #[mkAppN solver inputs, absent, predicate]
      mkForallFVars inputs result
    let original := mkApp shape.pred solver
    let checkpoint ← Meta.saveState
    if ← withOptions (fun options => smartUnfolding.set options false)
        (isDefEq expected original) then
      let inferred ← instantiateMVars relation
      if inferred.hasExprMVar || inferred.containsFVar solver.fvarId! then return none
      return some none
    checkpoint.restore
    let some inferred ← SolverMeta.caseRelation? shape.dom shape.pred | return none
    unless ← isDefEq relation inferred do return none
    let wanted ← SolverMeta.normalizeProducts (← instantiateMVars expected)
    let actual ← SolverMeta.normalizeProducts original
    let equivalent ← SolverMeta.formulaEquality wanted.expr actual.expr
    let equality ← mkAppM ``Eq.trans
      #[← wanted.getProof, ← mkAppM ``Eq.trans
        #[equivalent, ← mkAppM ``Eq.symm #[← actual.getProof]]]
    let inferred ← instantiateMVars relation
    if inferred.hasExprMVar || inferred.containsFVar solver.fvarId! then return none
    let equality ← mkExpectedTypeHint (← instantiateMVars equality)
      (← mkEq (← instantiateMVars expected) original)
    checkWithKernel equality
    return some (some (← mkLambdaFVars #[solver] equality))
  let some matchedSpec := matchedSpec? | do
    checkpoint.restore
    return false
  let relation ← instantiateMVars relation
  let (family, solver) ← compileSolver shape relation
  let proof ← forallTelescopeReducing shape.dom fun inputs _ => do
    let compiled := mkAppN family inputs
    let proof ← mkAppM (if matchedSpec.isSome then ``Compiled.solve_elim else ``Compiled.solve_cases)
      #[compiled, mkNatLit Lynth.FinSearch.Detect.solveFuel, mkNatLit 100, mkConst ``Unit.unit]
    mkLambdaFVars inputs proof
  let proof ← if let some equality := matchedSpec then
      mkAppM ``Eq.mp #[mkApp equality solver, proof]
    else pure proof
  let result ← shape.mkVal solver proof
  checkWithKernel result
  (← getMainGoal).assign result
  return true

/-- The solver specification supplies the relation; its finite compilation
is the same translator used for ordinary witnesses and answer programs. -/
private def solverFunction (shape : Lynth.Witness.WitShape) : TacticM Bool := do
  let count ← forallTelescopeReducing shape.dom fun inputs result => do
    if result.isAppOfArity ``Option 1 then return inputs.size
    return 0
  if count == 0 then return false
  let extracted? ← withLocalDeclD `solver shape.dom fun solver => do
    let specification ← whnf (mkApp shape.pred solver)
    let some (soundness, _, _) := threeConjuncts specification | return none
    forallTelescope soundness fun fvs result => do
      unless fvs.size == count + 2 do throwError "word: solver soundness interface"
      let relation ← mkLambdaFVars (fvs.extract 0 (count + 1)) result
      if relation.containsFVar solver.fvarId! || relation.containsFVar fvs[count + 1]!.fvarId! then
        throwError "word: solver relation depends on its implementation"
      return some relation
  let some relation := extracted? | return false
  let fuel := mkNatLit Lynth.FinSearch.Detect.solveFuel
  let restart := mkNatLit 100
  let (family, solver) ← compileSolver shape relation
  unless ← isDefEq (← inferType solver) shape.dom do throwError "word: solver function type"
  let some (soundness, completeness, absence) :=
      threeConjuncts (← whnf (mkApp shape.pred solver)) | throwError "word: solver interface"
  let sound ← forallTelescope soundness fun fvs result => do
    unless fvs.size == count + 2 do throwError "word: soundness binders"
    let c := mkAppN family (fvs.extract 0 count)
    let h ← mkAppM ``Compiled.solve_sound
      #[c, fuel, restart, mkConst ``Unit.unit, fvs[count]!, fvs[count + 1]!]
    mkLambdaFVars fvs (← mkExpectedTypeHint h result)
  let complete ← forallTelescope completeness fun fvs result => do
    unless fvs.size == count + 1 do throwError "word: completeness binders"
    let c := mkAppN family (fvs.extract 0 count)
    let h ← mkAppM ``Compiled.solve_complete #[c, fuel, restart, mkConst ``Unit.unit, fvs[count]!]
    mkLambdaFVars fvs (← mkExpectedTypeHint h result)
  let absent ← forallTelescope absence fun fvs result => do
    unless fvs.size == count do throwError "word: absence binders"
    let c := mkAppN family fvs
    let h ← mkAppM ``Compiled.solve_none_iff #[c, fuel, restart, mkConst ``Unit.unit]
    mkLambdaFVars fvs (← mkExpectedTypeHint h result)
  let proof ← mkAppM ``And.intro #[sound, ← mkAppM ``And.intro #[complete, absent]]
  (← getMainGoal).assign (← shape.mkVal solver proof)
  return true

private partial def constructFromLocals (goal : MVarId) (seen : Array Expr := #[]) : MetaM Bool :=
  goal.withContext do
    let target ← instantiateMVars (← whnf (← goal.getType))
    let mut frontier := (← getLCtx).foldl (init := #[]) fun values declaration =>
      if declaration.isImplementationDetail then values else values.push declaration.toExpr
    let mut candidates := frontier
    for _ in [:3] do
      let mut next := #[]
      for value in frontier do
        let type ← whnf (← inferType value)
        let some name := type.getAppFn.constName? | continue
        let some structInfo := getStructureInfo? (← getEnv) name | continue
        for i in [:structInfo.fieldNames.size] do
          if let some field := structInfo.getProjFn? i then
            try next := next.push (← mkAppM field #[value]) catch _ => pure ()
      candidates := candidates ++ next
      frontier := next
    for value in candidates do
      if ← isDefEq (← inferType value) target then
        goal.assign value
        return true
    if seen.size ≥ 16 || seen.contains target then return false
    if target.isForall then
      unless ← isProp target do return false
      let (_, next) ← goal.intro1
      return ← constructFromLocals next (seen.push target)
    if (← isProp target) && !target.hasFVar && !target.hasExprMVar &&
        (target.find? fun e => e.isForall || e.isAppOf ``Exists).isNone then
      try
        goal.assign (← mkDecideProof target)
        return true
      catch _ => pure ()
    let some name := target.getAppFn.constName? | return false
    let some (.inductInfo info) := (← getEnv).find? name | return false
    for constructor in info.ctors do
      let snapshot ← Meta.saveState
      try
        let constructor ← mkConstWithFreshMVarLevels constructor
        let fields ← goal.apply constructor
        let mut complete := true
        for field in fields do
          unless ← constructFromLocals field (seen.push target) do
            complete := false
            break
        if complete then return true
      catch _ => pure ()
      snapshot.restore
    return false

private def solverGeneric (shape : Lynth.Witness.WitShape) : TacticM Bool := do
  let candidates ← SolverMeta.relations shape.dom shape.pred
  for relation in candidates do
    let checkpoint ← saveState
    try
      let schema ← withLocalDeclD `solver shape.dom fun solver => do
        let contracts ← SolverMeta.contracts shape.dom relation solver
        let rec assumeContracts (position : Nat) (facts : Array Expr) : MetaM Expr := do
          if position < contracts.size then
            withLocalDeclD `contract contracts[position]! fun fact =>
              assumeContracts (position + 1) (facts.push fact)
          else
            let target := mkApp shape.pred solver
            let attempt ← Meta.saveState
            let hole ← mkFreshExprSyntheticOpaqueMVar target
            let proof ← if ← constructFromLocals hole.mvarId! then
                pure (← instantiateMVars hole)
              else do
                attempt.restore
                if let some proof ← SolverMeta.normalizedProof? target facts then pure proof
                else Lynth.Finite.StructureMeta.prove target facts
            mkLambdaFVars facts proof
        mkLambdaFVars #[solver] (← assumeContracts 0 #[])
      let schema ← mkAuxTheorem (← inferType schema) schema
        (zetaDelta := true) (kind? := `lynth_solver_specification)
      let (family, solver) ← compileSolver shape relation
      let mut facts := #[]
      for theoremName in [``Compiled.solve_sound, ``Compiled.solve_complete,
          ``Compiled.solve_none_iff, ``Compiled.solve_cases, ``Compiled.solve_spec] do
        let proof ← forallTelescopeReducing shape.dom fun inputs _ => do
          let compiled := mkAppN family inputs
          let proof ← mkAppM theoremName #[compiled,
            mkNatLit Lynth.FinSearch.Detect.solveFuel, mkNatLit 100, mkConst ``Unit.unit]
          mkLambdaFVars inputs proof
        facts := facts.push proof
      let proof := mkAppN schema (#[solver] ++ facts)
      let result ← shape.mkVal solver proof
      checkWithKernel result
      (← getMainGoal).assign result
      return true
    catch exception =>
      trace[lynth.word] "generic solver interface: {exception.toMessageData}"
    restoreState checkpoint
  return false

/-- Construct an arbitrary result datatype from the solver's two certified
branches. Constructor names and the user's predicate body are irrelevant. -/
private def outcome (goal : Expr) : TacticM Bool := do
  if ← isProp goal then return false
  let some name := goal.getAppFn.constName? | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  let mut payload : Option Expr := none
  for constructor in info.ctors do
    let snapshot ← Meta.saveState
    try
      let fields ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels constructor)
      for field in fields do
        let type ← instantiateMVars (← field.getType)
        if type.hasExprMVar then continue
        if (← Lynth.Witness.classify type).isSome then
          payload := some type
          break
    catch _ => pure ()
    snapshot.restore
    if payload.isSome then break
  let some payloadType := payload | return false
  let some shape ← Lynth.Witness.classify payloadType | return false
  let c ← compileShape shape
  let answer ← compilableRecursors (← mkAppM ``Compiled.answer
    #[c, mkNatLit Lynth.FinSearch.Detect.solveFuel, mkNatLit 100, mkConst ``Unit.unit])
  let some (left, right) := (← inferType answer).app2? ``PSum
    | throwError "word: certified branch type"
  let handler (type : Expr) : TacticM Expr :=
    withLocalDeclD `certificate type fun certificate => do
      let hole ← mkFreshExprSyntheticOpaqueMVar goal
      unless ← constructFromLocals hole.mvarId! do
        throwError "word: constructor cannot consume this certified result"
      mkLambdaFVars #[certificate] (← instantiateMVars hole)
  let yes ← handler left
  let no ← handler right
  let motive ← withLocalDeclD `answer (← inferType answer) fun value => mkLambdaFVars #[value] goal
  let result ← mkAppOptM ``PSum.casesOn
    #[some left, some right, some motive, some answer, some yes, some no]
  (← getMainGoal).assign result
  return true

private def witnessTotal (shape : Lynth.Witness.WitShape) : TacticM Expr := do
  let (layout, reified, reflected, reflectedCorrect) ← translate shape
  let c ← compiler shape reified
  let cnfExpr ← mkAppM ``Compiled.encode #[c, mkConst ``Unit.unit]
  let cnf ← evalCnf cnfExpr
  trace[lynth.word] "encoded {cnf.length} clauses"
  let some (.sat model) := (Lynth.Sat.Cdcl.cdclSolve cnf Lynth.FinSearch.Detect.solveFuel).result
    | throwError "word: no SAT witness"
  let aig ← mkAppM ``ReifiedBV.toAIG #[reified]
  let entry ← mkAppM ``ReifiedAIG.entry #[aig]
  let graph ← mkAppM ``Std.Sat.AIG.Entrypoint.aig #[entry]
  let decls ← mkAppM ``Std.Sat.AIG.decls #[graph]
  let offset ← evalNat (← mkAppM ``Array.size #[decls])
  let some width ← getNatValue? (← layout.width) | throwError "word: witness layout needs runtime solving"
  let values := (List.range width).map fun i =>
    Lynth.Sat.lookup model (offset + i + 2) |>.getD false
  let list ← mkListLit boolTy (values.map toExpr)
  let bits ← withLocalDeclD `i (finTy width) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``List.getD #[list, ← mkAppM ``Fin.val #[i], mkConst ``Bool.false])
  let value := mkApp layout.decode bits
  let checked ← mkDecideProof (← mkEq (mkApp reflected bits) (mkConst ``Bool.true))
  let proof ← mkAppM ``Iff.mp #[mkApp reflectedCorrect bits, checked]
  let result ← shape.mkVal value proof
  if result.hasLooseBVars then throwError "word: loose variable in witness {repr result}"
  match Kernel.check (← getEnv) (← getLCtx) (← instantiateExprMVars result) with
  | .ok _ => pure ()
  | .error (.appTypeMismatch _ _ application functionType argumentType) =>
    throwError "word: kernel application mismatch\n{repr application}\n{repr functionType}\n{repr argumentType}"
  | .error (.exprTypeMismatch _ _ expression expected) =>
    throwError "word: kernel expression mismatch\n{repr expression}\n{repr expected}"
  | .error (.other message) => throwError "word: kernel rejected witness: {message}"
  | .error _ => throwError "word: kernel rejected witness"
  return result


private partial def witnessProgram (shape : Lynth.Witness.WitShape)
    (ancestors : List Expr := []) : TacticM Expr := do
  let snapshot ← saveState
  try
    return ← witnessTotal shape
  catch original =>
    restoreState snapshot
    let checkpoint ← Meta.saveState
    let total ← try
      let _ ← domain shape.dom
      pure true
    catch _ => pure false
    checkpoint.restore
    if total then throw original
    if ancestors.contains shape.dom then throwError "word: guarded witness did not reach a raw layout"
    let guarded? ← try pure (some (← guardedDomain shape.dom)) catch _ => pure none
    let some guarded := guarded? | do
      let some (refined, _) ← refinement shape | throw original
      let result ← witnessProgram refined (shape.dom :: ancestors)
      let value ← mkAppM ``Subtype.val #[← mkAppM ``Subtype.val #[result]]
      return ← shape.mkVal value (← mkAppM ``Subtype.property #[result])
    let rawType ← whnf (← mkAppM ``Guarded.Raw #[guarded])
    let predicate ← withLocalDeclD `raw rawType fun raw => do
      mkLambdaFVars #[raw] (← mkAppM ``Guarded.predicate #[guarded, shape.pred, raw])
    let subtype ← mkAppM ``Subtype #[predicate]
    let some rawShape ← Lynth.Witness.classify subtype | throwError "word: guarded witness relation"
    let raw ← witnessProgram rawShape (shape.dom :: ancestors)
    let result ← mkAppM ``Guarded.witness #[guarded, raw]
    shape.mkVal (← mkAppM ``Subtype.val #[result]) (← mkAppM ``Subtype.property #[result])

def run : TacticM ProcedureOutcome := do
  let snapshot ← saveState
  try
    let mut main ← getMainGoal
    while (← main.withContext do
      pure (!(← isProp (← main.getType)) && (← whnf (← main.getType)).isForall)) do
      let (_, next) ← main.intro1
      main := next
    main ← main.withContext (Lean.Meta.substVars main)
    replaceMainGoal [main]
    withMainContext do
      let goal ← whnf (← getMainTarget)
      if ← refute goal then return .success
      if goal.isAppOfArity ``PSum 2 then
        let some shape ← Lynth.Witness.classify goal.getAppArgs[0]! | throwError "word: no answer branch"
        let alternative ← saveState
        try
          let fields ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels ``PSum.inl)
          replaceMainGoal fields
          if ← solverCases shape then return .success
          if ← solverFunction shape then return .success
          if ← solverGeneric shape then return .success
        catch _ => pure ()
        restoreState alternative
        let c ← compileShape shape
        let answer ← compilableRecursors (← mkAppM ``Compiled.answer
          #[c, mkNatLit Lynth.FinSearch.Detect.solveFuel, mkNatLit 100, mkConst ``Unit.unit])
        unless ← isDefEq (← inferType answer) goal do throwError "word: answer presentation"
        (← getMainGoal).assign answer
        return .success
      let some shape ← Lynth.Witness.classify goal | do
        if ← outcome goal then return .success
        throwError "word: no synthesis goal"
      if ← solverCases shape then return .success
      if ← solverFunction shape then return .success
      if ← solverGeneric shape then return .success
      let result ← witnessProgram shape
      (← getMainGoal).assign result
      return .success
  catch ex =>
    withOptions (fun options => options.set `pp.maxDepth (8 : Nat)) do
      trace[lynth.word] "{ex.toMessageData}"
    restoreState snapshot
    return .failure []

end Lynth.Finite.WordProcedure
