module

import Lean
public meta import Lean.Expr
import all Lynth.Finite.Slots
import Lynth.Finite.SlotsFlatMap
import Lynth.Finite.SlotsSequence
import Lynth.Finite.Guarded
import all Lynth.Finite.VectorCodec
import all Lynth.Finite.CaseMeta
meta import all Lynth.Finite.CaseMeta
import all Lynth.Finite.TransportMeta
meta import all Lynth.Finite.TransportMeta

/-! Compositional list layouts. Payloads retain their source expressions;
scalar consumers translate those payloads and their presence conditions. -/

meta section

namespace Lynth.Finite.SlotsMeta

open Lean Meta

structure View where
  slots : Expr
  size : Expr
  proof : Expr
  deriving Inhabited

private abbrev M := StateRefT (Std.HashMap Expr View) MetaM

/-- Expose the compiler's row projections while preserving source decoding
and the data primitives consumed by the scalar interpreters. -/
private def normalizeRows (source : Expr) : MetaM Expr := do
  unless (source.find? (·.isAppOf ``Slots.get)).isSome do return source
  let result ← Meta.transform source (pre := fun value => do
    if value.hasLooseBVars || value.isLambda then return .done value
    if ← isProof value then return .done value
    if (← isType value) && !(← isProp value) then return .done value
    if value.isAppOf ``Guarded.value then return .done value
    if value.isAppOfArity ``Slots.get 3 then
      let exposed ← withOptions (fun options => smartUnfolding.set options false) do
        whnfHeadPred value fun expression => pure
          (!([``Option.map, ``Option.bind, ``Option.filter, ``ite, ``dite,
            ``cond, ``Guarded.value].any expression.isAppOf))
      if exposed != value then return .visit exposed
    return .continue)
  if result != source then
    let proof ← mkExpectedTypeHint (← mkEqRefl source) (← mkEq source result)
    checkWithKernel proof
  return result

private def complete (primary : FVarId) (source slots size proof : Expr) : M View := do
  if size.containsFVar primary then throwError "list: allocation depends on a synthesized value"
  let sizeName ← mkAuxDeclName `_lynth_list_size
  let size ← mkAuxDefinitionFor sizeName size (zetaDelta := true)
  if size.containsFVar primary then throwError "list: allocation escaped a metadata binding"
  unless ← isDefEq (← mkAppM ``Slots.size #[slots]) size do
    throwError "list: inconsistent row allocation"
  let expected ← mkEq (← mkAppM ``Slots.toList #[slots]) source
  let proof ← mkExpectedTypeHint proof expected
  checkWithKernel proof
  let proof ← mkAuxTheorem expected proof (zetaDelta := true) (kind? := `lynth_list_correct)
  let result := View.mk slots size proof
  modify (·.insert source result)
  return result

private def primitive (e : Expr) : Bool :=
  [``List.nil, ``List.cons, ``List.ofFn, ``List.map, ``List.filter, ``List.filterMap,
    ``List.append, ``List.flatMap, ``List.takeWhile, ``List.reverse, ``List.drop, ``List.take,
    ``List.tail, ``List.zip, ``ite, ``cond, ``Slots.toList,
    ``Vector.toList].any e.isAppOf

private partial def visit (primary : FVarId) (source : Expr) : M View := do
  if let some found := (← get)[source]? then return found
  if !source.containsFVar primary then
    let slots ← mkAppM ``Slots.ofList #[source]
    let size ← mkAppM ``List.length #[source]
    return ← complete primary source slots size (← mkAppM ``Slots.toList_ofList #[source])
  let reduced ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred source fun e => pure (!primitive e)
  if let some (normalized, equality) ← TransportMeta.normalize? reduced then
    let inner ← visit primary normalized
    let proof ← mkAppM ``Eq.trans #[inner.proof, ← mkAppM ``Eq.symm #[equality]]
    return ← complete primary source inner.slots inner.size proof
  let args := reduced.getAppArgs
  if reduced.isAppOfArity ``Vector.toList 3 then
    let vector ← withOptions (fun options => smartUnfolding.set options false) do
      whnfHeadPred args[2]! fun value => pure (!value.isAppOfArity ``Vector.ofFn 3)
    unless vector.isAppOfArity ``Vector.ofFn 3 do
      throwError "list: vector producer has no compositional view"
    let values := vector.getAppArgs[2]!
    let slots ← mkAppM ``Slots.ofFn #[values]
    let proof ← mkAppM ``Eq.trans #[← mkAppM ``Slots.toList_ofFn #[values],
      ← mkAppM ``Eq.symm #[← mkAppM ``vector_ofFn_toList #[values]]]
    return ← complete primary source slots args[1]! proof
  if reduced.isAppOfArity ``Slots.toList 2 then
    let slots := args[1]!
    let size ← Lynth.Finite.CaseMeta.discardUnused (← mkAppM ``Slots.size #[slots]) primary
    let size ← whnfHeadPred size fun value =>
      pure (value.containsFVar primary)
    return ← complete primary source slots size (← mkEqRefl source)
  if reduced.isAppOfArity ``List.nil 1 then
    let empty ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 0)) fun i => do
      mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some args[0]!, some i])
    let slots ← mkAppM ``Slots.ofFn #[empty]
    return ← complete primary source slots (mkNatLit 0)
      (← mkAppM ``Slots.toList_ofFn #[empty])
  if reduced.isAppOfArity ``List.ofFn 3 then
    let slots ← mkAppM ``Slots.ofFn #[args[2]!]
    return ← complete primary source slots args[1]!
      (← mkAppM ``Slots.toList_ofFn #[args[2]!])
  if reduced.isAppOfArity ``List.reverse 2 then
    let inner ← visit primary args[1]!
    let slots ← mkAppM ``Slots.reverse #[inner.slots]
    let bridge ← mkAppM ``Slots.toList_reverse #[inner.slots]
    let context ← withLocalDeclD `values (← inferType source) fun values => do
      mkLambdaFVars #[values] (← mkAppM ``List.reverse #[values])
    let proof ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``congrArg #[context, inner.proof]]
    return ← complete primary source slots inner.size proof
  if reduced.isAppOfArity ``List.drop 3 || reduced.isAppOfArity ``List.take 3 ||
      reduced.isAppOfArity ``List.tail 2 then
    let tail := reduced.isAppOf ``List.tail
    let take := reduced.isAppOf ``List.take
    let count := if tail then mkNatLit 1 else args[1]!
    let values := args.back!
    let inner ← visit primary values
    let slots ← mkAppM (if take then ``Slots.take else ``Slots.drop) #[count, inner.slots]
    let bridge ← mkAppM (if take then ``Slots.toList_take else ``Slots.toList_drop)
      #[count, inner.slots]
    let context ← withLocalDeclD `values (← inferType values) fun value => do
      mkLambdaFVars #[value] (← mkAppM (if take then ``List.take else ``List.drop) #[count, value])
    let proof ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``congrArg #[context, inner.proof]]
    let proof ← if tail then
        mkAppM ``Eq.trans #[proof, ← mkAppOptM ``List.drop_one #[some args[0]!, some values]]
      else pure proof
    return ← complete primary source slots inner.size proof
  if reduced.isAppOfArity ``List.zip 4 then
    let left ← visit primary args[2]!
    let right ← visit primary args[3]!
    let slots ← mkAppM ``Slots.zip #[left.slots, right.slots]
    let bridge ← mkAppM ``Slots.toList_zip #[left.slots, right.slots]
    let context ← withLocalDeclD `left (← inferType args[2]!) fun left => do
      withLocalDeclD `right (← inferType args[3]!) fun right => do
        mkLambdaFVars #[left, right] (← mkAppM ``List.zip #[left, right])
    let children ← mkAppM ``congrArg₂ #[context, left.proof, right.proof]
    return ← complete primary source slots left.size (← mkAppM ``Eq.trans #[bridge, children])
  if reduced.isAppOfArity ``ite 5 || reduced.isAppOfArity ``cond 4 then
    let propositional := reduced.isAppOfArity ``ite 5
    let condition ← if propositional then
        mkAppOptM ``decide #[some args[1]!, some args[2]!]
      else pure args[1]!
    let yes ← visit primary args[if propositional then 3 else 2]!
    let no ← visit primary args[if propositional then 4 else 3]!
    let slots ← mkAppM ``Slots.select #[condition, yes.slots, no.slots]
    let size ← mkAppM ``Nat.add #[yes.size, no.size]
    let bridge ← if propositional then
        mkAppOptM ``Slots.toList_conditional
          #[none, some args[1]!, some args[2]!, some yes.slots, some no.slots]
      else mkAppM ``Slots.toList_select #[condition, yes.slots, no.slots]
    let context ← withLocalDeclD `yes (← inferType source) fun yes => do
      withLocalDeclD `no (← inferType source) fun no => do
        let body ← if propositional then
            mkAppOptM ``ite #[some args[0]!, some args[1]!, some args[2]!, some yes, some no]
          else mkAppM ``cond #[condition, yes, no]
        mkLambdaFVars #[yes, no] body
    let branches ← mkAppM ``congrArg₂ #[context, yes.proof, no.proof]
    return ← complete primary source slots size (← mkAppM ``Eq.trans #[bridge, branches])
  if reduced.isAppOfArity ``List.cons 3 then
    let tail ← visit primary args[2]!
    let slots ← mkAppM ``Slots.cons #[args[1]!, tail.slots]
    let size ← mkAppM ``Nat.add #[tail.size, mkNatLit 1]
    let bridge ← mkAppM ``Slots.toList_cons #[args[1]!, tail.slots]
    let context ← withLocalDeclD `tail (← inferType args[2]!) fun value => do
      mkLambdaFVars #[value] (← mkAppM ``List.cons #[args[1]!, value])
    let proof ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``congrArg #[context, tail.proof]]
    return ← complete primary source slots size proof
  if reduced.isAppOfArity ``List.append 3 then
    let left ← visit primary args[1]!
    let right ← visit primary args[2]!
    let slots ← mkAppM ``Slots.append #[left.slots, right.slots]
    let size ← mkAppM ``Nat.add #[left.size, right.size]
    let bridge ← mkAppM ``Slots.toList_append #[left.slots, right.slots]
    let leftType ← inferType args[1]!
    let rightType ← inferType args[2]!
    let context ← withLocalDeclD `left leftType fun left =>
      withLocalDeclD `right rightType fun right => do
        mkLambdaFVars #[left, right] (← mkAppM ``List.append #[left, right])
    let children ← mkAppM ``congrArg₂ #[context, left.proof, right.proof]
    return ← complete primary source slots size (← mkAppM ``Eq.trans #[bridge, children])
  if reduced.isAppOfArity ``List.flatMap 4 then
    let function := args[2]!
    let values := args[3]!
    let inner ← visit primary values
    let bits := mkFVar primary
    let pairType ← mkAppM ``Prod #[← inferType bits, args[0]!]
    -- Both the outer synthesized input and the row payload are symbolic.
    -- Reifying against their pair keeps every inner allocation independent
    -- of either value, while retaining the original payload expressions.
    let (width, family, familyCorrect) ← withLocalDeclD `inputs pairType fun inputs => do
      let projectedBits ← mkAppM ``Prod.fst #[inputs]
      let payload ← mkAppM ``Prod.snd #[inputs]
      let function := function.replace fun value =>
        if value == bits then some projectedBits else none
      let body := mkApp function payload
      let view ← visit inputs.fvarId! body
      return (view.size, ← mkLambdaFVars #[inputs] view.slots,
        ← mkLambdaFVars #[inputs] view.proof)
    let (rows, correct) ← withLocalDeclD `value args[0]! fun value => do
      let inputs ← mkAppM ``Prod.mk #[bits, value]
      let slots := mkApp family inputs
      let get ← mkAppM ``Slots.get #[slots]
      let rowType ← mkArrow (mkApp (mkConst ``Fin) width)
        (mkApp (mkConst ``Option [.zero]) args[1]!)
      let get ← mkExpectedTypeHint get rowType
      let rows ← mkLambdaFVars #[value] get
      let proof := mkApp familyCorrect inputs
      let list ← mkAppM ``List.filterMap
        #[get, ← mkAppM ``List.finRange #[width]]
      let proof ← mkExpectedTypeHint proof (← mkEq list (mkApp function value))
      return (rows, ← mkLambdaFVars #[value] proof)
    let slots ← mkAppM ``Slots.flatMap #[width, rows, inner.slots]
    let bridge ← mkAppM ``Slots.toList_flatMap
      #[width, rows, inner.slots, function, correct]
    let context ← withLocalDeclD `values (← inferType values) fun values => do
      mkLambdaFVars #[values] (← mkAppM ``List.flatMap #[function, values])
    let proof ← mkAppM ``Eq.trans
      #[bridge, ← mkAppM ``congrArg #[context, inner.proof]]
    let size ← mkAppM ``Nat.mul #[inner.size, width]
    return ← complete primary source slots size proof
  let operation? := if reduced.isAppOfArity ``List.map 4 then
      some (``Slots.map, ``Slots.toList_map, args[2]!, args[3]!)
    else if reduced.isAppOfArity ``List.filter 3 then
      some (``Slots.filter, ``Slots.toList_filter, args[1]!, args[2]!)
    else if reduced.isAppOfArity ``List.filterMap 4 then
      some (``Slots.filterMap, ``Slots.toList_filterMap, args[2]!, args[3]!)
    else if reduced.isAppOfArity ``List.takeWhile 3 then
      some (``Slots.takeWhile, ``Slots.toList_takeWhile, args[1]!, args[2]!)
    else none
  if let some (operation, theoremName, function, values) := operation? then
    let inner ← visit primary values
    let slots ← mkAppM operation #[function, inner.slots]
    let bridge ← mkAppM theoremName #[function, inner.slots]
    let context ← withLocalDeclD `values (← inferType values) fun value => do
      let arguments := reduced.getAppArgs.set! (reduced.getAppNumArgs - 1) value
      mkLambdaFVars #[value] (mkAppN reduced.getAppFn arguments)
    let proof ← mkAppM ``Eq.trans #[bridge, ← mkAppM ``congrArg #[context, inner.proof]]
    return ← complete primary source slots inner.size proof
  throwError "list: unsupported primitive {source}"

def reify (primary : FVarId) (source : Expr) : MetaM View := (visit primary source).run' {}

end Lynth.Finite.SlotsMeta
