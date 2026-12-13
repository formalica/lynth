module

import Lean
public meta import Lean.Expr
import Lynth.Finite.SlotsSequence
import Lynth.Finite.Guarded
import Lynth.Finite.BVState
import all Lynth.Finite.SlotsMeta
meta import all Lynth.Finite.SlotsMeta

/-! Move scalar observations through optional sequence reads. Payload types
need not be finite: only the represented source allocation is enumerated. -/

meta section

namespace Lynth.Finite.ListReadMeta

open Lean Meta

private structure Read where
  source : Expr
  values : Expr
  ordinal : Expr
  equality : Expr
  endpoint? : Option Bool

private partial def find? (source : Expr) (primary : FVarId) : MetaM (Option Read) := do
  if source.hasLooseBVars || !source.containsFVar primary then return none
  if ← isProof source then return none
  if (← isType source) && !(← isProp source) then return none
  if [``Guarded.value, ``Codec.observeWord, ``Std.Tactic.BVDecide.BVExpr.eval,
      ``BVInput.pack, ``Fin.val].any source.isAppOf then return none
  if source.isAppOfArity ``Slots.getElem? 3 then
    let args := source.getAppArgs
    let values ← mkAppM ``Slots.toList #[args[1]!]
    let equality ← mkAppM ``Slots.getElem?_toList #[args[1]!, args[2]!]
    return some ⟨source, values, args[2]!, equality, none⟩
  if source.isAppOfArity ``List.head? 2 || source.isAppOfArity ``List.getLast? 2 then
    let args := source.getAppArgs
    let last := source.isAppOf ``List.getLast?
    let ordinal ← if last then
        mkAppM ``Nat.sub #[← mkAppM ``List.length #[args[1]!], mkNatLit 1]
      else pure (mkNatLit 0)
    let equality ← mkAppOptM (if last then ``List.getLast?_eq_getElem?
      else ``List.head?_eq_getElem?) #[some args[0]!, some args[1]!]
    return some ⟨source, args[1]!, ordinal, equality, some last⟩
  if source.isAppOf ``GetElem?.getElem? then
    let args := source.getAppArgs
    if args.size ≥ 2 then
      let values := args[args.size - 2]!
      if (← whnf (← inferType values)).isAppOfArity ``List 1 then
        return some ⟨source, values, args.back!, ← mkEqRefl source, none⟩
  let type ← whnf (← inferType source)
  if type.isAppOf ``List || type.isAppOf ``Decidable then return none
  match source with
  | .app function argument =>
    if let some result ← find? argument primary then return some result
    find? function primary
  | .proj _ _ value | .mdata _ value => find? value primary
  | _ => return none

def lower? (source : Expr) (primary : FVarId) : MetaM (Option (Expr × Expr)) := do
  let some read ← find? source primary | return none
  let observe ← withLocalDeclD `item (← inferType read.source) fun item => do
    let body := source.replace fun value => if value == read.source then some item else none
    mkLambdaFVars #[item] body
  checkWithKernel observe
  let equality ← if let some last := read.endpoint? then do
      let view ← SlotsMeta.reify primary read.values
      let slots ← if last then mkAppM ``Slots.reverse #[view.slots] else pure view.slots
      let rows ← mkAppM ``List.reverse #[← mkAppM ``List.finRange #[view.size]]
      let step ← withLocalDeclD `rest (← inferType source) fun rest => do
        withLocalDeclD `i (mkApp (mkConst ``Fin) view.size) fun i => do
          let item ← mkAppM ``Slots.get #[slots, i]
          mkLambdaFVars #[rest, i] (← mkAppM ``cond
            #[← mkAppM ``Option.isSome #[item], mkApp observe item, rest])
      let some element := (← whnf (← inferType read.source)).app1? ``Option
        | throwError "list read: optional endpoint expected"
      let base ← mkAppOptM ``Option.none #[some element]
      let folded ← mkAppM ``List.foldl #[step, mkApp observe base, rows]
      let equation ← mkAppM (if last then ``Slots.observe_last_fold else ``Slots.observe_head_fold)
        #[view.slots, observe]
      let context ← withLocalDeclD `values (← inferType read.values) fun values => do
        mkLambdaFVars #[values] (mkApp observe
          (← mkAppM (if last then ``List.getLast? else ``List.head?) #[values]))
      let equation ← mkAppM ``Eq.trans #[equation, ← mkAppM ``congrArg #[context, view.proof]]
      mkExpectedTypeHint equation (← mkEq folded source)
    else do
      let readProof ← mkAppM ``observe_listRead #[observe, read.values, read.ordinal]
      mkAppM ``Eq.trans
        #[readProof, ← mkAppM ``congrArg #[observe, ← mkAppM ``Eq.symm #[read.equality]]]
  let some (_, lowered, _) := (← inferType equality).eq?
    | throwError "list read: observation bridge is not an equality"
  let equality ← mkExpectedTypeHint equality (← mkEq lowered source)
  checkWithKernel equality
  if ← isTracingEnabledFor `lynth.word.steps then
    IO.eprintln s!"[list.read] source={hash source} read={read.source.getAppFn.constName?.getD .anonymous} values={read.values.getAppFn.constName?.getD .anonymous} lowered={hash lowered}"
  return some (lowered, equality)

end Lynth.Finite.ListReadMeta
