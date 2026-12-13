module

import Lean
public meta import Lean.Expr
import Lynth.Finite.SlotsSequence

/-! Rank equations simplify sequence transformations before compiling
prefix counts, including when the drop amount is itself symbolic. -/

meta section

namespace Lynth.Finite.SlotRankMeta

open Lean Meta

private def lower? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  unless source.isAppOfArity ``Slots.rank 3 do return none
  let arguments := source.getAppArgs
  let slots ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred arguments[1]! fun value =>
      pure (!(value.isAppOf ``Slots.drop || value.isAppOf ``Slots.map))
  let inner := slots.getAppArgs
  let proof? ← if slots.isAppOfArity ``Slots.drop 3 then
      pure (some (← mkAppM ``Slots.rank_drop #[inner[1]!, inner[2]!, arguments[2]!]))
    else if slots.isAppOfArity ``Slots.map 4 then
      pure (some (← mkAppM ``Slots.rank_map #[inner[2]!, inner[3]!, arguments[2]!]))
    else do
      let some lowered ← unfoldDefinition? source | return none
      pure (some (← mkExpectedTypeHint (← mkEqRefl source) (← mkEq source lowered)))
  let some proof := proof? | return none
  let some (_, _, lowered) := (← inferType proof).eq?
    | throwError "rank: rewrite is not an equality"
  let proof ← mkExpectedTypeHint proof (← mkEq source lowered)
  checkWithKernel proof
  return some (lowered, proof)

end Lynth.Finite.SlotRankMeta
