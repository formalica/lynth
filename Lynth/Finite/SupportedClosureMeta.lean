module

import Lean
import Lynth.Finite.SupportedClosure
import all Lynth.Finite.FinsetSupportMeta
meta import all Lynth.Finite.FinsetSupportMeta
import all Lynth.Finite.SetSupportMeta
meta import all Lynth.Finite.SetSupportMeta

/-! Recover endpoint membership from proved conjuncts of an edge relation.
The finite closure compiler then operates on the supported subtype. -/

meta section

namespace Lynth.Finite.SupportedClosureMeta

open Lean Meta

private structure Member where
  support : Expr
  proof : Expr

private partial def member? (vertex other proof : Expr) (primary : FVarId)
    (resolve : Expr → MetaM Expr) : MetaM (Option Member) := do
  let relation ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred (← inferType proof) fun e => pure
      (!([``And, ``Membership.mem, ``List.Mem].any e.isAppOf))
  if relation.isAppOfArity ``And 2 then
    if let some result ← member? vertex other (← mkAppM ``And.left #[proof]) primary resolve then
      return some result
    return ← member? vertex other (← mkAppM ``And.right #[proof]) primary resolve
  let independent (support : Expr) :=
    !support.containsFVar vertex.fvarId! && !support.containsFVar other.fvarId! &&
    !support.containsFVar primary
  if let some (_, item, support) := relation.app3? ``List.Mem then
    if item == vertex && independent support then return some ⟨support, proof⟩
    return none
  unless relation.isAppOfArity ``Membership.mem 5 do return none
  let arguments := relation.getAppArgs
  let values := arguments[3]!
  unless arguments[4]! == vertex do return none
  let type ← inferType values
  if (← whnf type).isAppOfArity ``List 1 then
    if independent values then return some ⟨values, proof⟩
  else if (← whnf type).isAppOfArity ``Finset 1 then
    if let some view ← FinsetSupportMeta.derive? values primary then
      if independent view.support then return some ⟨view.support, mkApp2 view.bounded vertex proof⟩
  else if ← isDefEq type (← mkAppM ``Set #[← inferType vertex]) then
    if let some view ← SetSupportMeta.derive? (← inferType vertex) values (some primary) resolve then
      if independent view.support then return some ⟨view.support, mkApp2 view.bounded vertex proof⟩
  return none

private def lower? (source : Expr) (primary : FVarId) (resolve : Expr → MetaM Expr) :
    MetaM (Option (Expr × Expr)) := do
  let reflexive := source.isAppOfArity ``Relation.ReflTransGen 4
  unless reflexive || source.isAppOfArity ``Relation.TransGen 4 do return none
  let arguments := source.getAppArgs
  let type := arguments[0]!
  let edges := arguments[1]!
  let checkpoint ← Meta.saveState
  let view? ← withLocalDeclD `fromVertex type fun a => do
    withLocalDeclD `toVertex type fun b => do
      withLocalDeclD `edge (mkApp2 edges a b) fun edge => do
        let some left ← member? a b edge primary resolve | return none
        let some right ← member? b a edge primary resolve | return none
        let (support, first, second) ← if left.support == right.support then
            pure (left.support, left.proof, right.proof)
          else do
            let support ← mkAppM ``List.append #[left.support, right.support]
            let first ← mkAppM ``List.mem_append_left #[right.support, left.proof]
            let second ← mkAppM ``List.mem_append_right #[left.support, right.proof]
            pure (support, first, second)
        let both ← mkAppM ``And.intro #[first, second]
        return some (support, ← mkLambdaFVars #[a, b, edge] both)
  let some (support, bounded) := view? | do
    checkpoint.restore
    return none
  let theoremName := if reflexive then ``SupportedClosure.reflexive else ``SupportedClosure.positive
  let proof ← mkAppM theoremName #[edges, support, bounded, arguments[2]!, arguments[3]!]
  let some (_, lowered) := (← inferType proof).app2? ``Iff
    | throwError "finite closure: support bridge is not an equivalence"
  checkWithKernel proof
  return some (lowered, proof)

end Lynth.Finite.SupportedClosureMeta
