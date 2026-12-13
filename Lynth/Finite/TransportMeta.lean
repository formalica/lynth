module

import Lean
import all Lynth.Finite.Transport
public meta import Lean.Expr

/-! Equality transports with definitionally equal endpoint types preserve
their data. The heterogeneous transport theorem also covers proof-dependent
motives; genuinely different endpoint types retain their transport. -/

meta section

namespace Lynth.Finite.TransportMeta

open Lean Meta

private def primitive (expression : Expr) : Bool :=
  [``Eq.rec, ``Eq.recOn, ``Eq.ndrec, ``Eq.ndrecOn, ``cast].any expression.isAppOf

private def erase : Simp.Simproc := fun expression => do
  unless primitive expression do return .done { expr := expression }
  let recursor ← withOptions (fun options => smartUnfolding.set options false) do
    whnfHeadPred expression fun e => pure (!e.isAppOfArity ``Eq.rec 6)
  unless recursor.isAppOfArity ``Eq.rec 6 do return .done { expr := expression }
  let arguments := recursor.getAppArgs
  let value := arguments[3]!
  unless ← isDefEq (← inferType expression) (← inferType value) do
    return .done { expr := expression }
  let heterogeneous ← mkAppM ``Reflection.transport_heq
    #[arguments[2]!, value, arguments[5]!]
  let proof ← mkAppM ``eq_of_heq #[heterogeneous]
  let proof ← mkExpectedTypeHint proof (← mkEq expression value)
  checkWithKernel proof
  return .visit { expr := value, proof? := some proof }

def normalize? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (source.find? primitive).isSome do return none
  let context ← Simp.mkContext {} #[] (← getSimpCongrTheorems)
  let (result, _) ← Simp.mainCore source context {} (methods := { post := erase })
  let some proof := result.proof? | return none
  if result.expr == source then return none
  checkWithKernel proof
  return some (result.expr, proof)

end Lynth.Finite.TransportMeta
