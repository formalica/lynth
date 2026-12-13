module

import Lean
public meta import Lean.Expr

/-! Prefer an existing finite input presentation before enumerating a
computed constructor result. The caller supplies and certifies the layout. -/

meta section

namespace Lynth.Finite.ApplicationMeta

open Lean Meta

private def select? {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    [MonadExceptOf Exception m] (source bits : Expr) (active : Std.HashSet Expr)
    (kind : Nat) (onlyPresented : Bool)
    (resolve : Expr → m Expr) (indexed presented opaqueConsumer : Expr → MetaM Bool) :
    m (Option (Expr × Expr × Expr)) := do
  let rec select (e : Expr) (direct : Bool) : m (Option (Expr × Expr × Expr)) := do
    let .app fn argument := e | return none
    if argument.hasLooseBVars then return ← select fn direct
    if argument.containsFVar bits.fvarId! && !(← isProof argument) then
      if active.contains argument then
        if let some nested ← select argument direct then return some nested
        return ← select fn direct
      let indexed ← indexed argument
      let type ← whnf (← inferType argument)
      let choice ← match type.getAppFn.constName? with
        | some name =>
          match (← (getEnv : MetaM Environment)).find? name with
          | some (.inductInfo information) =>
            pure (!information.isRec && information.ctors.length > 1)
          | _ => pure false
        | none => pure false
      let represented ← if choice && (direct || onlyPresented) then presented argument
        else pure false
      if (direct || onlyPresented) && !indexed && !represented then
        if let some nested ← select argument direct then return some nested
        return ← select fn direct
      if kind != 1 && !indexed && !represented && !(← opaqueConsumer fn) && !choice then
        if let some nested ← select argument direct then return some nested
        return ← select fn direct
      if type.isForall && !(← opaqueConsumer fn) then return ← select fn direct
      let checkpoint ← Meta.saveState
      try
        let index ← resolve type
        let context ← (withLocalDeclD `argument (← inferType argument) fun value => do
          mkLambdaFVars #[value] (source.replace fun e => if e == argument then some value else none) :
          MetaM Expr)
        checkWithKernel context
        if ← (isTracingEnabledFor `lynth.word.steps : MetaM Bool) then
          let report : MetaM Unit := do
            IO.eprintln s!"[application.select] source={hash source} head={source.getAppFn.constName?.getD .anonymous} argument={hash argument} argumentHead={argument.getAppFn.constName?.getD .anonymous} typeHead={type.getAppFn.constName?.getD .anonymous} direct={direct} indexed={indexed} represented={represented}"
          report
        return some (argument, index, context)
      catch _ => checkpoint.restore
      if let some nested ← select argument direct then return some nested
    select fn direct
  if let some result ← select source true then return some result
  if onlyPresented then return none
  select source false

end Lynth.Finite.ApplicationMeta
