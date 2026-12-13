module

import Lean
import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-! Keep computed circuit data explicit across generated helper boundaries.
An invariant expression beneath a callback can then be passed once to the
enclosing helper, rather than recomputed at every callback invocation. This
is typed lambda abstraction and application, hence definitional equality. -/

meta section

namespace Lynth.Finite.CircuitMeta

open Lean Meta

private partial def collect (root : Expr) : MetaM (Array Expr) := do
  let rec visit (value : Expr) (found : Array Expr) : MetaM (Array Expr) := do
    if value != root && value.isApp && !value.hasLooseBVars then
      let type ← whnf (← inferType value)
      if !type.isForall && (type.find? (·.isConstOf ``Std.Tactic.BVDecide.BVExpr)).isSome then
        return if found.contains value then found else found.push value
    match value with
    | .app function argument => visit argument (← visit function found)
    | .lam _ _ body _ | .mdata _ body | .proj _ _ body => visit body found
    | .letE _ _ value body _ => visit body (← visit value found)
    | _ => pure found
  visit root #[]

private def definition (name : Name) (value : Expr) : MetaM Expr := do
  let captures ← collect value
  let types ← captures.mapM inferType
  let replace (mapping : Array (Expr × Expr)) (value : Expr) : Expr :=
    value.replace fun expression => (mapping.find? (·.1 == expression)).map (·.2)
  let rec close (fuel : Nat) (remaining : Array Nat) (arguments parameters : Array Expr)
      (mapping : Array (Expr × Expr)) : MetaM (Expr × Array Expr) := do
    if remaining.isEmpty then
      let body ← mkLambdaFVars parameters (replace mapping value)
      checkWithKernel body
      return (body, arguments)
    else
      let .succ remainingFuel := fuel
        | throwError "circuit sharing: parameter dependency search exhausted"
      let some position := remaining.find? (fun position => remaining.all fun dependency =>
          position == dependency ||
            (types[position]!.find? (· == captures[dependency]!)).isNone)
        | throwError "circuit sharing: cyclic parameter dependencies"
      let type := replace mapping types[position]!
      withLocalDeclD `circuit type fun parameter =>
        close remainingFuel (remaining.filter (· != position)) (arguments.push captures[position]!)
          (parameters.push parameter) (mapping.push (captures[position]!, parameter))
  let checkpoint ← Meta.saveState
  let staged ← try close captures.size (Array.range captures.size) #[] #[] #[] catch _ => do
    checkpoint.restore
    pure (value, #[])
  let function ← mkAuxDefinitionFor name staged.1 (zetaDelta := true)
  return mkAppN function staged.2

end Lynth.Finite.CircuitMeta
