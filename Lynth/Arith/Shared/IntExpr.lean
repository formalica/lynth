module

prelude
public import Lean.Meta.IntInstTesters
public import Lean.Meta.LitValues
public import Lynth.Arith.Shared.IntOp

/-! Compositional integer recognition. Canonical-instance tests and definitional
equality preserve the meaning of locally overridden arithmetic operations. -/

namespace Lynth.Arith.Shared

open Lean Meta

public inductive IntHead where
  | binary : IntBinOp → Expr → Expr → IntHead
  | division : Bool → Expr → Expr → IntHead
  | power : Expr → Expr → IntHead
  | negative : Expr → IntHead
  | natural : Expr → IntHead
  | numeral : Int → IntHead
  | conditional : Expr → Expr → Expr → Expr → IntHead

public def intHead? (e : Expr) : MetaM (Option IntHead) := do
  let accepts (test : MetaM Bool) (primitive : Name) : MetaM Bool := do
    if ← test then return true
    isDefEq e.appFn!.appFn! (mkConst primitive)
  match_expr e with
  | HAdd.hAdd _ _ _ inst a b =>
    if ← accepts (Structural.isInstHAddInt inst) ``Int.add then return some (.binary .add a b)
    return none
  | HSub.hSub _ _ _ inst a b =>
    if ← accepts (Structural.isInstHSubInt inst) ``Int.sub then return some (.binary .sub a b)
    return none
  | HMul.hMul _ _ _ inst a b =>
    if ← accepts (Structural.isInstHMulInt inst) ``Int.mul then return some (.binary .mul a b)
    return none
  | HDiv.hDiv _ _ _ inst a b =>
    if ← accepts (Structural.isInstHDivInt inst) ``Int.ediv then return some (.division false a b)
    return none
  | HMod.hMod _ _ _ inst a b =>
    if ← accepts (Structural.isInstHModInt inst) ``Int.emod then return some (.division true a b)
    return none
  | HPow.hPow _ _ _ inst a exponent =>
    if ← accepts (Structural.isInstHPowInt inst) ``Int.pow then return some (.power a exponent)
    return none
  | Neg.neg _ _ a =>
    if ← isDefEq e.appFn! (mkConst ``Int.neg) then return some (.negative a)
    return none
  | Int.add a b => return some (.binary .add a b)
  | Int.sub a b => return some (.binary .sub a b)
  | Int.mul a b => return some (.binary .mul a b)
  | Int.ediv a b => return some (.division false a b)
  | Int.emod a b => return some (.division true a b)
  | Int.pow a exponent => return some (.power a exponent)
  | Int.neg a => return some (.negative a)
  | Int.negSucc a => return some (.negative
      (mkApp (mkConst ``Int.ofNat) (mkApp (mkConst ``Nat.succ) a)))
  | Int.ofNat a => return some (.natural a)
  | ite α p inst yes no =>
    if ← isDefEq α (mkConst ``Int) then return some (.conditional p inst yes no)
    return none
  | _ =>
    if let some value ← getIntValue? e then
      unless ← isDefEq e (mkIntLit value) do return none
      return some (.numeral value)
    return none

public structure IntAlgebra (m : Type → Type) (α : Type) where
  atom : Expr → m α
  numeral : Expr → Int → m α
  natural : Expr → Expr → m α
  negative : Expr → Expr → α → m α
  binary : Expr → IntBinOp → Expr → Expr → α → α → m α
  division : Expr → Bool → Expr → Expr → α → α → m α
  power : Expr → Expr → Expr → α → m α
  conditional : Expr → Expr → Expr → Expr → Expr → α → α → m α
  lookup? : Option (Expr → m (Option α)) := none
  save? : Option (Expr → α → m Unit) := none

@[specialize] public partial def foldInt [Monad m] [MonadLiftT MetaM m] [Inhabited α]
    (algebra : IntAlgebra m α) (e : Expr) : m α := do
  if let some lookup := algebra.lookup? then
    if let some result ← lookup e then return result
  let result ← match ← intHead? e with
    | some (.binary op a b) =>
      algebra.binary e op a b (← foldInt algebra a) (← foldInt algebra b)
    | some (.division remainder a b) =>
      algebra.division e remainder a b (← foldInt algebra a) (← foldInt algebra b)
    | some (.power a exponent) => algebra.power e a exponent (← foldInt algebra a)
    | some (.negative a) => algebra.negative e a (← foldInt algebra a)
    | some (.natural a) => algebra.natural e a
    | some (.numeral n) => algebra.numeral e n
    | some (.conditional p inst yes no) =>
      algebra.conditional e p inst yes no (← foldInt algebra yes) (← foldInt algebra no)
    | none => algebra.atom e
  if let some save := algebra.save? then save e result
  return result

end Lynth.Arith.Shared
