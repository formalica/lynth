/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.NatInstTesters
public import Lean.Meta.LitValues
public import Lynth.Arith.Shared.NatOp
public import Lynth.Arith.Shared.NatBitsOp

/-!
Primitive arithmetic recognition shared by Grind and finite compilation.
The legacy policy preserves Grind's canonical-instance tests and vocabulary.
The extended policy also recognizes kernel operations and conditional terms.
-/

namespace Lynth.Arith.Shared

open Lean Meta

public inductive NatHead where
  | add : Expr → Expr → NatHead
  | mul : Expr → Expr → NatHead
  | sub : Expr → Expr → NatHead
  | div : Expr → Expr → NatHead
  | mod : Expr → Expr → NatHead
  | pow : Expr → Expr → NatHead
  | numeral : Nat → NatHead
  | finVal : Expr → Expr → NatHead
  | conditional : Expr → Expr → Expr → Expr → NatHead
  | bitwise : NatBitsOp → Expr → Expr → NatHead

/-- `legacy` is the original Grind classifier. `extended` accepts ordinary
elaborated applications and kernel forms without assuming canonicalization. -/
public inductive NatPolicy where
  | legacy
  | extended
  deriving BEq

@[inline] public def natHead? (e : Expr) (policy : NatPolicy := .legacy) : MetaM (Option NatHead) := do
  let extended := policy == .extended
  let accepts (test : MetaM Bool) (primitive : Name) : MetaM Bool := do
    if ← test then return true
    if extended then return ← isDefEq e.appFn!.appFn! (mkConst primitive)
    return false
  match_expr e with
  | HAdd.hAdd _ _ _ inst a b =>
    if ← accepts (Structural.isInstHAddNat inst) ``Nat.add then return some (.add a b)
    return none
  | HMul.hMul _ _ _ inst a b =>
    if ← accepts (Structural.isInstHMulNat inst) ``Nat.mul then return some (.mul a b)
    return none
  | HDiv.hDiv _ _ _ inst a b =>
    if ← accepts (Structural.isInstHDivNat inst) ``Nat.div then return some (.div a b)
    return none
  | HMod.hMod _ _ _ inst a b =>
    if ← accepts (Structural.isInstHModNat inst) ``Nat.mod then return some (.mod a b)
    return none
  | HPow.hPow _ _ _ inst a k =>
    if ← accepts (Structural.isInstHPowNat inst) ``Nat.pow then return some (.pow a k)
    return none
  | OfNat.ofNat _ _ _ =>
    let some n ← getNatValue? e | return none
    if extended then
      unless ← isDefEq e (mkNatLit n) do return none
    return some (.numeral n)
  | Fin.val n a => return some (.finVal n a)
  | HSub.hSub _ _ _ inst a b =>
    if extended then
      if ← accepts (Structural.isInstHSubNat inst) ``Nat.sub then return some (.sub a b)
    return none
  | _ =>
    if !extended then return none
    match_expr e with
    | Nat.zero => return some (.numeral 0)
    | Nat.succ a => return some (.add a (mkNatLit 1))
    | Nat.add a b => return some (.add a b)
    | Nat.mul a b => return some (.mul a b)
    | Nat.sub a b => return some (.sub a b)
    | Nat.div a b => return some (.div a b)
    | Nat.mod a b => return some (.mod a b)
    | Nat.pow a b => return some (.pow a b)
    | Nat.land a b => return some (.bitwise .bitAnd a b)
    | Nat.lor a b => return some (.bitwise .bitOr a b)
    | Nat.xor a b => return some (.bitwise .bitXor a b)
    | Nat.shiftLeft a b => return some (.bitwise .shiftLeft a b)
    | Nat.shiftRight a b => return some (.bitwise .shiftRight a b)
    | ite α p inst yes no =>
      if ← isDefEq α (mkConst ``Nat) then return some (.conditional p inst yes no)
      return none
    | _ =>
      match e with
      | .lit (.natVal n) => return some (.numeral n)
      | _ => return none

/-- Consumers share traversal while choosing their own semantic carrier,
variable interpretation, and proof construction. -/
public structure NatAlgebra (m : Type → Type) (α : Type) where
  atom : Expr → m α
  numeral : Expr → Nat → m α
  finValue : Expr → Expr → Expr → m α
  binary : Expr → NatBinOp → Expr → Expr → α → α → m α
  power : Expr → Expr → Expr → α → m α
  conditional : Expr → Expr → Expr → Expr → Expr → α → α → m α
  bitwise? : Option (Expr → NatBitsOp → Expr → Expr → α → α → m α) := none
  lookup? : Option (Expr → m (Option α)) := none
  save? : Option (Expr → α → m Unit) := none

@[specialize] public partial def foldNat [Monad m] [MonadLiftT MetaM m] [Inhabited α]
    (algebra : NatAlgebra m α) (e : Expr) (policy : NatPolicy := .legacy) : m α := do
  if let some lookup := algebra.lookup? then
    if let some result ← lookup e then return result
  let binary (op : NatBinOp) (a b : Expr) : m α := do
    let x ← foldNat algebra a policy
    let y ← foldNat algebra b policy
    algebra.binary e op a b x y
  let result ← match ← natHead? e policy with
  | some (.add a b) => binary .add a b
  | some (.mul a b) => binary .mul a b
  | some (.sub a b) => binary .sub a b
  | some (.div a b) => binary .div a b
  | some (.mod a b) => binary .mod a b
  | some (.numeral n) => algebra.numeral e n
  | some (.pow a k) => algebra.power e a k (← foldNat algebra a policy)
  | some (.finVal n a) => algebra.finValue e n a
  | some (.conditional p inst yes no) =>
    algebra.conditional e p inst yes no (← foldNat algebra yes policy) (← foldNat algebra no policy)
  | some (.bitwise operation a b) =>
    if let some interpret := algebra.bitwise? then
      interpret e operation a b (← foldNat algebra a policy) (← foldNat algebra b policy)
    else algebra.atom e
  | none => algebra.atom e
  if let some save := algebra.save? then save e result
  return result

end Lynth.Arith.Shared
