/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

import Lynth
public meta import Lean

/-! Differential regression against the pre-extraction Grind traversal.
The mock adapters compare callback order and exact generated expressions,
without invoking the vendored engine's unavailable C++ externs. -/

namespace ArithmeticLegacyTest

meta section

open Lean Meta
open Lynth.Arith.Shared

private abbrev M := StateT (Array Expr) MetaM

private def atom (e : Expr) : M (Expr × Expr) := do
  modify (·.push e)
  let value := mkIntNatCast e
  return (value, ← mkEqRefl value)

private def finiteValue (e _n _a : Expr) : M (Expr × Expr) := do
  modify (·.push (mkConst ``Fin.val))
  atom e

/- The old dispatch and recursion, retained as a test oracle. In particular,
raw kernel forms and subtraction remain atoms in legacy mode. -/
open Structural in
private partial def old (e : Expr) : M (Expr × Expr) := do
  match_expr e with
  | HAdd.hAdd _ _ _ inst a b =>
    if ← isInstHAddNat inst then
      let (a', ha) ← old a
      let (b', hb) ← old b
      return (mkIntAdd a' b', mkApp6 (mkConst ``Nat.ToInt.add_congr) a b a' b' ha hb)
    else atom e
  | HMul.hMul _ _ _ inst a b =>
    if ← isInstHMulNat inst then
      let (a', ha) ← old a
      let (b', hb) ← old b
      return (mkIntMul a' b', mkApp6 (mkConst ``Nat.ToInt.mul_congr) a b a' b' ha hb)
    else atom e
  | HDiv.hDiv _ _ _ inst a b =>
    if ← isInstHDivNat inst then
      let (a', ha) ← old a
      let (b', hb) ← old b
      return (mkIntDiv a' b', mkApp6 (mkConst ``Nat.ToInt.div_congr) a b a' b' ha hb)
    else atom e
  | HMod.hMod _ _ _ inst a b =>
    if ← isInstHModNat inst then
      let (a', ha) ← old a
      let (b', hb) ← old b
      return (mkIntMod a' b', mkApp6 (mkConst ``Nat.ToInt.mod_congr) a b a' b' ha hb)
    else atom e
  | OfNat.ofNat _ _ _ =>
    if let some n ← getNatValue? e then
      return (mkIntLit n, mkApp (mkConst ``Nat.ToInt.natCast_ofNat) e)
    else atom e
  | HPow.hPow _ _ _ inst a k =>
    if ← isInstHPowNat inst then
      let (a', ha) ← old a
      return (mkIntPowNat a' k, mkApp4 (mkConst ``Nat.ToInt.pow_congr) a k a' ha)
    else atom e
  | Fin.val n a => finiteValue e n a
  | _ => atom e

private def compare (e : Expr) : MetaM Unit := do
  let (expected, oldCalls) ← (old e).run #[]
  let (actual, newCalls) ← (natToInt { onVariable := atom, finValue := finiteValue } e).run #[]
  unless expected == actual && oldCalls == newCalls do
    throwError "shared Nat-to-Int changed legacy output or callback order for {e}"
  let type ← mkEq (mkIntNatCast e) actual.1
  unless ← isDefEq (← inferType actual.2) type do
    throwError "shared Nat-to-Int generated an ill-typed certificate"
  discard <| mkAuxTheorem type actual.2

private def expressions (a b f : Expr) : MetaM (Array Expr) := do
  let f ← mkAppM ``Fin.val #[f]
  let numeral ← mkAppOptM ``OfNat.ofNat
    #[some (mkConst ``Nat), some (mkNatLit 3), none]
  let mut values := #[a, b, f, numeral, mkNatLit 0, mkNatLit 7]
  let ops := #[``HAdd.hAdd, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod,
    ``HPow.hPow, ``HSub.hSub]
  for i in [:36] do
    let x := values[i % 6]!
    let y := values[(i / 6) % 6]!
    let pair ← mkAppM ops[i % ops.size]! #[x, y]
    let combined ← mkAppM ``HAdd.hAdd #[pair, f]
    values := values.push combined
  values := values.push (mkApp2 (mkConst ``Nat.add) a b)
  values := values.push (mkApp2 (mkConst ``Nat.sub) a b)
  return values

run_meta do
  withLocalDeclD `a (mkConst ``Nat) fun a =>
    withLocalDeclD `b (mkConst ``Nat) fun b =>
      withLocalDeclD `f (mkApp (mkConst ``Fin) (mkNatLit 7)) fun f => do
        for e in ← expressions a b f do compare e

end

end ArithmeticLegacyTest
