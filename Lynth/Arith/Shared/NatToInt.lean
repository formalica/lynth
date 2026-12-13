/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lynth.Arith.Shared.NatExpr
public import Init.Data.Int.OfNat

/-!
The proof-producing natural-to-integer traversal extracted from Grind.
Consumers supply their variable handling and finite-value adapter; arithmetic
recognition and congruence-proof construction are shared.
-/

namespace Lynth.Arith.Shared

open Lean Meta

public structure NatToIntHooks (m : Type → Type) where
  onVariable : Expr → m (Expr × Expr)
  finValue : Expr → Expr → Expr → m (Expr × Expr)

/-- Return an integer expression and a proof that it denotes the source
natural number. Legacy mode preserves the original Grind traversal. -/
@[specialize] public def natToInt [Monad m] [MonadLiftT MetaM m]
    (hooks : NatToIntHooks m) (e : Expr) : m (Expr × Expr) :=
  foldNat {
    atom := hooks.onVariable
    numeral := fun e n =>
      pure (mkIntLit n, mkApp (mkConst ``Nat.ToInt.natCast_ofNat) e)
    finValue := hooks.finValue
    binary := fun e op a b (a', h₁) (b', h₂) => do
      let operation : Option ((Expr → Expr → Expr) × Name) := match op with
        | .add => some (mkIntAdd, ``Nat.ToInt.add_congr)
        | .mul => some (mkIntMul, ``Nat.ToInt.mul_congr)
        | .div => some (mkIntDiv, ``Nat.ToInt.div_congr)
        | .mod => some (mkIntMod, ``Nat.ToInt.mod_congr)
        | .sub => none
      match operation with
      | none => hooks.onVariable e
      | some (build, lemma) =>
        return (build a' b', mkApp6 (mkConst lemma) a b a' b' h₁ h₂)
    power := fun _ a k (a', h₁) =>
      pure (mkIntPowNat a' k, mkApp4 (mkConst ``Nat.ToInt.pow_congr) a k a' h₁)
    conditional := fun e _ _ _ _ _ _ => hooks.onVariable e
  } e

end Lynth.Arith.Shared
