module

public import Lynth.Arith.Shared.NatWord
public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.LitValues
public meta import Lynth.Arith.Shared.NatExpr
import Batteries.Logic

/-!
The finite interpretation of the shared arithmetic traversal. Every result
includes a kernel-checkable equality with its source. Leaves are supplied
by the representation compiler; this layer never invents independent SAT
variables for computations it does not understand.

This is the arithmetic-to-word stage. Lowering these words into the shared
SAT circuit and automatic datatype representation are separate stages.
-/

namespace Lynth.Finite.Arith

open Lynth.Arith.Shared
open Lean Meta

meta section

/-- A bounded word expression and a proof that its natural value equals the
original expression. Widths must come from the input representation. -/
public structure ReflectedNat where
  word : Expr
  proof : Expr
  deriving Inhabited

/-- Validate leaf certificates at the representation boundary as well as
operation certificates. This catches disconnected or incorrectly sized
input encodings before a SAT query can be constructed. -/
private def checked (source : Expr) (r : ReflectedNat) : MetaM ReflectedNat := do
  unless ← isDefEq (← inferType source) (mkConst ``Nat) do
    throwError "finite arithmetic: source is not a natural number"
  let expected ← mkEq (← mkAppM ``NatWord.value #[r.word]) source
  unless ← isDefEq (← inferType r.proof) expected do
    throwError "finite arithmetic: invalid representation certificate for {source}"
  return r

private def quoteOp (op : NatBinOp) : Expr :=
  match op with
  | .add => mkConst ``NatBinOp.add
  | .mul => mkConst ``NatBinOp.mul
  | .sub => mkConst ``NatBinOp.sub
  | .div => mkConst ``NatBinOp.div
  | .mod => mkConst ``NatBinOp.mod

private abbrev ReifyM := StateRefT (Std.HashMap Expr ReflectedNat) MetaM

/-- Interpret arbitrary compositions of the shared Nat primitives. The
callback must provide the actual source value's bounded representation.
Fin projections obtain their bound from the type. Definitions unfold at
unsupported heads, with no inspection of user helper or puzzle names. -/
private partial def reify (leaf : Expr → MetaM ReflectedNat) (source : Expr) :
    ReifyM ReflectedNat := do
  let atom (e : Expr) : ReifyM ReflectedNat := do
    let reduced ← whnf e
    if reduced != e then
      return ← checked e (← reify leaf reduced)
    checked e (← leaf e)
  let result ← foldNat {
    lookup? := some fun e => return (← get)[e]?
    save? := some fun e r => modify fun cache => cache.insert e r
    atom := atom
    numeral := fun e n => do
      let word ← mkAppM ``NatWord.ofNat #[mkNatLit n]
      checked e ⟨word, ← mkAppM ``NatWord.value_ofNat #[mkNatLit n]⟩
    finValue := fun e _ a => do
      let word ← mkAppM ``NatWord.ofFin #[a]
      checked e ⟨word, ← mkAppM ``NatWord.value_ofFin #[a]⟩
    binary := fun e op _ _ a b => do
      let op := quoteOp op
      let word ← mkAppM ``NatWord.binary #[op, a.word, b.word]
      let bridge ← mkAppM ``NatWord.value_binary #[op, a.word, b.word]
      let congruence ← mkAppM ``congrArg₂
        #[mkApp (mkConst ``NatBinOp.eval) op, a.proof, b.proof]
      checked e ⟨word, ← mkAppM ``Eq.trans #[bridge, congruence]⟩
    power := fun e _ exponent a => do
      if let some n ← getNatValue? (← whnf exponent) then
        let word ← mkAppM ``NatWord.pow #[a.word, mkNatLit n]
        let bridge ← mkAppM ``NatWord.value_pow #[a.word, mkNatLit n]
        let f ← withLocalDeclD `a (mkConst ``Nat) fun a =>
          mkLambdaFVars #[a] (mkApp2 (mkConst ``Nat.pow) a (mkNatLit n))
        let congruence ← mkAppM ``congrArg #[f, a.proof]
        checked e ⟨word, ← mkAppM ``Eq.trans #[bridge, congruence]⟩
      else
        let b ← reify leaf exponent
        let word ← mkAppM ``NatWord.powBounded #[a.word, b.word]
        let bridge ← mkAppM ``NatWord.value_powBounded #[a.word, b.word]
        let congruence ← mkAppM ``congrArg₂ #[mkConst ``Nat.pow, a.proof, b.proof]
        checked e ⟨word, ← mkAppM ``Eq.trans #[bridge, congruence]⟩
    conditional := fun e p inst _ _ a b => do
      let word ← mkAppOptM ``NatWord.ite #[some p, some inst, some a.word, some b.word]
      let bridge ← mkAppOptM ``NatWord.value_ite #[some p, some inst, some a.word, some b.word]
      let f ← withLocalDeclD `a (mkConst ``Nat) fun a =>
        withLocalDeclD `b (mkConst ``Nat) fun b => do
          mkLambdaFVars #[a, b] (← mkAppOptM ``ite
            #[some (mkConst ``Nat), some p, some inst, some a, some b])
      let congruence ← mkAppM ``congrArg₂ #[f, a.proof, b.proof]
      checked e ⟨word, ← mkAppM ``Eq.trans #[bridge, congruence]⟩
  } source .extended
  checked source result

/-- Reify once per source DAG node. The callback provides a proof about the
actual leaf; it cannot silently substitute an unrelated symbolic variable. -/
public def reifyNat (leaf : Expr → MetaM ReflectedNat) (source : Expr) :
    MetaM ReflectedNat :=
  (reify leaf source).run' {}

end

end Lynth.Finite.Arith
