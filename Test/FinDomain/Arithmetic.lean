module

public import Lynth
public meta import Lean
public meta import Lean.Util.CollectAxioms

/-! Exact arithmetic semantics and the finite interpretation of the shared
Grind traversal. These tests keep the default heartbeat and recursion limits. -/

namespace FiniteArithmeticTest

open Lynth.Arith.Shared
open Lynth.Finite.Arith

private def edgeChecks : Bool :=
  let zero : NatWord := ⟨0, 0⟩
  let one := NatWord.ofNat 1
  let seven := NatWord.ofNat 7
  zero.value == 0 && (seven.add seven).value == 14 &&
    (seven.mul seven).value == 49 && (one.sub seven).value == 0 &&
    (seven.sub one).value == 6 && (seven.div zero).value == 0 &&
    (seven.mod zero).value == 7 && (zero.powBounded zero).value == 1 &&
    (zero.powBounded one).value == 0 &&
    (NatWord.select false seven zero).width == seven.width &&
    (NatWord.select false seven zero).value == 0

#guard edgeChecks

private def arithmeticChecks : Bool :=
  (List.range 17).all fun a => (List.range 17).all fun b =>
    let x := NatWord.ofNat a
    let y := NatWord.ofNat b
    (x.add y).value == a + b && (x.mul y).value == a * b &&
      (x.sub y).value == a - b && (x.div y).value == a / b &&
      (x.mod y).value == a % b &&
      (x.powBounded (NatWord.ofNat (b % 4))).value == a ^ (b % 4)

#guard arithmeticChecks

meta section

open Lean Meta Elab Tactic

private def noLeaf (e : Expr) : MetaM ReflectedNat :=
  throwError "test: no bounded representation for {e}"

/-- Test-only tactic: the public user-facing tactic remains `lynth`. The
certificate and translated program are both checked by the kernel. -/
elab "check_nat_translation" : tactic => do
  let target ← getMainTarget
  let some (domain, predicate) := target.app2? ``Subtype | throwError "test: expected a subtype"
  let .lam _ _ body _ := predicate | throwError "test: expected a subtype"
  let some (_, _, source) := body.eq? | throwError "test: expected an equality"
  let result ← reifyNat noLeaf source
  let answer ← mkAppOptM ``Subtype.mk
    #[some domain, some predicate, some result.word, some result.proof]
  (← getMainGoal).assign answer

end

private def combined (a : Fin 17) (b : Fin 9) (flag : Bool) :
    { w : NatWord // w.value =
      ((if flag then a.val + 3 else a.val - b.val) * (b.val + 1)) / (b.val - 2) % 13 +
        (a.val % 5) ^ b.val } := by
  check_nat_translation

#guard (combined 16 2 true).val.value = 1
#guard (combined 16 3 false).val.value = 1
#guard (combined 0 0 false).val.value = 1

private def arbitraryHelper (x y : Nat) : Nat :=
  let z := x + 7
  (if z % 3 = 1 then z * y else z - y) / (y % 4)

private def helperComposition (a : Fin 13) (b : Fin 8) :
    { w : NatWord // w.value = arbitraryHelper (a.val ^ 2) (b.val + 1) } := by
  check_nat_translation

#guard (helperComposition 12 6).val.value = arbitraryHelper (12 ^ 2) 7

private def symbolicTypeBound {n : Nat} (a : Fin n) :
    { w : NatWord // w.value = (Nat.succ a.val) ^ 2 - a.val + Nat.zero } := by
  check_nat_translation

private def unusualAddition : HAdd Nat Nat Nat := ⟨fun a b => a * b + 1⟩

private def customInstance (a b : Fin 5) :
    { w : NatWord // w.value = @HAdd.hAdd Nat Nat Nat unusualAddition a.val b.val } := by
  check_nat_translation

#guard (customInstance 3 4).val.value = 13

private def unusualNumeral : OfNat Nat 3 := ⟨9⟩

private def customNumeral :
    { w : NatWord // w.value = @OfNat.ofNat Nat 3 unusualNumeral } := by
  check_nat_translation

#guard customNumeral.val.value = 9

meta section

open Lean Meta

private def checkRejected (action : MetaM ReflectedNat) : MetaM Unit := do
  let result ← observing? action
  unless result.isNone do throwError "test: invalid leaf certificate was accepted"

run_meta do
  withLocalDeclD `unbounded (mkConst ``Nat) fun n => do
    checkRejected (reifyNat noLeaf n)
    checkRejected (reifyNat (fun _ => do
      pure ⟨← mkAppM ``NatWord.ofNat #[mkNatLit 0],
        ← mkAppM ``NatWord.value_ofNat #[mkNatLit 0]⟩) n)

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let bound ← mkAppM ``LT.lt #[x, mkNatLit 256]
    withLocalDeclD `hx bound fun hx => do
      let calls ← IO.mkRef 0
      let leaf (e : Expr) : MetaM ReflectedNat := do
        unless e == x do throwError "test: unexpected arithmetic leaf"
        calls.modify (· + 1)
        return ⟨← mkAppM ``NatWord.ofBounded #[mkNatLit 8, x, hx],
          ← mkAppM ``NatWord.value_ofBounded #[mkNatLit 8, x, hx]⟩
      let product ← mkAppM ``HMul.hMul #[x, x]
      let source ← mkAppM ``HAdd.hAdd #[product, product]
      let result ← reifyNat leaf source
      unless (← calls.get) == 1 do throwError "test: arithmetic DAG was expanded repeatedly"
      let expected ← mkEq (← mkAppM ``NatWord.value #[result.word]) source
      discard <| mkAuxTheorem expected result.proof

private def checkAxioms (name : Name) : MetaM Unit := do
  let axioms ← collectAxioms name
  for axiomName in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "unexpected arithmetic proof axiom {axiomName}"

run_meta do
  for name in #[``combined, ``helperComposition, ``symbolicTypeBound, ``customInstance, ``customNumeral,
      ``NatWord.value_add, ``NatWord.value_mul, ``NatWord.value_sub,
      ``NatWord.value_div, ``NatWord.value_mod, ``NatWord.value_powBounded] do
    checkAxioms name

end

end FiniteArithmeticTest
