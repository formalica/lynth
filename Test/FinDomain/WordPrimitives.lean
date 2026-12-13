module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace WordPrimitivesTest

private def symbolicBit (size position : Nat) (expected : Bool) :
    { value : Fin (size + 1) × Fin 8 //
      (value.1.val * 3 + 1).testBit value.2.val = expected ∧ value.2.val = position } ⊕'
    (∀ value : Fin (size + 1) × Fin 8,
      ¬((value.1.val * 3 + 1).testBit value.2.val = expected ∧ value.2.val = position)) := by
  lynth

#guard match symbolicBit 15 5 true with
  | .inl value => (value.val.1.val * 3 + 1).testBit 5
  | .inr _ => false

#guard match symbolicBit 15 7 true with
  | .inl _ => false
  | .inr _ => true

#guard match symbolicBit 0 0 false with
  | .inl _ => false
  | .inr _ => true

private def wrapNat (width bound target : Nat) :
    { value : Fin (bound + 1) // (BitVec.ofNat width (value.val + 17)).toNat = target } ⊕'
    (∀ value : Fin (bound + 1), ¬((BitVec.ofNat width (value.val + 17)).toNat = target)) := by
  lynth

#guard match wrapNat 3 7 0 with
  | .inl value => (BitVec.ofNat 3 (value.val.val + 17)).toNat = 0
  | .inr _ => false

#guard match wrapNat 3 7 8 with
  | .inl _ => false
  | .inr _ => true

#guard match wrapNat 0 7 0 with
  | .inl _ => true
  | .inr _ => false

#guard match wrapNat 0 7 1 with
  | .inl _ => false
  | .inr _ => true

private def wrapInt (width bound target : Nat) :
    { value : Fin (bound + 1) //
      (BitVec.ofInt width ((value.val : Int) - 8)).toNat = target } ⊕'
    (∀ value : Fin (bound + 1),
      ¬((BitVec.ofInt width ((value.val : Int) - 8)).toNat = target)) := by
  lynth

#guard match wrapInt 4 3 11 with
  | .inl value => (BitVec.ofInt 4 ((value.val.val : Int) - 8)).toNat = 11
  | .inr _ => false

#guard match wrapInt 3 3 3 with
  | .inl value => (BitVec.ofInt 3 ((value.val.val : Int) - 8)).toNat = 3
  | .inr _ => false

#guard match wrapInt 3 3 4 with
  | .inl _ => false
  | .inr _ => true

#guard match wrapInt 0 3 0 with
  | .inl _ => true
  | .inr _ => false

private def readWordBit (width position : Nat) (expected : Bool) :
    { value : BitVec width // value.getLsbD position = expected } ⊕'
    (∀ value : BitVec width, ¬(value.getLsbD position = expected)) := by
  lynth

#guard match readWordBit 6 5 true with
  | .inl value => value.val.getLsbD 5
  | .inr _ => false

#guard match readWordBit 6 6 true with
  | .inl _ => false
  | .inr _ => true

#guard match readWordBit 0 0 false with
  | .inl _ => true
  | .inr _ => false

private def boolWord (target : Nat) :
    { value : Bool // (BitVec.ofBool value).toNat = target } ⊕'
    (∀ value : Bool, ¬((BitVec.ofBool value).toNat = target)) := by
  lynth

#guard match boolWord 1 with
  | .inl value => value.val
  | .inr _ => false

#guard match boolWord 2 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Word primitives must use the ordinary facade"
  for name in [``symbolicBit, ``wrapNat, ``wrapInt, ``readWordBit, ``boolWord] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected word primitive axiom {axiomName}"

end WordPrimitivesTest
