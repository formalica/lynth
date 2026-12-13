module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace SignedFrontendTest

private def signedWitness : { f : Fin 8 → Fin 8 //
    (((f 0).val : Int) - 6) * (((f 1).val : Int) - 3) = -6 ∧
    ((f 0).val : Int) - 6 < 0 ∧ -2 ≤ ((f 1).val : Int) - 3 } := by
  lynth

#guard (((signedWitness.val 0).val : Int) - 6) *
    (((signedWitness.val 1).val : Int) - 3) = -6

private def signedChoice (target : Fin 4) :
    { f : Fin 3 → Bool //
      (if f 0 then (-7 : Int) else 3) + (if f 1 then -2 else 1) =
        (target.val : Int) - 9 } ⊕'
    (∀ f : Fin 3 → Bool, ¬
      ((if f 0 then (-7 : Int) else 3) + (if f 1 then -2 else 1) =
        (target.val : Int) - 9)) := by
  lynth

#guard match signedChoice 0 with
  | .inl value => (if value.val 0 then (-7 : Int) else 3) + (if value.val 1 then -2 else 1) = -9
  | .inr _ => false

#guard match signedChoice 1 with
  | .inl _ => false
  | .inr _ => true

private def signedDivision (target : Fin 14) :
    { f : Fin 2 → Fin 8 //
      (((f 0).val : Int) - 6) / (((f 1).val : Int) - 3) = (target.val : Int) - 5 ∧
      (((f 0).val : Int) - 6) % (((f 1).val : Int) - 3) = 1 } ⊕'
    (∀ f : Fin 2 → Fin 8, ¬
      ((((f 0).val : Int) - 6) / (((f 1).val : Int) - 3) = (target.val : Int) - 5 ∧
      (((f 0).val : Int) - 6) % (((f 1).val : Int) - 3) = 1)) := by
  lynth

#guard match signedDivision 2 with
  | .inl value => (((value.val 0).val : Int) - 6) / (((value.val 1).val : Int) - 3) = -3
  | .inr _ => false

#guard match signedDivision 13 with
  | .inl _ => false
  | .inr _ => true

private def signedToNat (target : Fin 16) :
    { f : Fin 2 → Fin 8 //
      (((f 0).val : Int) - 5).natAbs + (((f 1).val : Int) - 3).toNat = target.val } ⊕'
    (∀ f : Fin 2 → Fin 8, ¬
      ((((f 0).val : Int) - 5).natAbs + (((f 1).val : Int) - 3).toNat = target.val)) := by
  lynth

#guard match signedToNat 6 with
  | .inl value => (((value.val 0).val : Int) - 5).natAbs +
      (((value.val 1).val : Int) - 3).toNat = 6
  | .inr _ => false

#guard match signedToNat 15 with
  | .inl _ => false
  | .inr _ => true

private def divisionByZero : { f : Fin 8 → Fin 8 //
    (((f 0).val : Int) - 6) / 0 = 0 ∧
    (((f 0).val : Int) - 6) % 0 = -3 } := by
  lynth

#guard ((divisionByZero.val 0).val : Int) - 6 = -3

private def signedPower (target : Fin 129) :
    { p : Fin 8 × Fin 4 // ((p.1.val : Int) - 4) ^ p.2.val = (target.val : Int) - 64 } ⊕'
    (∀ p : Fin 8 × Fin 4, ¬
      (((p.1.val : Int) - 4) ^ p.2.val = (target.val : Int) - 64)) := by
  lynth

#guard match signedPower 37 with
  | .inl value => ((value.val.1.val : Int) - 4) ^ value.val.2.val = -27
  | .inr _ => false

#guard match signedPower 53 with
  | .inl _ => false
  | .inr _ => true

private def integerMetadata (target : Int) :
    { f : Fin 2 → Fin 8 // ((f 0).val : Int) - 4 = target } ⊕'
    (∀ f : Fin 2 → Fin 8, ¬(((f 0).val : Int) - 4 = target)) := by
  lynth

#guard match integerMetadata (-3) with
  | .inl value => ((value.val 0).val : Int) - 4 = -3
  | .inr _ => false

#guard match integerMetadata 1000 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Signed compilation must use the ordinary facade"
  for name in [``signedWitness, ``signedChoice, ``signedDivision, ``signedToNat,
      ``divisionByZero, ``signedPower, ``integerMetadata] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected signed compiler axiom {axiomName}"

end SignedFrontendTest
