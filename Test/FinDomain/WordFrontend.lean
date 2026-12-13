module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace WordFrontendTest

private def weighted : { f : Fin 64 → Bool //
    ((if f 0 then 2 else 0) + (if f 1 then 3 else 0)) *
      ((if f 2 then 1 else 0) + 1) - (if f 3 then 2 else 0) = 8 } := by
  lynth

#guard ((if weighted.val 0 then 2 else 0) + (if weighted.val 1 then 3 else 0)) *
    ((if weighted.val 2 then 1 else 0) + 1) - (if weighted.val 3 then 2 else 0) = 8

private def finiteTable (target : Fin 12) :
    { f : Fin 3 → Fin 4 // (f 0).val + (f 1).val + (f 2).val = target.val } ⊕'
      (∀ f : Fin 3 → Fin 4, ¬((f 0).val + (f 1).val + (f 2).val = target.val)) := by
  lynth

#guard match finiteTable 6 with
  | .inl value => (value.val 0).val + (value.val 1).val + (value.val 2).val == 6
  | .inr _ => false

#guard match finiteTable 11 with
  | .inl _ => false
  | .inr _ => true

private def naturalMetadata (target : Nat) :
    { f : Fin 3 → Fin 8 // (f 0).val + (f 1).val + (f 2).val = target } ⊕'
    (∀ f : Fin 3 → Fin 8, ¬((f 0).val + (f 1).val + (f 2).val = target)) := by
  lynth

#guard match naturalMetadata 6 with
  | .inl value => (value.val 0).val + (value.val 1).val + (value.val 2).val = 6
  | .inr _ => false

#guard match naturalMetadata 30 with
  | .inl _ => false
  | .inr _ => true

private def compoundBound (target : Fin 10) :
    { value : Fin (2 ^ 3 - 1) // value.val = target.val } ⊕'
    (∀ value : Fin (2 ^ 3 - 1), ¬value.val = target.val) := by
  lynth

#guard match compoundBound 6 with
  | .inl value => value.val.val = 6
  | .inr _ => false

#guard match compoundBound 7 with
  | .inl _ => false
  | .inr _ => true

private abbrev Item := { n : Nat // n ∈ [3, 5] }

-- The guard proof occurs inside the argument passed to the synthesized function.
-- Certification cannot use a Decidable instance for the original Nat quantifier.
private def proofDependent : { f : Item → Fin 4 //
    ∀ n : Nat, ∀ h : n ∈ [3, 5], (f ⟨n, h⟩).val + 1 = 3 } := by
  lynth

#guard (proofDependent.val ⟨3, by simp⟩).val = 2
#guard (proofDependent.val ⟨5, by simp⟩).val = 2

private def symbolicPower (target : Fin 32) :
    { p : Fin 4 × Fin 4 // p.1.val ^ p.2.val = target.val } ⊕'
    (∀ p : Fin 4 × Fin 4, ¬(p.1.val ^ p.2.val = target.val)) := by
  lynth

#guard match symbolicPower 27 with
  | .inl value => value.val.1.val ^ value.val.2.val = 27
  | .inr _ => false

#guard match symbolicPower 11 with
  | .inl _ => false
  | .inr _ => true

private def symbolicRead (target : Fin 4) :
    { f : Fin 4 → Fin 4 // f (f 0) = target ∧ f 0 ≠ 0 } ⊕'
    (∀ f : Fin 4 → Fin 4, ¬(f (f 0) = target ∧ f 0 ≠ 0)) := by
  lynth

#guard match symbolicRead 3 with
  | .inl value => value.val (value.val 0) = 3 ∧ value.val 0 ≠ 0
  | .inr _ => false

private def filteredCounts (wanted : Fin 4) :
    { f : Fin 3 → Fin 2 //
      ((List.ofFn fun i => (f i).val).filter fun value => value % 2 == 0).length = wanted.val ∧
      ((List.ofFn fun i => (f i).val).filter fun value => value % 2 == 1).sum = 2 } ⊕'
    (∀ f : Fin 3 → Fin 2, ¬
      (((List.ofFn fun i => (f i).val).filter fun value => value % 2 == 0).length = wanted.val ∧
      ((List.ofFn fun i => (f i).val).filter fun value => value % 2 == 1).sum = 2)) := by
  lynth

#guard match filteredCounts 1 with
  | .inl value =>
      ((List.ofFn fun i => (value.val i).val).filter fun value => value % 2 == 0).length = 1
  | .inr _ => false

#guard match filteredCounts 3 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Word compilation must use the ordinary facade"
  for name in [``weighted, ``finiteTable, ``proofDependent, ``symbolicPower, ``symbolicRead,
      ``filteredCounts, ``naturalMetadata, ``compoundBound] do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected word compiler axiom {axiomName}"

end WordFrontendTest
