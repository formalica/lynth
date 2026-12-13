module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace RuntimeDimensionsTest

private def constantTable : (size : Nat) → (target : Bool) →
    { value : Fin size → Bool // ∀ i, value i = target } ⊕'
    (∀ value : Fin size → Bool, ¬∀ i, value i = target) := by
  lynth

#guard match constantTable 0 true with
  | .inl _ => true
  | .inr _ => false

#guard match constantTable 12 true with
  | .inl value => (List.finRange 12).all value.val
  | .inr _ => false

private def contradictoryTable (size : Nat) :
    { value : Fin (size + 1) → Bool // ∀ i, value i = !value i } ⊕'
    (∀ value : Fin (size + 1) → Bool, ¬∀ i, value i = !value i) := by
  lynth

#guard match contradictoryTable 0 with
  | .inl _ => false
  | .inr _ => true

#guard match contradictoryTable 12 with
  | .inl _ => false
  | .inr _ => true

private def existentialTable (size : Nat) :
    { value : Fin size → Bool // ∃ i, value i = true } ⊕'
    (∀ value : Fin size → Bool, ¬∃ i, value i = true) := by
  lynth

#guard match existentialTable 0 with
  | .inl _ => false
  | .inr _ => true

#guard match existentialTable 8 with
  | .inl value => (List.finRange 8).any value.val
  | .inr _ => false

private abbrev Item (items : List Nat) := { value : Nat // value ∈ items }

private def listedTable (items : List Nat) :
    { value : Item items → Fin 4 // ∀ i, (value i).val = i.val % 4 } ⊕'
    (∀ value : Item items → Fin 4, ¬∀ i, (value i).val = i.val % 4) := by
  lynth

#guard match listedTable [] with
  | .inl _ => true
  | .inr _ => false

#guard match listedTable [5, 5, 7] with
  | .inl value => (value.val ⟨5, by simp⟩).val = 1 ∧ (value.val ⟨7, by simp⟩).val = 3
  | .inr _ => false

private def variableWord (width target : Nat) :
    { value : BitVec width // value.toNat = target } ⊕'
    (∀ value : BitVec width, ¬value.toNat = target) := by
  lynth

#guard match variableWord 0 0 with
  | .inl value => value.val.toNat = 0
  | .inr _ => false

#guard match variableWord 0 1 with
  | .inl _ => false
  | .inr _ => true

#guard match variableWord 5 31 with
  | .inl value => value.val.toNat = 31
  | .inr _ => false

#guard match variableWord 5 32 with
  | .inl _ => false
  | .inr _ => true

private def variableFinite (bound target : Nat) :
    { value : Fin (bound + 1) // value.val = target } ⊕'
    (∀ value : Fin (bound + 1), ¬value.val = target) := by
  lynth

#guard match variableFinite 0 0 with
  | .inl value => value.val.val = 0
  | .inr _ => false

#guard match variableFinite 3 4 with
  | .inl _ => false
  | .inr _ => true

private def metadataDivisor (exponent target : Nat) :
    { value : Fin 8 // value.val / 2 ^ exponent = target } ⊕'
    (∀ value : Fin 8, ¬value.val / 2 ^ exponent = target) := by
  lynth

#guard match metadataDivisor 1 3 with
  | .inl value => value.val.val / 2 = 3
  | .inr _ => false

#guard match metadataDivisor 10 1 with
  | .inl _ => false
  | .inr _ => true

private def ValidComplement {size : Nat} (input output : Fin size → Bool) : Prop :=
  ∀ i, output i = !input i

private def solverFamily : (size : Nat) →
    { solver : (Fin size → Bool) → Option (Fin size → Bool) //
      (∀ input output, solver input = some output → ValidComplement input output) ∧
      (∀ input, (∃ output, ValidComplement input output) → ∃ output, solver input = some output) ∧
      (∀ input, solver input = none ↔ ¬∃ output, ValidComplement input output) } := by
  lynth

#guard ((solverFamily 0).val fun i => Fin.elim0 i).isSome

#guard match (solverFamily 8).val (fun i => decide (i.val % 2 = 0)) with
  | some value => (List.finRange 8).all fun i => value i == !decide (i.val % 2 = 0)
  | none => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Runtime dimensions must use the ordinary facade"
  for name in [``constantTable, ``contradictoryTable, ``existentialTable, ``listedTable,
      ``variableWord, ``variableFinite, ``metadataDivisor, ``solverFamily] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected runtime dimension axiom {axiomName}"

end RuntimeDimensionsTest
