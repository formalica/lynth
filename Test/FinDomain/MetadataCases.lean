module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetadataCasesTest

private inductive Specification where
  | zero
  | bound (limit : Nat)
  | window (low high : Int)

private def Valid (specification : Specification) (value : Fin 3 → Fin 4) : Prop :=
  match specification with
  | .zero => ∀ i, (value i).val = 0
  | .bound limit => (∀ i, (value i).val ≤ limit) ∧ ∃ i, (value i).val = limit
  | .window low high => ∀ i, low ≤ ((value i).val : Int) ∧ ((value i).val : Int) ≤ high

private def specificationSolver (specification : Specification) :
    { value : Fin 3 → Fin 4 // Valid specification value } ⊕'
    (∀ value : Fin 3 → Fin 4, ¬Valid specification value) := by
  lynth

#guard match specificationSolver .zero with
  | .inl value => (value.val 0).val = 0
  | .inr _ => false

#guard match specificationSolver (.bound 2) with
  | .inl _ => true
  | .inr _ => false

#guard match specificationSolver (.bound 7) with
  | .inl _ => false
  | .inr _ => true

#guard match specificationSolver (.window (-2) (-1)) with
  | .inl _ => false
  | .inr _ => true

private def optionalConstraint (limit : Option Nat) :
    { value : Fin 8 // ∀ n, limit = some n → value.val = n } ⊕'
    (∀ value : Fin 8, ¬∀ n, limit = some n → value.val = n) := by
  lynth

#guard match optionalConstraint none with
  | .inl _ => true
  | .inr _ => false

#guard match optionalConstraint (some 3) with
  | .inl value => value.val.val = 3
  | .inr _ => false

#guard match optionalConstraint (some 12) with
  | .inl _ => false
  | .inr _ => true

private def constraintList (limits : List (Option Nat)) :
    { value : Fin 8 // ∀ limit ∈ limits, ∀ n, limit = some n → value.val = n } ⊕'
    (∀ value : Fin 8, ¬∀ limit ∈ limits, ∀ n, limit = some n → value.val = n) := by
  lynth

#guard match constraintList [none, some 3] with
  | .inl value => value.val.val = 3
  | .inr _ => false

#guard match constraintList [some 3, some 4] with
  | .inl _ => false
  | .inr _ => true

private def naturalValue (offset : Option Nat) (value : Fin 2 → Bool) : Nat :=
  match offset with
  | none => if value 0 then 2 else 1
  | some offset => offset + (if value 0 then 1 else 0)

private def naturalCase (offset : Option Nat) (target : Nat) :
    { value : Fin 2 → Bool // naturalValue offset value = target } ⊕'
    (∀ value : Fin 2 → Bool, ¬naturalValue offset value = target) := by
  lynth

#guard match naturalCase none 2 with
  | .inl value => value.val 0
  | .inr _ => false

#guard match naturalCase (some 9) 12 with
  | .inl _ => false
  | .inr _ => true

private def integerValue (offset : Option Int) (value : Fin 2 → Fin 4) : Int :=
  match offset with
  | none => ((value 0).val : Int) - 2
  | some offset => offset + ((value 0).val : Int)

private def integerCase (offset : Option Int) (target : Int) :
    { value : Fin 2 → Fin 4 // integerValue offset value = target } ⊕'
    (∀ value : Fin 2 → Fin 4, ¬integerValue offset value = target) := by
  lynth

#guard match integerCase (some (-2)) 1 with
  | .inl value => (value.val 0).val = 3
  | .inr _ => false

#guard match integerCase (some 8) 1 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Metadata elimination must use the ordinary facade"
  for name in [``specificationSolver, ``optionalConstraint, ``constraintList, ``naturalCase, ``integerCase] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected metadata case axiom {axiomName}"

end MetadataCasesTest
