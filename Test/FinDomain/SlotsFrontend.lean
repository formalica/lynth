module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace SlotsFrontendTest

private def countSelected (size target : Nat) :
    { value : Fin size → Bool // ((List.ofFn value).filter id).length = target } ⊕'
    (∀ value : Fin size → Bool, ¬((List.ofFn value).filter id).length = target) := by
  lynth

#guard match countSelected 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match countSelected 5 3 with
  | .inl value => ((List.ofFn value.val).filter id).length = 3
  | .inr _ => false

#guard match countSelected 5 6 with
  | .inl _ => false
  | .inr _ => true

private def weighted (items : List Nat) (target : Nat) :
    { value : Fin 4 → Bool //
      ((items.map fun item => if value ⟨item % 4, Nat.mod_lt _ (by decide)⟩ then item else 0).filter
        fun item => item % 2 == 1).sum = target } ⊕'
    (∀ value : Fin 4 → Bool, ¬
      (((items.map fun item => if value ⟨item % 4, Nat.mod_lt _ (by decide)⟩ then item else 0).filter
        fun item => item % 2 == 1).sum = target)) := by
  lynth

#guard match weighted [1, 2, 3] 4 with
  | .inl value => value.val 1 && value.val 3
  | .inr _ => false

#guard match weighted [1, 2, 3] 2 with
  | .inl _ => false
  | .inr _ => true

private def transformed (value : Fin 3 → Fin 4) : List Nat :=
  2 :: (List.ofFn value).filterMap (fun item => if item.val % 2 == 0 then some (item.val + 1) else none)

private def transformedSolver (target : Nat) :
    { value : Fin 3 → Fin 4 // (transformed value ++ []).sum = target } ⊕'
    (∀ value : Fin 3 → Fin 4, ¬(transformed value ++ []).sum = target) := by
  lynth

#guard match transformedSolver 11 with
  | .inl value => (transformed value.val).sum = 11
  | .inr _ => false

#guard match transformedSolver 12 with
  | .inl _ => false
  | .inr _ => true

private def foldSelected (size : Nat) (target : Bool) :
    { value : Fin size → Fin 4 //
      ((List.ofFn value).filter fun item => item.val % 2 == 0).foldl
        (fun accumulator item => xor accumulator (item.val == 2)) false = target } ⊕'
    (∀ value : Fin size → Fin 4, ¬
      (((List.ofFn value).filter fun item => item.val % 2 == 0).foldl
        (fun accumulator item => xor accumulator (item.val == 2)) false = target)) := by
  lynth

#guard match foldSelected 0 true with
  | .inl _ => false
  | .inr _ => true

#guard match foldSelected 3 true with
  | .inl value =>
    ((List.ofFn value.val).filter fun item => item.val % 2 == 0).foldl
      (fun accumulator item => xor accumulator (item.val == 2)) false
  | .inr _ => false

private def prefixSelected (size target : Nat) :
    { value : Fin size → Bool //
      (((List.ofFn value).filter id).takeWhile id).length = target } ⊕'
    (∀ value : Fin size → Bool, ¬
      ((((List.ofFn value).filter id).takeWhile id).length = target)) := by
  lynth

#guard match prefixSelected 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match prefixSelected 4 3 with
  | .inl value => (((List.ofFn value.val).filter id).takeWhile id).length = 3
  | .inr _ => false

#guard match prefixSelected 4 5 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "List compilation must use the ordinary facade"
  for name in [``countSelected, ``weighted, ``transformedSolver, ``foldSelected,
      ``prefixSelected] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected list compiler axiom {axiomName}"

end SlotsFrontendTest
