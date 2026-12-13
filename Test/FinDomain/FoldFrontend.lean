module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace FoldFrontendTest

private def Valid (items : List (Fin 8)) (initial target : Bool) (answer : Fin 8 → Bool) : Prop :=
  items.foldl (fun accumulator item => accumulator != answer item) initial = target ∧
  items.all (fun item => answer item || !answer item) = true ∧
  items.any answer = target

-- The metadata container has arbitrary runtime length. The output layout is
-- fixed, while the generated encoder folds over the actual container.
private def runtimeFold (items : List (Fin 8)) (initial target : Bool) :
    { answer : Fin 8 → Bool // Valid items initial target answer } ⊕'
    (∀ answer : Fin 8 → Bool, ¬Valid items initial target answer) := by
  lynth

#guard match runtimeFold (List.replicate 65 0) false true with
  | .inl value => value.val 0
  | .inr _ => false

#guard match runtimeFold (List.replicate 64 0) false true with
  | .inl _ => false
  | .inr _ => true

#guard match runtimeFold [] false false with
  | .inl _ => true
  | .inr _ => false

#guard match runtimeFold [] false true with
  | .inl _ => false
  | .inr _ => true

private def naturalRows (items : List Nat) :
    { answer : Fin 4 → Fin 4 // items.all (fun item => decide ((answer 0).val + item = 4)) } ⊕'
    (∀ answer : Fin 4 → Fin 4, ¬items.all (fun item => decide ((answer 0).val + item = 4))) := by
  lynth

#guard match naturalRows [1] with
  | .inl value => (value.val 0).val = 3
  | .inr _ => false

#guard match naturalRows [1, 2] with
  | .inl _ => false
  | .inr _ => true

private def integerRows (items : List Int) (target : Bool) :
    { answer : Fin 4 → Fin 4 //
      items.foldl (fun accumulator item => accumulator != decide (((answer 0).val : Int) ≤ item)) false = target } ⊕'
    (∀ answer : Fin 4 → Fin 4, ¬
      (items.foldl (fun accumulator item => accumulator != decide (((answer 0).val : Int) ≤ item)) false = target)) := by
  lynth

#guard match integerRows [-3, 10] true with
  | .inl _ => true
  | .inr _ => false

#guard match integerRows [-3, 10, 10] true with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Runtime folds must use the ordinary facade"
  for name in [``runtimeFold, ``naturalRows, ``integerRows] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected fold compiler axiom {axiomName}"

end FoldFrontendTest
