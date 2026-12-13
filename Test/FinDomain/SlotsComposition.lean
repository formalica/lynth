module

import Lynth

namespace SlotsCompositionTest

private def appended (size target : Nat) :
    { value : Fin size → Fin 4 // (List.ofFn value |>.map Fin.val |>.append [1]).sum = target } ⊕'
    (∀ value : Fin size → Fin 4, ¬
      (List.ofFn value |>.map Fin.val |>.append [1]).sum = target) := by
  lynth

#guard match appended 0 1 with
  | .inl _ => true
  | .inr _ => false

#guard match appended 3 10 with
  | .inl value => (List.ofFn value.val |>.map Fin.val |>.append [1]).sum = 10
  | .inr _ => false

#guard match appended 3 11 with
  | .inl _ => false
  | .inr _ => true

private def beforeBoundary (value : Fin 4 → Fin 4) : List Nat :=
  ((List.ofFn value).filter (fun item => item.val != 0) |>.takeWhile
    (fun item => decide (item.val < 3))).map Fin.val

private def boundary (target : Nat) :
    { value : Fin 4 → Fin 4 //
      value 0 = 2 ∧ value 1 = 3 ∧ value 2 = 1 ∧ value 3 = 0 ∧
      (beforeBoundary value).sum = target } ⊕'
    (∀ value : Fin 4 → Fin 4, ¬
      (value 0 = 2 ∧ value 1 = 3 ∧ value 2 = 1 ∧ value 3 = 0 ∧
        (beforeBoundary value).sum = target)) := by
  lynth

#guard match boundary 2 with
  | .inl value => beforeBoundary value.val == [2]
  | .inr _ => false

#guard match boundary 3 with
  | .inl _ => false
  | .inr _ => true

private def moved {α : Type} (left right : Nat) (equality : left = right) (value : α) : α :=
  Eq.rec (motive := fun _ _ => α) value equality

private def transported (left right target : Nat) (equality : left = right) :
    { value : Fin 3 → Fin 4 //
      (moved left right equality ((List.ofFn value).map Fin.val)).sum = target } ⊕'
    (∀ value : Fin 3 → Fin 4, ¬
      (moved left right equality ((List.ofFn value).map Fin.val)).sum = target) := by
  lynth

#guard match transported 7 7 9 rfl with
  | .inl value => (List.ofFn value.val |>.map Fin.val).sum = 9
  | .inr _ => false

#guard match transported 7 7 10 rfl with
  | .inl _ => false
  | .inr _ => true

end SlotsCompositionTest
