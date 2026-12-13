module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace ConstructorFrontendTest

private inductive Payload where
  | stop
  | data (enabled : Bool) (value : Fin 4)

private def code : Payload → Nat
  | .stop => 0
  | .data enabled value => if enabled then value.val + 1 else value.val + 5

private def payloadSolver (target : Fin 12) :
    { f : Fin 3 → Payload // code (f 0) = target.val } ⊕'
    (∀ f : Fin 3 → Payload, ¬(code (f 0) = target.val)) := by
  lynth

#guard match payloadSolver 7 with
  | .inl value => code (value.val 0) = 7
  | .inr _ => false

#guard match payloadSolver 11 with
  | .inl _ => false
  | .inr _ => true

private inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {n : Nat} (head : Bool) (tail : Bits n) : Bits (n + 1)

private abbrev Relation := Bits 2 → Bits 2 → Bool

private def bitsSolver :
    { solver : Relation → Bits 2 → Option (Bits 2) //
      (∀ p x y, solver p x = some y → p x y = true) ∧
      (∀ p x, (∃ y, p x y = true) → ∃ y, solver p x = some y) ∧
      (∀ p x, solver p x = none ↔ ¬∃ y, p x y = true) } := by
  lynth

private def swap : Relation := fun x y =>
  match x, y with
  | .cons a (.cons b .nil), .cons c (.cons d .nil) => (c == b) && (d == a)

private def sample : Bits 2 := .cons false (.cons true .nil)

#guard (bitsSolver.val swap sample).isSome
#guard (bitsSolver.val (fun _ _ => false) sample).isNone

private inductive Decision (α : Type) (predicate : α → Prop) where
  | found (value : { a : α // predicate a })
  | absent (proof : ∀ a, ¬predicate a)

private def distinctValues : Decision (Fin 3 → Fin 2)
    (fun values => (List.ofFn fun i => (values i).val).Nodup) := by
  lynth

#guard match distinctValues with
  | .found _ => false
  | .absent _ => true

private inductive Collection where
  | first
  | second
  | third

private def Collection.values : Collection → List Nat
  | .first => [2, 2]
  | .second => [1, 3]
  | .third => [3]

private def collectionSolver :
    { value : Collection // value.values.length = 2 ∧
      value.values.Pairwise (fun a b => a ≠ b ∧ a < b) } ⊕'
    (∀ value : Collection, ¬(value.values.length = 2 ∧
      value.values.Pairwise (fun a b => a ≠ b ∧ a < b))) := by
  lynth

#guard match collectionSolver with
  | .inl value => value.val.values == [1, 3]
  | .inr _ => false

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Constructor compilation must use the ordinary facade"
  for name in [``payloadSolver, ``bitsSolver, ``distinctValues, ``collectionSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected constructor compiler axiom {axiomName}"

end ConstructorFrontendTest
