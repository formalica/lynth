module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace DataFrontendTest

private def optionTest (target : Fin 12) :
    { f : Fin 3 → Option (Fin 8) //
      (f 0).isSome ∧ ((f 0).getD 0).val = target.val } ⊕'
    (∀ f : Fin 3 → Option (Fin 8), ¬
      ((f 0).isSome ∧ ((f 0).getD 0).val = target.val)) := by
  lynth

#guard match optionTest 5 with
  | .inl value => ((value.val 0).getD 0).val = 5
  | .inr _ => false

#guard match optionTest 10 with
  | .inl _ => false
  | .inr _ => true

private def sumTest (target : Fin 12) :
    { f : Fin 3 → (Fin 8 ⊕ Fin 4) //
      (f 0).elim Fin.val (fun a => a.val + 8) = target.val } ⊕'
    (∀ f : Fin 3 → (Fin 8 ⊕ Fin 4), ¬
      ((f 0).elim Fin.val (fun a => a.val + 8) = target.val)) := by
  lynth

#guard match sumTest 10 with
  | .inl value => (value.val 0).elim Fin.val (fun a => a.val + 8) = 10
  | .inr _ => false

private structure Selection where
  enabled : Bool
  value : Nat
  bounded : value ≤ 5

private def boundedFields (target : Fin 12) :
    { f : Fin 2 → Selection //
      (if (f 0).enabled then (f 0).value else 0) + (f 1).value = target.val } ⊕'
    (∀ f : Fin 2 → Selection, ¬
      ((if (f 0).enabled then (f 0).value else 0) + (f 1).value = target.val)) := by
  lynth

#guard match boundedFields 8 with
  | .inl value => (if (value.val 0).enabled then (value.val 0).value else 0) + (value.val 1).value = 8
  | .inr _ => false

#guard match boundedFields 11 with
  | .inl _ => false
  | .inr _ => true

private structure IndexedBound (i : Fin 4) where
  value : Nat
  bounded : value ≤ i.val

private abbrev DependentOutput := (i : Fin 4) → IndexedBound i

private def ValidDependent (demand : Fin 4 → Fin 4) (answer : DependentOutput) : Prop :=
  ∀ i, (answer i).value = (demand i).val

private def dependentSolver :
    { solver : (Fin 4 → Fin 4) → Option DependentOutput //
      (∀ d a, solver d = some a → ValidDependent d a) ∧
      (∀ d, (∃ a, ValidDependent d a) → ∃ a, solver d = some a) ∧
      (∀ d, solver d = none ↔ ¬∃ a, ValidDependent d a) } := by
  lynth

#guard (dependentSolver.val id).isSome
#guard (dependentSolver.val (fun _ => 1)).isNone

private inductive Vertex where
  | a | b | c | d
  deriving DecidableEq

private inductive Label where
  | first | second | third
  deriving DecidableEq

private abbrev Graph := Vertex → Vertex → Bool
private abbrev Labeling := Vertex → Label

private def ValidLabeling (graph : Graph) (labels : Labeling) : Prop :=
  ∀ a b, graph a b = true → labels a ≠ labels b

private def labelingSolver :
    { solver : Graph → Option Labeling //
      (∀ g a, solver g = some a → ValidLabeling g a) ∧
      (∀ g, (∃ a, ValidLabeling g a) → ∃ a, solver g = some a) ∧
      (∀ g, solver g = none ↔ ¬∃ a, ValidLabeling g a) } := by
  lynth

#guard (labelingSolver.val (fun _ _ => false)).isSome
#guard (labelingSolver.val (fun a b => decide (a ≠ b))).isNone

private inductive Collection where
  | descending | ascending | repeated
  deriving DecidableEq

private def elements : Collection → List Nat
  | .descending => [1, 0]
  | .ascending => [0, 1]
  | .repeated => [1, 1]

private def orderedCollection : { value : Collection //
    (elements value).Pairwise Nat.lt ∧ ∀ item ∈ elements value, item < 2 } := by
  lynth

#guard orderedCollection.val = .ascending

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Data compilation must use the ordinary facade"
  for name in [``optionTest, ``sumTest, ``boundedFields, ``dependentSolver, ``labelingSolver,
      ``orderedCollection] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected data compiler axiom {axiomName}"

end DataFrontendTest
