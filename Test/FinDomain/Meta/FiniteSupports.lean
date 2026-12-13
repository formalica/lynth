module

import Lynth
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public meta import Lean.Util.CollectAxioms

/-! A runtime list bounds a set whose element type is infinite. -/

namespace MetaFiniteSupportsTest

private def valid (catalog : List Int) (threshold : Int) (count : Nat) (total : Int)
    (values : Finset Int) : Prop :=
  values ⊆ catalog.toFinset ∧
  (values.filter fun x => threshold ≤ x).card = count ∧
  values.sum id = total ∧
  (∀ x ∈ values, x ≠ 0)

private def solve (catalog : List Int) (threshold : Int) (count : Nat) (total : Int) :
    { result : Option (Finset Int) // match result with
      | some values => valid catalog threshold count total values
      | none => ¬∃ values, valid catalog threshold count total values } := by
  lynth

#guard (solve [-9, 7, 7, 14] 0 2 12).val == some {-9, 7, 14}
#guard (solve [-9, 7, 7, 14] 0 3 12).val.isNone
#guard (solve [-9, 7, 7, 14] 0 2 13).val.isNone
#guard (solve [] 0 0 0).val == some ∅
#guard (solve [] 0 1 0).val.isNone
#guard (solve [0] 0 1 0).val.isNone

private def choose (allowed : Finset Int) (threshold : Int) :
    { result : Option (Finset Int) // match result with
      | some values => values ⊆ allowed ∧ ∃ x ∈ values, threshold < x
      | none => ¬∃ values : Finset Int, values ⊆ allowed ∧ ∃ x ∈ values, threshold < x } := by
  lynth

#guard (choose {-8, 12, 5} 11).val.isSome
#guard (choose {-8, 12, 5} 12).val.isNone
#guard (choose ∅ (-100)).val.isNone

private def edge (catalog : List Int) (forward : Bool) (a b : Int) : Prop :=
  a ∈ catalog ∧ b ∈ catalog ∧ if forward then b = a + 3 else a = b + 3

private def path (catalog : List Int) (a b : Int) :
    { result : Option Bool // match result with
      | some direction => Relation.ReflTransGen (edge catalog direction) a b
      | none => ¬∃ direction, Relation.ReflTransGen (edge catalog direction) a b } := by
  lynth

#guard (path [-10, -7, -7, -4] (-10) (-4)).val == some true
#guard (path [-10, -7, -4] (-4) (-10)).val == some false
#guard (path [-10, -4] (-10) (-4)).val.isNone
#guard (path [-10, -7] (-10) (-4)).val.isNone
#guard (path [] 97 97).val.isSome
#guard (path [] 97 98).val.isNone

private def graph (active : Bool) : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b ∧ active = true
  symm := ⟨fun _ _ ⟨different, enabled⟩ => ⟨Ne.symm different, enabled⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def component (a b : Fin 3) (active : Bool) :
    { result : Option Bool // match result with
      | some flag => flag = active ∧ (graph flag).connectedComponentMk a =
          (graph flag).connectedComponentMk b
      | none => ¬∃ flag, flag = active ∧ (graph flag).connectedComponentMk a =
          (graph flag).connectedComponentMk b } := by
  lynth

#guard (component 0 2 true).val == some true
#guard (component 0 2 false).val.isNone
#guard (component 1 1 false).val == some false

private def permutation (swap : Bool) : Equiv.Perm (Fin 3) :=
  if swap then Equiv.swap 0 1 else Equiv.refl _

private def orbit (a b : Fin 3) :
    { result : Option Bool // match result with
      | some swap => (permutation swap).SameCycle a b
      | none => ¬∃ swap, (permutation swap).SameCycle a b } := by
  lynth

#guard (orbit 0 1).val == some true
#guard (orbit 1 0).val == some true
#guard (orbit 0 2).val.isNone
#guard (orbit 2 2).val.isSome

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Finite support specifications must use the ordinary facade"
  for name in [``solve, ``choose, ``path, ``component, ``orbit] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected finite support solver axiom {axiomName}"

end MetaFiniteSupportsTest
