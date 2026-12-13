module

import Lynth
import Mathlib.Data.BitVec
public meta import Lean.Util.CollectAxioms

open scoped BigOperators

namespace MetaFiniteSumsTest

private def naturals (size bound target : Nat) (active : Finset (Fin size)) :
    { result : Option (Fin size → Fin (bound + 1)) // match result with
      | some values => (∑ i ∈ active, (values i).val) = target
      | none => ¬∃ values : Fin size → Fin (bound + 1),
          (∑ i ∈ active, (values i).val) = target } := by
  lynth

#guard match (naturals 3 2 4 {0, 2}).val with
  | some values => (values 0).val + (values 2).val == 4
  | none => false

#guard (naturals 3 2 5 {0, 2}).val.isNone
#guard (naturals 0 0 0 ∅).val.isSome
#guard (naturals 0 0 1 ∅).val.isNone

private def signed (size : Nat) (active : Finset (Fin size))
    (weights : Fin size → Int) (target : Int) :
    { result : Option (Fin size → Bool) // match result with
      | some values => (∑ i ∈ active, if values i then weights i else 0) = target
      | none => ¬∃ values : Fin size → Bool,
          (∑ i ∈ active, if values i then weights i else 0) = target } := by
  lynth

private def weights (i : Fin 3) : Int := if i.val = 0 then -3 else if i.val = 1 then 5 else 7

#guard match (signed 3 Finset.univ weights 2).val with
  | some values => (∑ i : Fin 3, if values i then weights i else 0) == 2
  | none => false

#guard (signed 3 Finset.univ weights 1).val.isNone
#guard (signed 0 ∅ (fun _ => 0) 0).val.isSome
#guard (signed 0 ∅ (fun _ => 0) (-1)).val.isNone

private def words (size width : Nat) (active : Finset (Fin size))
    (weights : Fin size → BitVec width) (target : BitVec width) :
    { result : Option (Fin size → Bool) // match result with
      | some values => (∀ i, values i = true) ∧
          (∑ i ∈ active, if values i then weights i else 0) = target
      | none => ¬∃ values : Fin size → Bool, (∀ i, values i = true) ∧
          (∑ i ∈ active, if values i then weights i else 0) = target } := by
  lynth

#guard match (words 2 2 Finset.univ (fun _ => 2) 0).val with
  | some values => (List.finRange 2).all values
  | none => false

#guard (words 2 2 Finset.univ (fun _ => 2) 1).val.isNone
#guard (words 2 0 Finset.univ (fun _ => 0) 0).val.isSome

-- The Boolean operator and identity are metadata, rather than a fixed
-- arithmetic instance chosen by the frontend.
private def booleans (laws : AddCommMonoid Bool) (size : Nat) (target : Bool) :
    { result : Option (Fin size → Bool) // match result with
      | some values => @Finset.sum (Fin size) Bool laws Finset.univ values = target
      | none => ¬∃ values : Fin size → Bool,
          @Finset.sum (Fin size) Bool laws Finset.univ values = target } := by
  lynth

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Finite sum specifications must use the ordinary facade"
  for name in [``naturals, ``signed, ``words, ``booleans] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected finite sum solver axiom {axiomName}"

end MetaFiniteSumsTest
