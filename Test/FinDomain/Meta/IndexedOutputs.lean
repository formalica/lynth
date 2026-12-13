module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaIndexedOutputsTest

private abbrev Cell (support : List (Nat × Int)) :=
  { value : Nat × Int // value ∈ support }

private def choice (support : List (Nat × Int)) (x : Nat) (y : Int) :
    { result : Option (Cell support) // match result with
      | some value => value.val = (x, y)
      | none => ¬∃ value : Cell support, value.val = (x, y) } := by
  lynth

#guard (choice [(10000, -7), (3, 11)] 10000 (-7)).val.map Subtype.val == some (10000, -7)
#guard (choice [(10000, -7), (3, 11)] 20 0).val.isNone
#guard (choice [(10000, -7), (10000, -7), (3, 11)] 10000 (-7)).val.isSome
#guard (choice [] 0 0).val.isNone

private def valid {support : List (Nat × Int)} (target : Nat)
    (next : Cell support → Cell support) : Prop :=
  (∀ cell, (next cell).val.1 = target) ∧ ∀ cell, next (next cell) = next cell

private def endomorphism (support : List (Nat × Int)) (target : Nat) :
    { result : Option (Cell support → Cell support) // match result with
      | some next => valid target next
      | none => ¬∃ next : Cell support → Cell support, valid target next } := by
  lynth

#guard match (endomorphism [(10000, -7), (3, 11)] 10000).val with
  | some next => (next ⟨(3, 11), by decide⟩).val.1 == 10000
  | none => false

#guard (endomorphism [(10000, -7), (3, 11)] 20).val.isNone
#guard (endomorphism [] 20).val.isSome

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Indexed output specifications must use the ordinary facade"
  for name in [``choice, ``endomorphism] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected indexed output solver axiom {axiomName}"

end MetaIndexedOutputsTest
