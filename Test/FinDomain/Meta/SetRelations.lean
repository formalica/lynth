module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaSetRelationsTest

private def separate (size capacity leftTotal rightTotal : Nat) :
    { result : Option (List (Fin size) × List (Fin size)) // match result with
      | some (left, right) => left.length ≤ capacity ∧ right.length ≤ capacity ∧
          (left.map Fin.val).sum = leftTotal ∧ (right.map Fin.val).sum = rightTotal ∧
          Disjoint ({x | x ∈ left} : Set (Fin size)) {x | x ∈ right}
      | none => ¬∃ left right : List (Fin size),
          left.length ≤ capacity ∧ right.length ≤ capacity ∧
          (left.map Fin.val).sum = leftTotal ∧ (right.map Fin.val).sum = rightTotal ∧
          Disjoint ({x | x ∈ left} : Set (Fin size)) {x | x ∈ right} } := by
  lynth

#guard (separate 3 1 2 1).val.isSome
#guard (separate 2 1 1 1).val.isNone
#guard (separate 0 2 0 0).val == some ([], [])
#guard (separate 0 2 1 0).val.isNone
#guard (separate 2 0 0 0).val == some ([], [])

private def select (size : Nat) (required excluded : Fin size → Bool) :
    { result : Option (Fin size → Bool) // match result with
      | some chosen => ({x | chosen x} : Set (Fin size)) = {x | required x} ∧
          Disjoint ({x | chosen x} : Set (Fin size)) {x | excluded x}
      | none => ¬∃ chosen : Fin size → Bool,
          ({x | chosen x} : Set (Fin size)) = {x | required x} ∧
          Disjoint ({x | chosen x} : Set (Fin size)) {x | excluded x} } := by
  lynth

#guard (select 3 (fun x => x.val == 2) (fun x => x.val == 1)).val.isSome
#guard (select 3 (fun x => x.val == 1) (fun x => x.val == 1)).val.isNone
#guard (select 0 (fun _ => true) (fun _ => true)).val.isSome
#guard (select 2 (fun _ => false) (fun _ => true)).val.isSome
#guard (select 2 (fun _ => true) (fun _ => true)).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Set relation specifications must use the ordinary facade"
  for name in [``separate, ``select] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected set relation solver axiom {axiomName}"

end MetaSetRelationsTest
