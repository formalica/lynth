module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaVariableListsTest

private def bounded (size capacity target : Nat) :
    { result : Option (List (Fin size)) // match result with
      | some values => values.length ≤ capacity ∧ values.Nodup ∧ (values.map Fin.val).sum = target
      | none => ¬∃ values : List (Fin size),
          values.length ≤ capacity ∧ values.Nodup ∧ (values.map Fin.val).sum = target } := by
  lynth

#guard match (bounded 4 2 5).val with
  | some values => values.length ≤ 2 && (values.map Fin.val).sum == 5
  | none => false
#guard (bounded 4 1 5).val.isNone
#guard (bounded 4 0 0).val == some []
#guard (bounded 0 3 0).val == some []
#guard (bounded 0 3 1).val.isNone

private def distinct (size target : Nat) :
    { result : Option (List (Fin size)) // match result with
      | some values => values.Nodup ∧ (values.map Fin.val).sum = target
      | none => ¬∃ values : List (Fin size), values.Nodup ∧ (values.map Fin.val).sum = target } := by
  lynth

#guard (distinct 3 3).val.isSome
#guard (distinct 2 2).val.isNone
#guard (distinct 0 0).val == some []
#guard (distinct 0 1).val.isNone

private def families (count size : Nat) (target : Fin count → Nat) :
    { result : Option (Fin count → List (Fin size)) // match result with
      | some values => ∀ i, (values i).Nodup ∧ ((values i).map Fin.val).sum = target i
      | none => ¬∃ values : Fin count → List (Fin size),
          ∀ i, (values i).Nodup ∧ ((values i).map Fin.val).sum = target i } := by
  lynth

#guard match (families 2 3 (fun i => if i.val = 0 then 1 else 3)).val with
  | some values => ((values 0).map Fin.val).sum == 1 && ((values 1).map Fin.val).sum == 3
  | none => false
#guard (families 2 2 (fun i => if i.val = 0 then 1 else 2)).val.isNone
#guard (families 0 0 (fun _ => 0)).val.isSome

private def numeric (count bound : Nat) (target : Fin count → Nat) :
    { result : Option (Fin count → Nat) // match result with
      | some values => ∀ i, values i ≤ bound ∧ values i + 1 = target i
      | none => ¬∃ values : Fin count → Nat,
          ∀ i, values i ≤ bound ∧ values i + 1 = target i } := by
  lynth

#guard match (numeric 2 3 (fun i => if i.val = 0 then 1 else 4)).val with
  | some values => values 0 == 0 && values 1 == 3
  | none => false
#guard (numeric 1 2 (fun _ => 4)).val.isNone
#guard (numeric 0 0 (fun _ => 0)).val.isSome

private def natural (capacity bound target : Nat) :
    { result : Option (List Nat) // match result with
      | some values => values.length ≤ capacity ∧ (∀ value ∈ values, value ≤ bound) ∧
          values.sum = target
      | none => ¬∃ values : List Nat, values.length ≤ capacity ∧
          (∀ value ∈ values, value ≤ bound) ∧ values.sum = target } := by
  lynth

#guard (natural 3 2 6).val == some [2, 2, 2]
#guard (natural 3 2 7).val.isNone
#guard (natural 0 0 0).val == some []
#guard (natural 3 0 0).val.isSome

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Variable list specifications must use the ordinary facade"
  for name in [``bounded, ``distinct, ``families, ``numeric, ``natural] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected variable list solver axiom {axiomName}"

end MetaVariableListsTest
