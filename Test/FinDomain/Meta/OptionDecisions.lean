module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaOptionDecisionsTest

private def scalar (size target : Nat) :
    { result : Option (Fin size) // match result with
      | some value => value.val = target
      | none => ¬∃ value : Fin size, value.val = target } := by
  lynth

#guard (scalar 3 2).val.map Fin.val == some 2
#guard (scalar 3 3).val.isNone
#guard (scalar 0 0).val.isNone

private def valid {size : Nat} (allowed : Fin size → Bool) (target : Nat)
    (values : Fin size → Bool) : Prop :=
  ((List.finRange size).filter values).length = target ∧
    ∀ i, values i = true → allowed i = true

private def decision (size target : Nat) (allowed : Fin size → Bool) :
    { result : Option (Fin size → Bool) // match result with
      | some values => valid allowed target values
      | none => ¬∃ values : Fin size → Bool, valid allowed target values } := by
  lynth

private def evenRows (i : Fin 4) : Bool := i.val % 2 == 0

#guard match (decision 4 2 evenRows).val with
  | some values => ((List.finRange 4).filter values).length == 2 &&
      (List.finRange 4).all (fun i => !values i || evenRows i)
  | none => false

#guard (decision 4 3 evenRows).val.isNone
#guard (decision 0 0 (fun _ => false)).val.isSome
#guard (decision 0 1 (fun _ => false)).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Certified Option decisions must use the ordinary facade"
  for name in [``scalar, ``decision] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected Option decision axiom {axiomName}"

end MetaOptionDecisionsTest
