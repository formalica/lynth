module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaSetImagesTest

private noncomputable def score (values : Set Int) : Nat := values.ncard * 3 + 2

private def valid {size : Nat} (labels : Fin size → Int) (marker : Int)
    (target : Nat) (switch : Bool) (chosen : Fin size → Bool) : Prop :=
  let values := labels '' { i | chosen i = true }
  let remapped := (fun value : Int => 2 * value - 1) '' values
  values.ncard = target ∧ (values ∪ {marker}).ncard = target + 1 ∧
    (values \ {marker}).ncard = target ∧
    (values ∩ Set.range labels).ncard = target ∧
    (if switch then values else values ∪ {marker}).ncard = target + (if switch then 0 else 1) ∧
    score values = target * 3 + 2 ∧ remapped.ncard = target ∧
    (∀ value ∈ remapped, ∃ original ∈ values, value = 2 * original - 1)

private def decision (size target : Nat) (labels : Fin size → Int) (marker : Int)
    (switch : Bool) :
    { result : Option (Fin size → Bool) // match result with
      | some chosen => valid labels marker target switch chosen
      | none => ¬∃ chosen : Fin size → Bool, valid labels marker target switch chosen } := by
  lynth

private def labels (i : Fin 3) : Int := if i.val = 1 then 7 else -10000

#guard match (decision 3 2 labels 999 true).val with
  | some chosen => chosen 1 && (chosen 0 || chosen 2)
  | none => false
#guard (decision 3 2 labels 999 false).val.isSome
#guard (decision 3 3 labels 999 true).val.isNone
#guard (decision 3 2 labels 7 true).val.isNone
#guard (decision 0 0 (fun _ => 0) 999 false).val.isSome
#guard (decision 0 1 (fun _ => 0) 999 true).val.isNone

-- The support is small even though the ambient label type is large.
private def characters (size target : Nat) (labels : Fin size → Option Char) :
    { result : Option (Fin size → Bool) // match result with
      | some chosen => (labels '' { i | chosen i = true }).ncard = target
      | none => ¬∃ chosen : Fin size → Bool,
          (labels '' { i | chosen i = true }).ncard = target } := by
  lynth

#guard (characters 3 2 (fun i => if i.val = 1 then none else some 'λ')).val.isSome
#guard (characters 3 3 (fun i => if i.val = 1 then none else some 'λ')).val.isNone
#guard (characters 0 0 (fun _ => none)).val.isSome
#guard (characters 0 1 (fun _ => none)).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Set image specifications must use the ordinary facade"
  for name in [``decision, ``characters] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected set image solver axiom {axiomName}"

end MetaSetImagesTest
