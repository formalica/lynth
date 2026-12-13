module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaSetCardinalityTest

private def chosen {α : Type} (values : α → Bool) : Set α := { value | values value = true }

private noncomputable def shifted {α : Type} (values : Set α) : Nat :=
  values.ncard * 2 + 1

private def valid {size : Nat} (allowed : Fin size → Bool) (target : Nat)
    (values : Fin size → Bool) : Prop :=
  (chosen allowed).ncard ≥ target ∧ (chosen values).ncard = target ∧
    (chosen values ∩ chosen allowed).ncard = target ∧
    shifted (chosen values ∪ chosen allowed) = shifted (chosen allowed) ∧
    (chosen values)ᶜ.ncard + target = size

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

private def functions (width target : Nat) :
    { values : (Fin width → Bool) → Bool // (chosen values).ncard = target } ⊕'
    (∀ values : (Fin width → Bool) → Bool, ¬(chosen values).ncard = target) := by
  lynth

#guard match functions 1 1 with
  | .inl values =>
      ([fun _ : Fin 1 => false, fun _ : Fin 1 => true].filter values.val).length == 1
  | .inr _ => false

#guard match functions 1 3 with
  | .inl _ => false
  | .inr _ => true

#guard match functions 0 1 with
  | .inl values => values.val (fun i => Fin.elim0 i)
  | .inr _ => false

private def listed (support : List Nat) (target : Nat) :
    { result : Option ({ value : Nat // value ∈ support } → Bool) // match result with
      | some values => (chosen values).ncard = target
      | none => ¬∃ values : { value : Nat // value ∈ support } → Bool,
          (chosen values).ncard = target } := by
  lynth

#guard match (listed [1, 1, 2] 2).val with
  | some values => values ⟨1, by decide⟩ && values ⟨2, by decide⟩
  | none => false

#guard (listed [1, 1, 2] 3).val.isNone
#guard (listed [] 0).val.isSome
#guard (listed [] 1).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Set cardinality specifications must use the ordinary facade"
  for name in [``decision, ``functions, ``listed] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected set cardinality solver axiom {axiomName}"

end MetaSetCardinalityTest
