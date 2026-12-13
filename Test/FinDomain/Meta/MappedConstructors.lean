module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaMappedConstructorsTest

private abbrev Label (bound : Nat) := { value : Nat // 1 ≤ value ∧ value ≤ bound }

private def mapped {size bound : Nat} (values : Fin size → Option (Label bound))
    (i : Fin size) : Option Int :=
  (Option.map (fun value : Label bound => (value.val : Int) * 3 - 7) ∘ values) i

private def optional (size bound : Nat) (target : Fin size → Option Int) :
    { result : Option (Fin size → Option (Label bound)) // match result with
      | some values => ∀ i, mapped values i = target i
      | none => ¬∃ values : Fin size → Option (Label bound), ∀ i, mapped values i = target i } := by
  lynth

#guard match (optional 2 2 (fun i => if i.val = 0 then some (-4) else none)).val with
  | some values => (values 0).map Subtype.val == some 1 && (values 1).isNone
  | none => false
#guard (optional 1 2 (fun _ => some 0)).val.isNone
#guard (optional 1 0 (fun _ => none)).val.isSome
#guard (optional 1 0 (fun _ => some (-4))).val.isNone
#guard (optional 0 0 (fun _ => none)).val.isSome

private def transformed {size bound : Nat} (values : Fin size → Option (Label bound))
    (i : Fin size) : Nat ⊕ Int :=
  match values i with
  | none => .inl 42
  | some value => .inr ((value.val : Int) * 3 - 7)

private def alternatives (size bound : Nat) (target : Fin size → Nat ⊕ Int) :
    { result : Option (Fin size → Option (Label bound)) // match result with
      | some values => ∀ i, transformed values i = target i
      | none => ¬∃ values : Fin size → Option (Label bound),
          ∀ i, transformed values i = target i } := by
  lynth

#guard (alternatives 1 2 (fun _ => .inr (-1))).val.isSome
#guard (alternatives 1 2 (fun _ => .inl 42)).val.isSome
#guard (alternatives 1 2 (fun _ => .inl 43)).val.isNone
#guard (alternatives 1 0 (fun _ => .inr (-4))).val.isNone
#guard (alternatives 0 0 (fun _ => .inl 0)).val.isSome

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Mapped constructor specifications must use the ordinary facade"
  for name in [``optional, ``alternatives] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected mapped constructor solver axiom {axiomName}"

end MetaMappedConstructorsTest
