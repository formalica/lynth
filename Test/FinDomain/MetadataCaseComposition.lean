module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetadataCaseCompositionTest

private inductive Specification where
  | payload (id : Nat) | fixed | cold | warm

private inductive Choice where
  | first | second | third | fourth
  deriving DecidableEq

private def Valid (specification : Option Specification) (value : Choice) : Prop :=
  match specification with
  | some (.payload _) | some .fixed => value = .first
  | some .cold => value = .second ∨ value = .third
  | some .warm => value ≠ .first ∧ value ≠ .fourth
  | none => False

private def solver (specification : Option Specification) :
    { value : Choice // Valid specification value } ⊕'
    (∀ value : Choice, ¬Valid specification value) := by
  lynth

#guard match solver (some (.payload 100)) with
  | .inl value => value.val = .first
  | .inr _ => false

#guard match solver (some .cold) with
  | .inl value => value.val = .second ∨ value.val = .third
  | .inr _ => false

#guard match solver none with
  | .inl _ => false
  | .inr _ => true

private def computedSolver (specifications : List Specification) :
    { values : Fin specifications.length → Choice //
      ∀ i, Valid specifications[i.val]? (values i) } ⊕'
    (∀ values : Fin specifications.length → Choice,
      ¬∀ i, Valid specifications[i.val]? (values i)) := by
  lynth

#guard match computedSolver [.payload 17, .warm, .fixed] with
  | .inl values => values.val 0 = .first ∧ values.val 2 = .first
  | .inr _ => false

#guard match computedSolver [] with
  | .inl _ => true
  | .inr _ => false

private def DeepValid (specification : Option (Option Specification)) (value : Choice) : Prop :=
  match specification with
  | some (some (.payload _)) | some (some .fixed) => value = .first
  | some (some .cold) => value = .second
  | some (some .warm) => value = .third
  | some none | none => False

private def deepSolver (specification : Option (Option Specification)) :
    { value : Choice // DeepValid specification value } ⊕'
    (∀ value : Choice, ¬DeepValid specification value) := by
  lynth

#guard match deepSolver (some (some (.payload 1234))) with
  | .inl value => value.val = .first
  | .inr _ => false

#guard match deepSolver (some none) with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Metadata case composition must use the ordinary facade"
  for name in [``solver, ``computedSolver, ``deepSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected metadata composition axiom {axiomName}"

end MetadataCaseCompositionTest
