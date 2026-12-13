module

import Lynth
public meta import Lean.Util.CollectAxioms

/-! Automatic primitive composition through the ordinary tactic interface. -/

namespace FiniteFrontendTest

/-- Its implementation mixes lists, arithmetic, conditionals and a fold.
The Boolean application rule is independent of this helper's name/body. -/
private def unusual (left right : Bool) : Bool :=
  let values : List Nat := [if left then 1 else 0, if right then 1 else 0]
  values.foldl (fun total value => total + value) 0 % 2 == 1

private def computed :
    { f : Fin 17 → Bool // ∀ i, unusual (f i) (decide (i.val % 2 = 1)) = true } := by
  lynth

#guard ∀ i : Fin 17, unusual (computed.val i) (decide (i.val % 2 = 1)) = true

private def oddRing (f : Fin 17 → Bool) : Prop := ∀ i, f i ≠ f (i + 1)

private def ringDecision : { f : Fin 17 → Bool // oddRing f } ⊕'
    (∀ f : Fin 17 → Bool, ¬oddRing f) := by
  lynth

#guard match ringDecision with
  | .inl _ => false
  | .inr _ => true

private def runtimeDecision (input : Bool) :
    { f : Fin 17 → Bool // ∀ i, f i = input } ⊕'
      (∀ f : Fin 17 → Bool, ¬(∀ i, f i = input)) := by
  lynth

#guard match runtimeDecision true with
  | .inl f => f.val 16
  | .inr _ => false

#guard match runtimeDecision false with
  | .inl f => !(f.val 16)
  | .inr _ => false

private def conditionals :
    { f : Fin 17 → Bool // ∀ i, (if f i then f (i + 1) else f (i + 2)) = true } := by
  lynth

#guard ∀ i : Fin 17, (if conditionals.val i then conditionals.val (i + 1) else conditionals.val (i + 2)) = true

private def indices :
    { f : Fin 17 → Bool // ∀ i, f (if f i then i else i + 1) = true } := by
  lynth

#guard ∀ i : Fin 17, indices.val (if indices.val i then i else i + 1) = true

private def emptyFunction : { f : Fin 0 → Bool // ∀ i, f i = true } := by
  lynth

/-- Exercises shared denotation and model certification beyond the size
that previously exhausted recursion in a single global reduction. -/
private def larger : { f : Fin 128 → Bool // ∀ i, f i = decide (i.val % 2 = 1) } := by
  lynth

#guard larger.val 0 = false
#guard larger.val 127 = true

private def quantified :
    { f : Fin 17 → Bool // ∀ i, ∃ b : Bool, b = f i ∧
      ∃ j : Fin 2, decide (j.val = 1) = b } := by
  lynth

#guard ∀ i : Fin 17, ∃ b : Bool, b = quantified.val i ∧ ∃ j : Fin 2, decide (j.val = 1) = b

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "The primitive frontend must work through ordinary Lynth imports"
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in [``computed, ``ringDecision, ``runtimeDecision, ``conditionals,
      ``indices, ``emptyFunction, ``larger, ``quantified] do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.filter fun ax => !standard.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected frontend axioms in {name}: {unexpected}"
  let mut sharedChecks := 0
  for info in (← (← Lean.getEnv).getLocalConstantInfos) do
    let .thmInfo theoremInfo := info.toConstantInfo | continue
    unless theoremInfo.name.toString.contains "lynth_finite_check" do continue
    unless theoremInfo.value.getUsedConstants.contains ``Lynth.Finite.checkSat_ofFn do
      throwError "Model certificate {theoremInfo.name} did not use the shared Array bridge"
    sharedChecks := sharedChecks + 1
  unless sharedChecks > 0 do
    throwError "Expected compositional model certificates"

end FiniteFrontendTest
