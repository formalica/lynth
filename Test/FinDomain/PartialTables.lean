module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace PartialTablesTest

private def booleanIndex : Lynth.Finite.Index Bool :=
  (Lynth.Finite.Index.fin 3).partial
    (fun code => if code.val = 0 then none else some (code.val == 2))
    (fun value => if value then 2 else 1)
    (by intro value; cases value <;> decide)

#guard booleanIndex.size = 2
#guard booleanIndex.get (booleanIndex.find false) = false
#guard booleanIndex.get (booleanIndex.find true) = true

#guard (Lynth.Finite.Index.function (Lynth.Finite.Index.fin 2)
  (Lynth.Finite.Index.fin 2)).size = 4

#guard (Lynth.Finite.Index.function (Lynth.Finite.Index.fin 0)
  (Lynth.Finite.Index.fin 0)).size = 1

#guard (Lynth.Finite.Index.function (Lynth.Finite.Index.fin 1)
  (Lynth.Finite.Index.fin 0)).size = 0

private abbrev Positive (upper : Nat) := { value : Nat // 1 ≤ value ∧ value ≤ upper }

private def positiveSolver :
    { solve : (upper : Nat) → (Positive upper → Bool) → Option (Positive upper) //
      ∀ upper problem, match solve upper problem with
      | some value => problem value = true
      | none => ¬∃ value, problem value = true } := by
  lynth

#guard (positiveSolver.val 0 (fun _ => true)).isNone

#guard match positiveSolver.val 5 (fun value => value.val == 3) with
  | some value => value.val = 3
  | none => false

#guard (positiveSolver.val 5 (fun _ => false)).isNone

private def functionSolver (problem : (Fin 2 → Bool) → Bool) :
    { value : Fin 2 → Bool // problem value = true } ⊕'
    (∀ value : Fin 2 → Bool, ¬(problem value = true)) := by
  lynth

#guard match functionSolver (fun value => value 0 && !value 1) with
  | .inl value => value.val 0 && !value.val 1
  | .inr _ => false

#guard match functionSolver (fun _ => false) with
  | .inl _ => false
  | .inr _ => true

private structure Machine where
  next : Bool → Bool
  involutive : ∀ value, next (next value) = value

private def machineSolver (problem : Machine → Machine → Bool) :
    { pair : Fin 2 → Machine // pair 0 ≠ pair 1 ∧ problem (pair 0) (pair 1) = true } ⊕'
    (∀ pair : Fin 2 → Machine, ¬(pair 0 ≠ pair 1 ∧ problem (pair 0) (pair 1) = true)) := by
  lynth

#guard match machineSolver (fun first second => first.next false != second.next false) with
  | .inl value => (value.val 0).next false != (value.val 1).next false
  | .inr _ => false

#guard match machineSolver (fun _ _ => false) with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Partial tables must use the ordinary facade"
  for name in [``positiveSolver, ``functionSolver, ``machineSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected partial table axiom {axiomName}"

end PartialTablesTest
