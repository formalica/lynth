module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaSolverInterfacesTest

private structure Contract (bound : Nat) (solve : Nat → Option (Fin (bound + 1))) : Prop where
  rejected : ∀ target, solve target = none ↔
    ¬∃ value : Fin (bound + 1), value.val = target
  accepted : ∀ target value, solve target = some value → value.val = target
  covers : ∀ target, (∃ value : Fin (bound + 1), value.val = target) →
    ∃ value, solve target = some value

private def records (bound : Nat) :
    { solve : Nat → Option (Fin (bound + 1)) // Contract bound solve } := by
  lynth

#guard ((records 3).val 2).map Fin.val == some 2
#guard ((records 3).val 4).isNone
#guard ((records 0).val 0).isSome
#guard ((records 0).val 1).isNone

private def classification (bound : Nat) :
    { solve : Nat → Option (Fin (bound + 1)) // ∀ target,
      (∃ value, solve target = some value ∧ value.val = target) ∨
        (solve target = none ∧ ¬∃ value : Fin (bound + 1), value.val = target) } := by
  lynth

#guard ((classification 4).val 3).map Fin.val == some 3
#guard ((classification 4).val 5).isNone

private def reordered (bound : Nat) :
    { solve : Nat → Option (Fin (bound + 1)) // ∀ target,
      ((¬∃ value : Fin (bound + 1), value.val = target) ∧ solve target = none) ∨
        (∃ value, value.val = target ∧ solve target = some value) } := by
  lynth

#guard ((reordered 4).val 3).map Fin.val == some 3
#guard ((reordered 4).val 5).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Solver interface specifications must use the ordinary facade"
  for name in [``records, ``classification, ``reordered] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected solver interface axiom {axiomName}"

end MetaSolverInterfacesTest
