module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace OptionSpecificationsTest

private def scalar :
    { solve : Nat → Option (Fin 4) //
      ∀ target, match solve target with
        | some value => value.val = target
        | none => ¬∃ value : Fin 4, value.val = target } := by
  lynth

#guard (scalar.val 2).map Fin.val == some 2
#guard (scalar.val 5).isNone

private def dependent :
    { solve : (size target : Nat) → Option (Fin (size + 1)) //
      ∀ size target, match solve size target with
        | some value => value.val = target
        | none => ¬∃ value : Fin (size + 1), value.val = target } := by
  lynth

#guard (dependent.val 0 0).map Fin.val == some 0
#guard (dependent.val 2 2).map Fin.val == some 2
#guard (dependent.val 2 3).isNone

private def covered (size target : Nat) (values : Finset (Fin size)) : Prop :=
  (∀ row < size, (values.filter fun item => item.val = row).card = 1) ∧ values.card = target

private def sets :
    { solve : (size target : Nat) → Option (Finset (Fin size)) //
      ∀ size target, match solve size target with
        | some values => covered size target values
        | none => ¬∃ values : Finset (Fin size), covered size target values } := by
  lynth

#guard (sets.val 0 0).map Finset.card == some 0
#guard (sets.val 3 3).map Finset.card == some 3
#guard (sets.val 3 2).isNone

private def coveredLE (size target : Nat) (values : Finset (Fin (size + 1))) : Prop :=
  (∀ row ≤ size, (values.filter fun item => item.val = row).card = 1) ∧ values.card = target

private def setsLE :
    { solve : (size target : Nat) → Option (Finset (Fin (size + 1))) //
      ∀ size target, match solve size target with
        | some values => coveredLE size target values
        | none => ¬∃ values : Finset (Fin (size + 1)), coveredLE size target values } := by
  lynth

#guard (setsLE.val 0 1).map Finset.card == some 1
#guard (setsLE.val 2 3).map Finset.card == some 3
#guard (setsLE.val 2 2).isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Option specifications must use the ordinary facade"
  for name in [``scalar, ``dependent, ``sets, ``setsLE] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected option specification axiom {axiomName}"

end OptionSpecificationsTest
