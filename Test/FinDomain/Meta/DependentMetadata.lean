module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaDependentMetadataTest

private def flags (size ordinal : Nat) (target : Bool) :
    { result : Option (Fin size → Bool) // match result with
      | some values => (if h : ordinal < size then values ⟨ordinal, h⟩ else false) = target
      | none => ¬∃ values : Fin size → Bool,
          (if h : ordinal < size then values ⟨ordinal, h⟩ else false) = target } := by
  lynth

#guard (flags 3 1 true).val.isSome
#guard (flags 3 3 true).val.isNone
#guard (flags 3 3 false).val.isSome
#guard (flags 0 0 false).val.isSome
#guard (flags 0 0 true).val.isNone

private def numbers (size bound ordinal target : Nat) :
    { result : Option (Fin size → Fin bound) // match result with
      | some values => (if h : ordinal < size then (values ⟨ordinal, h⟩).val else 0) = target
      | none => ¬∃ values : Fin size → Fin bound,
          (if h : ordinal < size then (values ⟨ordinal, h⟩).val else 0) = target } := by
  lynth

#guard (numbers 2 3 1 2).val.isSome
#guard (numbers 2 3 1 3).val.isNone
#guard (numbers 2 3 2 0).val.isSome
#guard (numbers 2 3 2 1).val.isNone
#guard (numbers 0 0 0 0).val.isSome
#guard (numbers 1 0 0 0).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Dependent metadata specifications must use the ordinary facade"
  for name in [``flags, ``numbers] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected dependent metadata solver axiom {axiomName}"

end MetaDependentMetadataTest
