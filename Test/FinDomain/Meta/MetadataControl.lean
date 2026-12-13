module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaMetadataControlTest

private def condition {size : Nat} (chosen : Fin size × Fin size → Bool) : Bool :=
  (List.finRange size).all fun a => (List.finRange size).all fun b =>
    (List.finRange size).all fun c =>
      chosen (a, b) && (chosen (a, c) || !chosen (b, c))

private def left (size : Nat) (operation : Bool → Bool → Bool) (fixed : Bool) :
    { result : Option (Fin size × Fin size → Bool) // match result with
      | some chosen => operation fixed (condition chosen) = true
      | none => ¬∃ chosen : Fin size × Fin size → Bool,
          operation fixed (condition chosen) = true } := by
  lynth

private def right (size : Nat) (operation : Bool → Bool → Bool) (fixed : Bool) :
    { result : Option (Fin size × Fin size → Bool) // match result with
      | some chosen => operation (condition chosen) fixed = true
      | none => ¬∃ chosen : Fin size × Fin size → Bool,
          operation (condition chosen) fixed = true } := by
  lynth

#guard (left 16 (fun _ _ => true) false).val.isSome
#guard (left 16 (fun _ _ => false) true).val.isNone
#guard (right 16 (fun _ _ => true) false).val.isSome
#guard (right 16 (fun _ _ => false) true).val.isNone

#guard match (left 2 Bool.and true).val with
  | some chosen => condition chosen
  | none => false
#guard match (left 2 Bool.xor true).val with
  | some chosen => !condition chosen
  | none => false
#guard match (right 2 Bool.and true).val with
  | some chosen => condition chosen
  | none => false
#guard match (right 2 Bool.xor true).val with
  | some chosen => !condition chosen
  | none => false

#guard (left 0 Bool.and true).val.isSome
#guard (right 0 Bool.xor true).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Metadata control specifications must use the ordinary facade"
  for name in [``left, ``right] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected metadata control solver axiom {axiomName}"

end MetaMetadataControlTest
