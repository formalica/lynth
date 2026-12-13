module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaSequenceCompositionTest

private def endpoints (size capacity : Nat) (start finish : Int) :
    { result : Option (List (Fin size)) // match result with
      | some values => values.length ≤ capacity ∧
          (values.map (fun x => (x.val : Int) * 7 - 11)).head? = some start ∧
          (values.map (fun x => (x.val : Int) * 7 - 11)).getLast? = some finish ∧
          ∀ edge ∈ values.zip values.tail, edge.1.val + 1 = edge.2.val
      | none => ¬∃ values : List (Fin size), values.length ≤ capacity ∧
          (values.map (fun x => (x.val : Int) * 7 - 11)).head? = some start ∧
          (values.map (fun x => (x.val : Int) * 7 - 11)).getLast? = some finish ∧
          ∀ edge ∈ values.zip values.tail, edge.1.val + 1 = edge.2.val } := by
  lynth

#guard (endpoints 3 3 (-11) 3).val.isSome
#guard (endpoints 3 2 (-11) 3).val.isNone
#guard (endpoints 3 3 3 (-11)).val.isNone
#guard (endpoints 1 2 (-11) (-11)).val.isSome
#guard (endpoints 0 3 (-11) (-11)).val.isNone
#guard (endpoints 3 0 (-11) (-11)).val.isNone

private def slices (size capacity cut first rest : Nat) :
    { result : Option (List (Fin size)) // match result with
      | some values => values.length ≤ capacity ∧
          ((values.filter (fun x => x.val % 2 == 0)).take cut |>.map Fin.val).sum = first ∧
          ((values.filter (fun x => x.val % 2 == 0)).drop cut |>.map Fin.val).sum = rest
      | none => ¬∃ values : List (Fin size), values.length ≤ capacity ∧
          ((values.filter (fun x => x.val % 2 == 0)).take cut |>.map Fin.val).sum = first ∧
          ((values.filter (fun x => x.val % 2 == 0)).drop cut |>.map Fin.val).sum = rest } := by
  lynth

#guard (slices 3 2 1 2 2).val.isSome
#guard (slices 3 1 1 2 2).val.isNone
#guard (slices 3 2 0 0 4).val.isSome
#guard (slices 3 2 5 4 0).val.isSome
#guard (slices 0 3 2 0 0).val == some []
#guard (slices 0 3 2 1 0).val.isNone

private def indexed (width size capacity ordinal : Nat) (target : BitVec width) :
    { result : Option (List (Fin size)) // match result with
      | some values => values.length ≤ capacity ∧
          (values.map (fun x => BitVec.ofNat width (x.val + 5)))[ordinal]? = some target
      | none => ¬∃ values : List (Fin size), values.length ≤ capacity ∧
          (values.map (fun x => BitVec.ofNat width (x.val + 5)))[ordinal]? = some target } := by
  lynth

#guard (indexed 4 3 2 1 7).val.isSome
#guard (indexed 4 3 1 1 7).val.isNone
#guard (indexed 4 3 2 0 8).val.isNone
#guard (indexed 0 1 1 0 0).val.isSome
#guard (indexed 0 0 1 0 0).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Sequence specifications must use the ordinary facade"
  for name in [``endpoints, ``slices, ``indexed] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected sequence solver axiom {axiomName}"

end MetaSequenceCompositionTest
