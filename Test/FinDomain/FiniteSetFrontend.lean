module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace FiniteSetFrontendTest

private def cardinality (size target : Nat) :
    { values : Finset (Fin size) // values.card = target } ⊕'
    (∀ values : Finset (Fin size), ¬values.card = target) := by
  lynth

#guard match cardinality 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match cardinality 4 3 with
  | .inl values => values.val.card = 3
  | .inr _ => false

#guard match cardinality 4 5 with
  | .inl _ => false
  | .inr _ => true

private def composed (target : Nat) :
    { values : Finset (Fin 4) //
      (values ∪ {0}) \ {3} = {0, 2} ∧ values.card = target } ⊕'
    (∀ values : Finset (Fin 4), ¬
      ((values ∪ {0}) \ {3} = {0, 2} ∧ values.card = target)) := by
  lynth

#guard match composed 2 with
  | .inl values => (values.val ∪ {0}) \ {3} = {0, 2} ∧ values.val.card = 2
  | .inr _ => false

#guard match composed 4 with
  | .inl _ => false
  | .inr _ => true

private def member (allowed : Finset (Fin 6)) :
    { value : Fin 6 // value ∈ allowed } ⊕'
    (∀ value : Fin 6, value ∉ allowed) := by
  lynth

#guard match member {1, 4} with
  | .inl value => value.val ∈ ({1, 4} : Finset (Fin 6))
  | .inr _ => false

#guard match member ∅ with
  | .inl _ => false
  | .inr _ => true

private def imageCardinality (target : Nat) :
    { values : Finset (Fin 4) // (values.image fun item => item + 1).card = target } ⊕'
    (∀ values : Finset (Fin 4), ¬(values.image fun item => item + 1).card = target) := by
  lynth

#guard match imageCardinality 3 with
  | .inl values => (values.val.image fun item => item + 1).card = 3
  | .inr _ => false

#guard match imageCardinality 5 with
  | .inl _ => false
  | .inr _ => true

private def runtimeImage (size target : Nat) :
    { values : Finset (Fin size) // (values.image Fin.rev).card = target } ⊕'
    (∀ values : Finset (Fin size), ¬(values.image Fin.rev).card = target) := by
  lynth

#guard match runtimeImage 0 0 with
  | .inl _ => true
  | .inr _ => false

#guard match runtimeImage 4 3 with
  | .inl values => (values.val.image Fin.rev).card = 3
  | .inr _ => false

#guard match runtimeImage 4 5 with
  | .inl _ => false
  | .inr _ => true

private def conditional (target : Nat) :
    { value : Bool × Finset (Fin 3) //
      value.1 = false ∧ (if value.1 then value.2 else ∅).card = target } ⊕'
    (∀ value : Bool × Finset (Fin 3), ¬
      (value.1 = false ∧ (if value.1 then value.2 else ∅).card = target)) := by
  lynth

#guard match conditional 0 with
  | .inl _ => true
  | .inr _ => false

#guard match conditional 1 with
  | .inl _ => false
  | .inr _ => true

private def filtered (target : Nat) :
    { values : Finset (Fin 4) //
      ((values.filter fun item => item.val % 2 = 0) ∩ {0, 1, 2}).card = target } ⊕'
    (∀ values : Finset (Fin 4), ¬
      ((values.filter fun item => item.val % 2 = 0) ∩ {0, 1, 2}).card = target) := by
  lynth

#guard match filtered 2 with
  | .inl values => ((values.val.filter fun item => item.val % 2 = 0) ∩ {0, 1, 2}).card = 2
  | .inr _ => false

#guard match filtered 3 with
  | .inl _ => false
  | .inr _ => true

private def coordinateRows (coordinates : List (Nat × Nat)) :
    { values : Finset { point : Nat × Nat // point ∈ coordinates } //
      ∀ row ∈ coordinates, (values.filter fun point => point.val.1 = row.1).card = 1 } ⊕'
    (∀ values : Finset { point : Nat × Nat // point ∈ coordinates }, ¬
      (∀ row ∈ coordinates, (values.filter fun point => point.val.1 = row.1).card = 1)) := by
  lynth

#guard match coordinateRows [] with
  | .inl values => values.val.card = 0
  | .inr _ => false

#guard match coordinateRows [(0, 0), (0, 0)] with
  | .inl values => values.val.card = 1
  | .inr _ => false

#guard match coordinateRows ((List.range 32).map fun i => (i, i)) with
  | .inl values => values.val.card = 32
  | .inr _ => false

private def closedCoordinates : List (Nat × Nat) := (List.range 32).map fun i => (i, i)

private def closedRows :
    { values : Finset { point : Nat × Nat // point ∈ closedCoordinates } //
      ∀ row ∈ closedCoordinates, (values.filter fun point => point.val.1 = row.1).card = 1 } ⊕'
    (∀ values : Finset { point : Nat × Nat // point ∈ closedCoordinates }, ¬
      (∀ row ∈ closedCoordinates, (values.filter fun point => point.val.1 = row.1).card = 1)) := by
  lynth

#guard match closedRows with
  | .inl values => values.val.card = 32
  | .inr _ => false

private def repeatedIndex := Lynth.Finite.Index.ofList [2, 2, 4]

#guard ((Lynth.Finite.Codec.finset repeatedIndex).decode (fun _ => true)).map Finset.card == some 2

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Finite-set compilation must use the ordinary facade"
  for name in [``cardinality, ``composed, ``member, ``imageCardinality, ``runtimeImage,
      ``conditional, ``filtered, ``coordinateRows, ``closedRows] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected finite-set compiler axiom {axiomName}"

end FiniteSetFrontendTest
