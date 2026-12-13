module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaReachabilityTest

private abbrev Graph (size : Nat) := Fin size × Fin size → Bool

private def cardinality {size : Nat} (edges : Graph size) : Nat :=
  ((List.finRange size).flatMap fun a =>
    (List.finRange size).filter fun b => edges (a, b)).length

private def path (size budget : Nat) (allowed : Graph size) (start finish : Fin size) :
    { result : Option (Graph size) // match result with
      | some edges => cardinality edges ≤ budget ∧
          (∀ a b, edges (a, b) = true → allowed (a, b) = true) ∧
          Relation.ReflTransGen (fun a b => edges (a, b) = true) start finish
      | none => ¬∃ edges : Graph size, cardinality edges ≤ budget ∧
          (∀ a b, edges (a, b) = true → allowed (a, b) = true) ∧
          Relation.ReflTransGen (fun a b => edges (a, b) = true) start finish } := by
  lynth

private def chain {size : Nat} (pair : Fin size × Fin size) : Bool :=
  pair.1.val + 1 == pair.2.val

#guard match (path 3 2 chain 0 2).val with
  | some edges => edges (0, 1) && edges (1, 2) && cardinality edges ≤ 2
  | none => false

#guard (path 3 1 chain 0 2).val.isNone
#guard (path 3 2 chain 2 0).val.isNone
#guard (path 1 0 (fun _ => false) 0 0).val.isSome

private def cycle (size budget : Nat) (allowed : Graph size) (start : Fin size) :
    { result : Option (Graph size) // match result with
      | some edges => cardinality edges ≤ budget ∧
          (∀ pair, edges pair = true → allowed pair = true) ∧
          Relation.TransGen (fun a b => edges (a, b) = true) start start
      | none => ¬∃ edges : Graph size, cardinality edges ≤ budget ∧
          (∀ pair, edges pair = true → allowed pair = true) ∧
          Relation.TransGen (fun a b => edges (a, b) = true) start start } := by
  lynth

#guard (cycle 1 0 (fun _ => true) 0).val.isNone
#guard (cycle 1 1 (fun _ => true) 0).val.isSome
#guard (cycle 3 3 (fun pair => pair.1.val + 1 == pair.2.val ||
    (pair.1.val == 2 && pair.2.val == 0)) 0).val.isSome
#guard (cycle 3 2 chain 0).val.isNone

private def catalog (support : List Int) (target : Nat) :
    { result : Option ({ value : Int // value ∈ support } → Bool) // match result with
      | some chosen => { value | chosen value = true }.ncard = target ∧
          (∀ a b, chosen a = true → chosen b = true →
            Relation.ReflTransGen (fun x y => chosen x = true ∧ chosen y = true ∧
              (x.val + 1 = y.val ∨ y.val + 1 = x.val)) a b)
      | none => ¬∃ chosen : { value : Int // value ∈ support } → Bool,
          { value | chosen value = true }.ncard = target ∧
          (∀ a b, chosen a = true → chosen b = true →
            Relation.ReflTransGen (fun x y => chosen x = true ∧ chosen y = true ∧
              (x.val + 1 = y.val ∨ y.val + 1 = x.val)) a b) } := by
  lynth

#guard match (catalog [-2, -2, -1] 2).val with
  | some chosen => chosen ⟨-2, by decide⟩ && chosen ⟨-1, by decide⟩
  | none => false

#guard (catalog [-2, 0] 2).val.isNone
#guard (catalog [-2, 0] 1).val.isSome
#guard (catalog [] 0).val.isSome
#guard (catalog [] 1).val.isNone

-- Metadata closure also runs through a materialized table, rather than
-- repeatedly evaluating a nested chain of function closures.
private def table (size : Nat) (edges : Graph size) :
    { result : Option (Graph size) // match result with
      | some result => ∀ a b,
          result (a, b) = true ↔ Relation.ReflTransGen (fun x y => edges (x, y) = true) a b
      | none => ¬∃ result : Graph size, ∀ a b,
          result (a, b) = true ↔ Relation.ReflTransGen (fun x y => edges (x, y) = true) a b } := by
  lynth

#guard match (table 3 chain).val with
  | some result => result (0, 2) && !result (2, 0)
  | none => false
#guard match (table 1 (fun _ => false)).val with
  | some result => result (0, 0)
  | none => false
#guard (table 0 (fun _ => false)).val.isSome

-- Synthesized endpoints retain the general application path as well.
private def endpoints (size : Nat) (edges : Graph size) :
    { result : Option (Fin size × Fin size) // match result with
      | some pair => pair.1.val < pair.2.val ∧
          Relation.ReflTransGen (fun a b => edges (a, b) = true) pair.1 pair.2
      | none => ¬∃ pair : Fin size × Fin size, pair.1.val < pair.2.val ∧
          Relation.ReflTransGen (fun a b => edges (a, b) = true) pair.1 pair.2 } := by
  lynth

#guard (endpoints 3 chain).val.isSome
#guard (endpoints 3 (fun _ => false)).val.isNone
#guard (endpoints 0 (fun _ => false)).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Reachability specifications must use the ordinary facade"
  for name in [``path, ``cycle, ``catalog, ``table, ``endpoints] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected reachability solver axiom {axiomName}"

end MetaReachabilityTest
