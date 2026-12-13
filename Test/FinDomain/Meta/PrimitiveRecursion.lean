module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace MetaPrimitiveRecursionTest

private def total {count : Nat} (chosen : Fin (count + 1) → Bool) : Nat :=
  Nat.rec 0 (fun i value => value + if chosen (Fin.ofNat (count + 1) i) then i + 1 else 0)
    count

private def naturals (count target : Nat) :
    { result : Option (Fin (count + 1) → Bool) // match result with
      | some chosen => total chosen = target
      | none => ¬∃ chosen : Fin (count + 1) → Bool, total chosen = target } := by
  lynth

#guard match (naturals 3 4).val with
  | some chosen => chosen 0 && !chosen 1 && chosen 2
  | none => false
#guard (naturals 3 7).val.isNone
#guard (naturals 0 0).val.isSome
#guard (naturals 0 1).val.isNone

private def signedValue {count : Nat} (weights : Nat → Int)
    (chosen : Fin (count + 1) → Bool) : Int :=
  Nat.rec 0 (fun i value =>
    if chosen (Fin.ofNat (count + 1) i) then value + weights i else -value) count

private def signed (count : Nat) (weights : Nat → Int) (target : Int) :
    { result : Option (Fin (count + 1) → Bool) // match result with
      | some chosen => signedValue weights chosen = target
      | none => ¬∃ chosen : Fin (count + 1) → Bool, signedValue weights chosen = target } := by
  lynth

#guard match (signed 3 (fun i => if i = 0 then -2 else 3) (-3)).val with
  | some chosen => signedValue (fun i => if i = 0 then -2 else 3) chosen == -3
  | none => false
#guard (signed 3 (fun _ => -2) 1).val.isNone
#guard (signed 0 (fun _ => 5) 0).val.isSome

private def words (count width : Nat) (initial : BitVec width)
    (weights : Nat → BitVec width) (target : BitVec width) :
    { result : Option Bool // match result with
      | some chosen => Nat.rec (if chosen then initial else 0)
          (fun i value => value + weights i) count = target
      | none => ¬∃ chosen : Bool, Nat.rec (if chosen then initial else 0)
          (fun i value => value + weights i) count = target } := by
  lynth

#guard (words 2 2 1 (fun _ => 2) 1).val == some true
#guard (words 2 2 1 (fun _ => 2) 0).val == some false
#guard (words 2 2 1 (fun _ => 2) 2).val.isNone
#guard (words 3 0 0 (fun _ => 0) 0).val.isSome

private def accumulate {count : Nat} (chosen : Fin (count + 1) → Bool) : Nat × Bool :=
  Nat.rec (0, false) (fun i state =>
    (state.1 + if chosen (Fin.ofNat (count + 1) i) then i + 1 else 0,
      Bool.xor state.2 (chosen (Fin.ofNat (count + 1) i)))) count

private def records (count target : Nat) (parity : Bool) :
    { result : Option (Fin (count + 1) → Bool) // match result with
      | some chosen => (accumulate chosen).1 = target ∧ (accumulate chosen).2 = parity
      | none => ¬∃ chosen : Fin (count + 1) → Bool,
          (accumulate chosen).1 = target ∧ (accumulate chosen).2 = parity } := by
  lynth

#guard (records 3 4 false).val.isSome
#guard (records 3 4 true).val.isNone
#guard (records 0 0 false).val.isSome
#guard (records 0 0 true).val.isNone

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Primitive recursion specifications must use the ordinary facade"
  for name in [``naturals, ``signed, ``words, ``records] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected primitive recursion solver axiom {axiomName}"

end MetaPrimitiveRecursionTest
