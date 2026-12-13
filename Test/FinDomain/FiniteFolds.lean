module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace FiniteFoldsTest

private def toggle {width : Nat} (actions : List (Fin (width + 1))) :
    Fin (width + 1) → Bool :=
  actions.foldl (fun state action i => if i = action then !state i else state i) (fun _ => false)

private def toggleSolver (width count : Nat) (target : Fin (width + 1) → Bool) :
    { actions : Fin count → Fin (width + 1) // toggle (List.ofFn actions) = target } ⊕'
    (∀ actions : Fin count → Fin (width + 1), ¬(toggle (List.ofFn actions) = target)) := by
  lynth

#guard match toggleSolver 1 1 (fun i => i.val == 0) with
  | .inl actions => (actions.val 0).val = 0
  | .inr _ => false

#guard match toggleSolver 1 1 (fun _ => true) with
  | .inl _ => false
  | .inr _ => true

#guard match toggleSolver 1 2 (fun _ => true) with
  | .inl actions => (List.finRange 2).all (toggle (List.ofFn actions.val))
  | .inr _ => false

#guard match toggleSolver 3 0 (fun _ => false) with
  | .inl _ => true
  | .inr _ => false

#guard match toggleSolver 3 0 (fun i => i.val == 1) with
  | .inl _ => false
  | .inr _ => true

private structure Registers (bound : Nat) where
  enabled : Bool
  counter : Fin (bound + 1)

private def registers {bound : Nat} (actions : List (Fin (bound + 1))) : Registers bound :=
  actions.foldl (fun state action =>
    { enabled := state.enabled ^^ (action.val % 2 == 1)
      counter := ⟨(state.counter.val + action.val) % (bound + 1), Nat.mod_lt _ (by omega)⟩ })
    { enabled := false, counter := 0 }

private def registerSolver (bound count target : Nat) (enabled : Bool) :
    { actions : Fin count → Fin (bound + 1) //
      (registers (List.ofFn actions)).counter.val = target ∧
        (registers (List.ofFn actions)).enabled = enabled } ⊕'
    (∀ actions : Fin count → Fin (bound + 1),
      ¬((registers (List.ofFn actions)).counter.val = target ∧
        (registers (List.ofFn actions)).enabled = enabled)) := by
  lynth

#guard match registerSolver 3 2 3 true with
  | .inl actions => (registers (List.ofFn actions.val)).counter.val = 3 ∧
      (registers (List.ofFn actions.val)).enabled
  | .inr _ => false

#guard match registerSolver 3 2 3 false with
  | .inl _ => false
  | .inr _ => true

#guard match registerSolver 3 0 0 false with
  | .inl _ => true
  | .inr _ => false

#guard match registerSolver 3 0 0 true with
  | .inl _ => false
  | .inr _ => true

private def bitWord (width : Nat) (values : List Bool) : BitVec width :=
  values.foldl (fun accumulator value =>
    BitVec.ofNat width (accumulator.toNat * 2 + value.toNat)) 0

private def bitWordSolver (width count target : Nat) :
    { values : Fin count → Bool // (bitWord width (List.ofFn values)).toNat = target } ⊕'
    (∀ values : Fin count → Bool, ¬((bitWord width (List.ofFn values)).toNat = target)) := by
  lynth

#guard match bitWordSolver 3 5 6 with
  | .inl values => (bitWord 3 (List.ofFn values.val)).toNat = 6
  | .inr _ => false

#guard match bitWordSolver 3 5 8 with
  | .inl _ => false
  | .inr _ => true

#guard match bitWordSolver 0 5 0 with
  | .inl _ => true
  | .inr _ => false

#guard match bitWordSolver 3 0 1 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Finite folds must use the ordinary facade"
  for name in [``toggleSolver, ``registerSolver, ``bitWordSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected finite fold axiom {axiomName}"

end FiniteFoldsTest
