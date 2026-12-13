module

import Lynth
public meta import Lean.Util.CollectAxioms

namespace ScalarApplicationsTest

-- A divisor's width does not enlarge a quotient or remainder. These types
-- also cover zero-width dividends, whose only possible value is zero.
example (a : Std.Tactic.BVDecide.BVExpr 1)
    (b : Std.Tactic.BVDecide.BVExpr 64) : Std.Tactic.BVDecide.BVExpr 1 :=
  Lynth.Finite.BVWord.natBinary .div a b

example (a : Std.Tactic.BVDecide.BVExpr 0)
    (b : Std.Tactic.BVDecide.BVExpr 64) : Std.Tactic.BVDecide.BVExpr 0 :=
  Lynth.Finite.BVWord.natBinary .mod a b

private def naturalSolver (weights : Fin 5 → Nat) (target : Nat) :
    { choice : Fin 5 // weights choice + choice.val = target } ⊕'
    (∀ choice : Fin 5, ¬ weights choice + choice.val = target) := by
  lynth

#guard match naturalSolver (fun i => if i = 3 then 1024 else 0) 1027 with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match naturalSolver (fun _ => 0) 5 with
  | .inl _ => false
  | .inr _ => true

private def signedSolver (weights : Fin 4 → Int) (target : Int) :
    { choice : Fin 4 // weights choice - (choice.val : Int) = target } ⊕'
    (∀ choice : Fin 4, ¬ weights choice - (choice.val : Int) = target) := by
  lynth

#guard match signedSolver (fun i => if i = 2 then -1024 else 3) (-1026) with
  | .inl value => value.val = 2
  | .inr _ => false

#guard match signedSolver (fun _ => -1) 0 with
  | .inl _ => false
  | .inr _ => true

private def vectorSolver (width : Nat) (weights : Fin 3 → BitVec width) (target : Nat) :
    { choice : Fin 3 //
      (BitVec.ofNat width ((weights choice).toNat + choice.val)).toNat = target } ⊕'
    (∀ choice : Fin 3, ¬
      (BitVec.ofNat width ((weights choice).toNat + choice.val)).toNat = target) := by
  lynth

#guard match vectorSolver 8 (fun i => if i = 1 then 255 else 17) 0 with
  | .inl value => value.val = 1
  | .inr _ => false

#guard match vectorSolver 0 (fun _ => 0) 0 with
  | .inl _ => true
  | .inr _ => false

#guard match vectorSolver 0 (fun _ => 0) 1 with
  | .inl _ => false
  | .inr _ => true

private def nestedSolver (weights : Fin 3 → Fin 4 → Int) (target : Int) :
    { choice : Fin 3 × Fin 4 //
      weights choice.1 choice.2 + (weights choice.1 0 * 2) = target } ⊕'
    (∀ choice : Fin 3 × Fin 4, ¬
      weights choice.1 choice.2 + (weights choice.1 0 * 2) = target) := by
  lynth

#guard match nestedSolver (fun i j => (i.val : Int) - (j.val : Int) * 3) (-9) with
  | .inl value => value.val = (0, 3)
  | .inr _ => false

#guard match nestedSolver (fun _ _ => 0) 1 with
  | .inl _ => false
  | .inr _ => true

private def routedSolver (route : Fin 4 → Fin 3) (weights : Fin 3 → Nat) (target : Nat) :
    { choice : Fin 4 // weights (route choice) + (route choice).val = target } ⊕'
    (∀ choice : Fin 4, ¬ weights (route choice) + (route choice).val = target) := by
  lynth

#guard match routedSolver (fun i => if i = 3 then 2 else 0)
    (fun i => if i = 2 then 1024 else 0) 1026 with
  | .inl value => value.val = 3
  | .inr _ => false

#guard match routedSolver (fun _ => 0) (fun i => i.val) 1 with
  | .inl _ => false
  | .inr _ => true

private inductive MappedTag where
  | alpha | beta | gamma
  deriving DecidableEq

private def composedMetadataSolver (table : Fin 3 → MappedTag)
    (score : MappedTag → Nat) (target : Nat) :
    { key : Fin 3 // score (table key) = target } ⊕'
    (∀ key : Fin 3, ¬score (table key) = target) := by
  lynth

#guard match composedMetadataSolver (fun i => if i = 2 then .gamma else .alpha)
    (fun tag => match tag with | .alpha => 0 | .beta => 1 | .gamma => 7) 7 with
  | .inl key => key.val = 2
  | .inr _ => false

#guard match composedMetadataSolver (fun _ => .alpha)
    (fun tag => match tag with | .alpha => 0 | .beta => 1 | .gamma => 7) 7 with
  | .inl _ => false
  | .inr _ => true

private def runtimeSolver (size : Nat) (weights : Fin size → Nat) (target : Nat) :
    { choice : Fin size // weights choice = target } ⊕'
    (∀ choice : Fin size, ¬ weights choice = target) := by
  lynth

#guard match runtimeSolver 0 (Fin.elim0) 0 with
  | .inl _ => false
  | .inr _ => true

#guard match runtimeSolver 7 (fun i => 2 ^ i.val) 64 with
  | .inl value => value.val = 6
  | .inr _ => false

private structure Metadata where
  count : Nat
  balance : Int

private def projectedSolver (records : Fin 3 → Metadata) (target : Int) :
    { choice : Fin 3 //
      ((records choice).count : Int) + (records choice).balance = target } ⊕'
    (∀ choice : Fin 3, ¬
      ((records choice).count : Int) + (records choice).balance = target) := by
  lynth

#guard match projectedSolver (fun i => ⟨i.val, -(i.val : Int) * 2⟩) (-2) with
  | .inl value => value.val = 2
  | .inr _ => false

private def certifiedSolver :
    { solve : (Fin 4 → Int) → Int → Option (Fin 4) //
      ∀ weights target, match solve weights target with
        | some choice => weights choice - (choice.val : Int) = target
        | none => ¬∃ choice : Fin 4, weights choice - (choice.val : Int) = target } := by
  lynth

#guard (certifiedSolver.val (fun i => if i = 2 then -1024 else 3) (-1026)) == some 2
#guard (certifiedSolver.val (fun _ => -1) 0).isNone

-- Nest the primitive consumers: the outer remainder's divisor is itself a
-- quotient with a symbolic quotient as its numerator. Source operands must
-- retain their already translated words at each boundary.
private def divisionComposition (weights : Fin 4 → Int) (target : Int) :
    { choice : Fin 4 //
      weights choice + 4 % (((-1) / weights choice) / (choice.val : Int)) = target } ⊕'
    (∀ choice : Fin 4, ¬
      weights choice + 4 % (((-1) / weights choice) / (choice.val : Int)) = target) := by
  lynth

#guard match divisionComposition (fun i => if i = 0 then 0 else -3) 4 with
  | .inl value => value.val = 0
  | .inr _ => false

#guard match divisionComposition (fun _ => 0) 5 with
  | .inl _ => false
  | .inr _ => true

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Scalar applications must use the ordinary facade"
  for name in [``naturalSolver, ``signedSolver, ``vectorSolver, ``nestedSolver,
      ``routedSolver, ``runtimeSolver, ``projectedSolver, ``certifiedSolver,
      ``divisionComposition, ``composedMetadataSolver] do
    for axiomName in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected scalar application axiom {axiomName}"

end ScalarApplicationsTest
