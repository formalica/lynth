module

public import Lynth.Finite.Contract
import all Lynth.Sat.Verified

namespace Lynth.Finite

open Lynth.Sat

/-- A small view of a reported result, for kernel certification of closed
refutations. An inconclusive solver result never passes this check. -/
@[expose] public def reportedUnsat (cnf : CNF) (fuel restart : Nat) : Bool :=
  match (Cdcl.cdclSolve cnf fuel restart (∅ : Std.HashSet Nat)).result with
  | some .unsat => true
  | _ => false

public theorem reportedUnsat_sound (cnf : CNF) (fuel restart : Nat)
    (h : reportedUnsat cnf fuel restart = true) (m : Assignment) : checkSat cnf m = false := by
  cases he : (Cdcl.cdclSolve cnf fuel restart (∅ : Std.HashSet Nat)).result with
  | none => simp only [reportedUnsat, he, Bool.false_eq_true] at h
  | some result =>
    cases result with
    | sat model => simp only [reportedUnsat, he, Bool.false_eq_true] at h
    | unsat => exact cdcl_complete cnf fuel restart (∅ : Std.HashSet Nat) he m

public theorem Compiled.refute_of_reported {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P) (i : I)
    (cnf : CNF) (fuel restart : Nat) (he : c.encode i = cnf)
    (h : reportedUnsat cnf fuel restart = true) : ∀ out, ¬P i out := by
  intro out hp
  obtain ⟨m, hm⟩ := c.complete i out hp
  rw [he] at hm
  have hf := reportedUnsat_sound cnf fuel restart h m
  rw [hm] at hf
  contradiction

public theorem forall_of_no_counterexample {α : Type} (P : α → Prop)
    (h : ∀ x, ¬¬P x) : ∀ x, P x := fun x => Classical.byContradiction (h x)

end Lynth.Finite
