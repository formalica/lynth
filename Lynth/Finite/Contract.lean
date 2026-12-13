module

public import Lynth.Sat.Verified

/-!
The proof interface between a finite compiler and the SAT backend. Output
types may depend on the input and may be empty. Decoding takes the model's
satisfaction proof, so refinements need no arbitrary default inhabitant.
-/

namespace Lynth.Finite

open Lynth.Sat

/-- A certified, parameterized compilation of a Lean relation to CNF. -/
public structure Compiled (I : Type) (O : I → Type)
    (P : (i : I) → O i → Prop) where
  encode : I → CNF
  decode : (i : I) → (m : Assignment) →
    checkSat (encode i) m = true → { out : O i // P i out }
  complete : ∀ i out, P i out → ∃ m, checkSat (encode i) m = true

/-- A solver result with a certificate in both branches. The initial fuel
controls the existing total solver's schedule, not the meaning of UNSAT. -/
@[expose] public def Compiled.answer {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) :
    { out : O i // P i out } ⊕' (∀ out : O i, ¬P i out) := by
  cases h : solveTotal (c.encode i) fuel restart (∅ : Std.HashSet Nat) with
  | sat m =>
    exact .inl (c.decode i m (solveTotal_sound _ _ _ _ m h))
  | unsat =>
    apply PSum.inr
    intro out hout
    obtain ⟨m, hm⟩ := c.complete i out hout
    have hf := solveTotal_complete (c.encode i) fuel restart
      (∅ : Std.HashSet Nat) m h
    rw [hm] at hf
    exact Bool.noConfusion hf

/-- Erase certificates from a compiled solver's returned data. -/
@[expose] public def Compiled.solve {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) : Option (O i) :=
  match c.answer fuel restart i with
  | .inl out => some out.val
  | .inr _ => none

public theorem Compiled.solve_sound {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) (out : O i)
    (h : c.solve fuel restart i = some out) : P i out := by
  unfold Compiled.solve at h
  cases ha : c.answer fuel restart i with
  | inl value =>
    rw [ha] at h
    exact Option.some.inj h ▸ value.property
  | inr _ =>
    rw [ha] at h
    contradiction

public theorem Compiled.solve_none_iff {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) :
    c.solve fuel restart i = none ↔ ¬∃ out : O i, P i out := by
  unfold Compiled.solve
  cases c.answer fuel restart i with
  | inl value =>
    constructor
    · intro h
      contradiction
    · intro h
      exact False.elim (h ⟨value.val, value.property⟩)
  | inr impossible =>
    constructor
    · intro _ h
      obtain ⟨out, hout⟩ := h
      exact impossible out hout
    · intro _
      rfl

public theorem Compiled.solve_complete {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) (h : ∃ out : O i, P i out) :
    ∃ out : O i, c.solve fuel restart i = some out := by
  cases hs : c.solve fuel restart i with
  | some out => exact ⟨out, rfl⟩
  | none => exact False.elim ((c.solve_none_iff fuel restart i).mp hs h)

public theorem Compiled.solve_cases {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) :
    match c.solve fuel restart i with
    | some out => P i out
    | none => ¬∃ out : O i, P i out := by
  cases h : c.solve fuel restart i with
  | some out => exact c.solve_sound fuel restart i out h
  | none => exact (c.solve_none_iff fuel restart i).mp h

end Lynth.Finite
