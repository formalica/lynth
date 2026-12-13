module

public import Lynth.Finite.Contract

/-! A complete logical classification of a compiled solver's returned result.
Specification proof assembly can combine this theorem with the existing
soundness, completeness, and absence contracts in any proposition structure. -/

namespace Lynth.Finite

public theorem Compiled.solve_elim {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) :
    (c.solve fuel restart i).elim (¬∃ out, P i out) (P i) := by
  cases h : c.solve fuel restart i with
  | some out => exact c.solve_sound fuel restart i out h
  | none => exact (c.solve_none_iff fuel restart i).mp h

public theorem Compiled.solve_spec {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (c : Compiled I O P)
    (fuel restart : Nat) (i : I) :
    (∃ out, c.solve fuel restart i = some out ∧ P i out) ∨
      (c.solve fuel restart i = none ∧ ¬∃ out, P i out) := by
  cases h : c.solve fuel restart i with
  | some out => exact .inl ⟨out, rfl, c.solve_sound fuel restart i out h⟩
  | none => exact .inr ⟨rfl, (c.solve_none_iff fuel restart i).mp h⟩

end Lynth.Finite
