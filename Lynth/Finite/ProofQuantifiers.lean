module

public import Lynth.Finite.Reflection
public import Lynth.Finite.BVWord

/-! Proof-valued quantifiers introduce guards, rather than additional data
inputs. Proof irrelevance makes the chosen proof immaterial to the value. -/

namespace Lynth.Finite.Reflection

@[expose] public def decidableOf (value : Bool) (h : value = true ↔ p) : Decidable p :=
  if hv : value = true then .isTrue (h.mp hv) else .isFalse (fun hp => hv (h.mpr hp))

public theorem existsProof (p : Prop) [Decidable p] (q : p → Prop) (value : p → Bool)
    (h : ∀ proof, value proof = true ↔ q proof) :
    (dite p value (fun _ => false) = true) ↔ ∃ proof, q proof := by
  by_cases hp : p
  · rw [dite_eq_left hp]
    constructor
    · intro hv
      exact ⟨hp, (h hp).mp hv⟩
    · rintro ⟨proof, hq⟩
      exact (h proof).mpr hq
  · rw [dite_eq_right hp]
    constructor
    · intro hv
      exact Bool.noConfusion hv
    · rintro ⟨proof, _⟩
      exact False.elim (hp proof)

public theorem forallProof (p : Prop) [Decidable p] (q : p → Prop) (value : p → Bool)
    (h : ∀ proof, value proof = true ↔ q proof) :
    (dite p value (fun _ => true) = true) ↔ ∀ proof, q proof := by
  by_cases hp : p
  · rw [dite_eq_left hp]
    constructor
    · intro hv proof
      exact (h proof).mp hv
    · intro hq
      exact (h hp).mpr (hq hp)
  · rw [dite_eq_right hp]
    constructor
    · intro _ proof
      exact False.elim (hp proof)
    · intro _
      rfl

end Lynth.Finite.Reflection

namespace Lynth.Finite.BVWord

open Std.Tactic.BVDecide

public theorem eval_dependentSelect (assign : BVExpr.Assignment)
    (condition yes no : BVExpr 1) (p : Prop) [Decidable p]
    (value : Bool) (onTrue : p → Bool) (onFalse : ¬p → Bool)
    (hc : condition.eval assign = BitVec.ofBool value)
    (hvalid : value = true ↔ p)
    (hy : ∀ h, yes.eval assign = BitVec.ofBool (onTrue h))
    (hn : ∀ h, no.eval assign = BitVec.ofBool (onFalse h)) :
    (select condition yes no).eval assign = BitVec.ofBool (dite p onTrue onFalse) := by
  rw [eval_select, hc]
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  cases hvalue : value with
  | false =>
    have hp : ¬p := fun hp => Bool.noConfusion (hvalue.symm.trans (hvalid.mpr hp))
    rw [Bool.cond_false, dite_eq_right hp]
    exact hn hp
  | true =>
    have hp : p := hvalid.mp hvalue
    rw [Bool.cond_true, dite_eq_left hp]
    exact hy hp

end Lynth.Finite.BVWord
