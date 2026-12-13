module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Relation
import Lean.Elab.Tactic.Omega

/-! Permutation orbits are closures of forward and backward applications.
This bridge eliminates the unbounded integer exponent in `SameCycle`. -/

namespace Lynth.Finite.PermutationClosure

public theorem sameCycle {α : Type} (permutation : Equiv.Perm α) (a b : α) :
    permutation.SameCycle a b ↔
      Relation.ReflTransGen (fun x y => permutation x = y ∨ permutation y = x) a b := by
  constructor
  · rintro ⟨exponent, rfl⟩
    induction exponent using Int.induction_on with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen _ a a)
    | succ n ih =>
        apply ih.tail
        left
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
    | pred n ih =>
        apply ih.tail
        right
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        omega
  · intro path
    induction path with
    | refl => exact Equiv.Perm.SameCycle.refl permutation _
    | tail _ edge ih =>
        rcases edge with forward | backward
        · rw [← forward]
          exact ih.apply_right
        · apply Equiv.Perm.SameCycle.of_apply_right
          rwa [backward]

end Lynth.Finite.PermutationClosure
