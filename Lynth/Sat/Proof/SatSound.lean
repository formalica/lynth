module

import all Lynth.Sat.Proof.DriverSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: SatSound. -/

namespace Lynth.Sat

private def satSound_dedupStep (st : Std.HashSet Lit × Clause) (l : Lit) : Std.HashSet Lit × Clause :=
  if !st.1.contains l then (st.1.insert l, l :: st.2) else st

private theorem satSound_dedupClause_eq (cl : Clause) :
    Cdcl.dedupClause cl =
      if cl.length ≤ 8 then cl.eraseDups
      else (cl.foldl satSound_dedupStep (∅, [])).2.reverse := by
  unfold Cdcl.dedupClause
  split
  · rfl
  · have hf : (fun l (st : Std.HashSet Lit × Clause) =>
        if !st.1.contains l then
          (pure (ForInStep.yield (st.1.insert l, l :: st.2)) : Id _)
        else pure (ForInStep.yield st)) =
        (fun l st => (pure (ForInStep.yield (satSound_dedupStep st l)) : Id _)) := by
      funext l st
      simp only [satSound_dedupStep]
      split <;> rfl
    simp only [hf, List.forIn_pure_yield_eq_foldl]
    rfl

private theorem dedupClause_subset (cl : Clause) :
    ∀ l ∈ Cdcl.dedupClause cl, l ∈ cl := by
  rw [satSound_dedupClause_eq]
  split
  · intro l hl
    exact List.mem_eraseDups.mp hl
  · have hout : ∀ l ∈ (cl.foldl satSound_dedupStep (∅, [])).2, l ∈ cl := by
      apply List.foldlRecOn (motive := fun (st : Std.HashSet Lit × Clause) =>
        ∀ l ∈ st.2, l ∈ cl) cl satSound_dedupStep
      · simp
      · intro st hst l hl
        unfold satSound_dedupStep
        split
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hl
          · exact hst x hx
        · exact hst
    intro l hl
    exact hout l (List.mem_reverse.mp hl)

private theorem checkSat_of_dedup (cnf : CNF) (a : Assignment)
    (h : checkSat (cnf.map Cdcl.dedupClause) a = true) :
    checkSat cnf a = true := by
  simp only [checkSat, List.all_eq_true] at h ⊢
  intro cl hcl
  have hh := h (Cdcl.dedupClause cl) (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp hh
  exact List.any_eq_true.mpr ⟨l, dedupClause_subset cl l hl, hv⟩

/-- SAT soundness, independently of either admitted theorem. -/
theorem cdcl_sat_sound_independent (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) (m : Assignment)
    (h : (Cdcl.cdclSolve cnf fuel restartBase branch).result = some (.sat m)) :
    checkSat cnf m = true := by
  apply checkSat_of_dedup cnf m
  unfold Cdcl.cdclSolve at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i s hs
    split at h
    · rename_i m' hm'
      split at h
      · rename_i hg
        have he : m' = m := by injection h with he; injection he
        exact he ▸ hg
      · simp at h
    · rename_i hnot
      exact False.elim (hnot m h)

end Lynth.Sat
