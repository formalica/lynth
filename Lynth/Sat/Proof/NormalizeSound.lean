module

import all Lynth.Sat.Proof.NoDupHelpers
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: NormalizeSound. -/

namespace Lynth.Sat.Proof

def modelOf (a : Assignment) (v : Nat) : Bool := (a.toArray[v - 1]!).getD false

theorem checkSat_models {cnf : CNF} {a : Assignment} (h : checkSat cnf a = true) :
    ∀ cl ∈ cnf, ClauseHolds (modelOf a) cl := by
  simp only [checkSat, List.all_eq_true] at h
  intro cl hc
  obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp (h cl hc)
  refine ⟨l, hl, ?_⟩
  split at ht
  · contradiction
  · rename_i hvalid
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hvalid
    have hz : l ≠ 0 := by
      intro he
      apply hvalid.1
      rw [he]
      rfl
    refine ⟨hz, ?_⟩
    split at ht
    · contradiction
    · rename_i b hb
      change a.toArray[l.natAbs - 1]! = some b at hb
      change (a.toArray[l.natAbs - 1]!).getD false = decide (0 < l)
      rw [hb]
      simp only [Option.getD_some]
      by_cases hp : 0 < l
      · simp [hp] at ht ⊢
        exact ht
      · simp [hp] at ht ⊢
        exact ht

private def dedupStep (st : Std.HashSet Lit × Clause) (l : Lit) : Std.HashSet Lit × Clause :=
  if !st.1.contains l then (st.1.insert l, l :: st.2) else st

private theorem dedupClause_eq (cl : Clause) :
    Cdcl.dedupClause cl =
      if cl.length ≤ 8 then cl.eraseDups
      else (cl.foldl dedupStep (∅, [])).2.reverse := by
  unfold Cdcl.dedupClause
  split
  · rfl
  · have hf : (fun l (st : Std.HashSet Lit × Clause) =>
        if !st.1.contains l then
          (pure (ForInStep.yield (st.1.insert l, l :: st.2)) : Id _)
        else pure (ForInStep.yield st)) =
        (fun l st => (pure (ForInStep.yield (dedupStep st l)) : Id _)) := by
      funext l st
      simp only [dedupStep]
      split <;> rfl
    simp only [hf, List.forIn_pure_yield_eq_foldl]
    rfl

private theorem dedup_fold_mem (xs : Clause) (st : Std.HashSet Lit × Clause)
    (hmatch : ∀ x, st.1.contains x = true ↔ x ∈ st.2) :
    ∀ x, x ∈ (xs.foldl dedupStep st).2 ↔ x ∈ st.2 ∨ x ∈ xs := by
  induction xs generalizing st with
  | nil => simp
  | cons l xs ih =>
    intro x
    simp only [List.foldl_cons, dedupStep]
    split
    · have hm : ∀ x, (st.1.insert l).contains x = true ↔ x ∈ l :: st.2 := by
        intro y
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
          hmatch, List.mem_cons]
        grind
      rw [ih _ hm]
      simp only [List.mem_cons]
      grind
    · rename_i hl
      have hl' : st.1.contains l = true := by simpa using hl
      have hlmem := (hmatch l).mp hl'
      rw [ih st hmatch]
      simp only [List.mem_cons]
      grind

private theorem dedup_fold_nodup (xs : Clause) (st : Std.HashSet Lit × Clause)
    (hmatch : ∀ x, st.1.contains x = true ↔ x ∈ st.2) (hn : st.2.Nodup) :
    (xs.foldl dedupStep st).2.Nodup := by
  induction xs generalizing st with
  | nil => exact hn
  | cons l xs ih =>
    simp only [List.foldl_cons, dedupStep]
    split
    · rename_i hnew
      have hf : st.1.contains l = false := by simpa using hnew
      have hnot : l ∉ st.2 := by
        intro hm
        have hh := (hmatch l).mpr hm
        simp [hh] at hf
      apply ih
      · intro x
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
          hmatch, List.mem_cons]
        grind
      · exact List.nodup_cons.mpr ⟨hnot, hn⟩
    · exact ih st hmatch hn

theorem dedupClause_nodup (cl : Clause) : (Cdcl.dedupClause cl).Nodup := by
  rw [dedupClause_eq]
  split
  · exact eraseDups_nodup cl
  · exact (List.reverse_perm _).nodup_iff.mpr (dedup_fold_nodup cl (∅, []) (by simp) (by simp))

theorem mem_dedupClause (cl : Clause) (l : Lit) : l ∈ Cdcl.dedupClause cl ↔ l ∈ cl := by
  rw [dedupClause_eq]
  split
  · exact List.mem_eraseDups
  · rw [List.mem_reverse, dedup_fold_mem]
    · simp
    · simp

theorem dedupClause_holds {ρ : Valuation} {cl : Clause} :
    ClauseHolds ρ (Cdcl.dedupClause cl) ↔ ClauseHolds ρ cl := by
  simp only [ClauseHolds, mem_dedupClause]

theorem sanitize_holds {ρ : Valuation} {cl : Clause} (hc : ClauseHolds ρ cl) :
    ClauseHolds ρ (cl.filter (· != 0)) := by
  obtain ⟨l, hl, ht⟩ := hc
  exact ⟨l, List.mem_filter.mpr ⟨hl, by simpa using ht.1⟩, ht⟩

private theorem clause_fold_bounds (cl : Clause) (acc : Nat) :
    acc ≤ cl.foldl (fun n l => Nat.max n (varOf l)) acc ∧
    ∀ l ∈ cl, varOf l ≤ cl.foldl (fun n l => Nat.max n (varOf l)) acc := by
  induction cl generalizing acc with
  | nil => simp
  | cons l cl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨ha, hb⟩ := ih (Nat.max acc (varOf l))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) ha, ?_⟩
    intro m hm
    rcases hm with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right ..) ha
    · exact hb m hm

private theorem cnf_fold_bounds (cnf : CNF) (acc : Nat) :
    acc ≤ cnf.foldl (fun n cl => cl.foldl (fun n l => Nat.max n (varOf l)) n) acc ∧
    ∀ cl ∈ cnf, ∀ l ∈ cl,
      varOf l ≤ cnf.foldl (fun n cl => cl.foldl (fun n l => Nat.max n (varOf l)) n) acc := by
  induction cnf generalizing acc with
  | nil => simp
  | cons cl cnf ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨ha, hb⟩ := ih (cl.foldl (fun n l => Nat.max n (varOf l)) acc)
    refine ⟨Nat.le_trans (clause_fold_bounds cl acc).1 ha, ?_⟩
    intro c hc l hl
    rcases hc with he | hc
    · subst c
      exact Nat.le_trans ((clause_fold_bounds cl acc).2 l hl) ha
    · exact hb c hc l hl

theorem varOf_le_numVars {cnf : CNF} {cl : Clause} (hc : cl ∈ cnf) {l : Lit}
    (hl : l ∈ cl) : varOf l ≤ numVars cnf := (cnf_fold_bounds cnf 0).2 cl hc l hl

end Lynth.Sat.Proof
