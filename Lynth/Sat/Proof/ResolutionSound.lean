module

import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: ResolutionSound. -/

namespace Lynth.Sat.Proof

abbrev Valuation := Nat → Bool

def LitHolds (ρ : Valuation) (l : Lit) : Prop :=
  l ≠ 0 ∧ ρ l.natAbs = decide (0 < l)

def ClauseHolds (ρ : Valuation) (cl : Clause) : Prop :=
  ∃ l ∈ cl, LitHolds ρ l

def DatabaseHolds (ρ : Valuation) (s : Watch.WS) : Prop :=
  ∀ i, i < s.clauses.size → ClauseHolds ρ s.clauses[i]!.lits.toList

@[simp] theorem not_LitHolds_zero (ρ : Valuation) : ¬ LitHolds ρ 0 := by
  simp [LitHolds]

theorem LitHolds.not_neg {ρ : Valuation} {l : Lit}
    (h : LitHolds ρ l) : ¬ LitHolds ρ (-l) := by
  intro hn
  rcases h with ⟨hz, hp⟩
  rcases hn with ⟨_, hq⟩
  rw [Int.natAbs_neg] at hq
  dsimp [Lit] at *
  by_cases hl : 0 < l
  · change (0 : Int) < l at hl
    have hn : ¬0 < -l := by rw [Int.neg_pos]; omega
    simp only [hl, decide_true] at hp
    simp only [hn, decide_false] at hq
    simp_all
  · change ¬ (0 : Int) < l at hl
    change (l : Int) ≠ 0 at hz
    have hn : 0 < -l := by rw [Int.neg_pos]; omega
    simp only [hl, decide_false] at hp
    simp only [hn, decide_true] at hq
    simp_all

theorem hashSet_fold_insert_mem (xs : List Lit) (s : Std.HashSet Lit) (x : Lit) :
    x ∈ xs.foldl (fun s l => s.insert l) s ↔ x ∈ s ∨ x ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    grind

@[simp] theorem hashSet_fold_insert_contains (xs : List Lit) (x : Lit) :
    (xs.foldl (fun s l => s.insert l) (∅ : Std.HashSet Lit)).contains x = true ↔
      x ∈ xs := by
  rw [Std.HashSet.contains_iff_mem, hashSet_fold_insert_mem]
  simp [Std.HashSet.mem_iff_contains]

theorem wresolve_mem (c r : Clause) (pivot x : Lit) :
    x ∈ Watch.wresolve c r pivot ↔
      (x ∈ c ∧ x ≠ pivot) ∨ (x ∈ r ∧ x ≠ -pivot) := by
  unfold Watch.wresolve
  dsimp only
  let c' := c.filter (· != pivot)
  have hs : c'.contains x = false ↔ x ∉ c' := by
    rw [Bool.eq_false_iff]
    exact not_congr List.contains_iff_mem
  have hh : (c'.foldl (fun s l => s.insert l)
      (∅ : Std.HashSet Lit)).contains x = false ↔ x ∉ c' := by
    rw [Bool.eq_false_iff]
    exact not_congr (hashSet_fold_insert_contains c' x)
  split
  · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
    simp only [bne_iff_ne]
    grind
  · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
    simp only [bne_iff_ne]
    grind

/-- Every resolvent is a consequence of its two parents, even if the
    caller does not check that the pivot occurs. -/
theorem wresolve_holds {ρ : Valuation} {c r : Clause} (pivot : Lit)
    (hc : ClauseHolds ρ c) (hr : ClauseHolds ρ r) :
    ClauseHolds ρ (Watch.wresolve c r pivot) := by
  obtain ⟨x, hx, hxt⟩ := hc
  by_cases hxp : x = pivot
  · subst x
    obtain ⟨y, hy, hyt⟩ := hr
    have hyn : y ≠ -pivot := by
      intro he
      subst y
      exact hxt.not_neg hyt
    exact ⟨y, (wresolve_mem c r pivot y).mpr (Or.inr ⟨hy, hyn⟩), hyt⟩
  · exact ⟨x, (wresolve_mem c r pivot x).mpr (Or.inl ⟨hx, hxp⟩), hxt⟩

theorem reasonOf_holds {ρ : Valuation} {s : Watch.WS}
    (hdb : DatabaseHolds ρ s) {v : Nat} {r : Clause}
    (h : Watch.reasonOf s v = some r) : ClauseHolds ρ r := by
  unfold Watch.reasonOf at h
  split at h
  · split at h
    · simp at h
    · rename_i c hc
      split at h
      · rename_i hb
        simp only [Option.some.injEq] at h
        exact h ▸ hdb c hb
      · simp at h
  · simp at h

theorem analyzeW_go_holds {ρ : Valuation} {s : Watch.WS}
    (hdb : DatabaseHolds ρ s) (level : Nat) (fuel : Nat) :
    ∀ (c : Clause) (tr : List (Clause × Lit)), ClauseHolds ρ c →
      ClauseHolds ρ (Watch.analyzeW.go s level c tr fuel).1 := by
  induction fuel with
  | zero => intro c tr hc; exact hc
  | succ fuel ih =>
    intro c tr hc
    simp only [Watch.analyzeW.go]
    split
    · exact hc
    · split
      · exact hc
      · split
        · exact hc
        · split
          · exact hc
          · rename_i r hr
            exact ih _ _ (wresolve_holds _ hc (reasonOf_holds hdb hr))

/-- Conflict analysis preserves every model of the clause database.
    This assertion is independent of trail and first-UIP invariants. -/
theorem analyzeW_holds {ρ : Valuation} {s : Watch.WS} {conflict : Clause}
    (hdb : DatabaseHolds ρ s) (hc : ClauseHolds ρ conflict) (level fuel : Nat) :
    ClauseHolds ρ (Watch.analyzeW s conflict level fuel).1 :=
  analyzeW_go_holds hdb level fuel conflict [] hc

/-- In particular, sound parents cannot produce an empty clause. -/
theorem analyzeW_not_empty {ρ : Valuation} {s : Watch.WS} {conflict : Clause}
    (hdb : DatabaseHolds ρ s) (hc : ClauseHolds ρ conflict) (level fuel : Nat) :
    (Watch.analyzeW s conflict level fuel).1 ≠ [] := by
  intro he
  have hh := analyzeW_holds hdb hc level fuel
  simp [he, ClauseHolds] at hh

end Lynth.Sat.Proof
