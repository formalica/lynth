module

import all Lynth.Sat.Proof.LearningProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: BranchProgress. -/

namespace Lynth.Sat.Proof

theorem goAsc_some (s : Watch.WS) (i f : Nat) (b : Bool) {v : Nat}
    (h : Watch.getNext.goAsc s i f b = some v) :
    Watch.getNext.branched s v b = true := by
  induction f generalizing i with
  | zero => simp [Watch.getNext.goAsc] at h
  | succ f ih =>
    simp only [Watch.getNext.goAsc] at h
    split at h
    · simp at h
    · split at h
      · rename_i hb
        have he := Option.some.inj h
        subst v
        exact hb
      · exact ih _ h

theorem goAsc_none (s : Watch.WS) (i f : Nat) (b : Bool)
    (h : Watch.getNext.goAsc s i f b = none) :
    ∀ v, i ≤ v → v < i + f → v < s.nvars → Watch.getNext.branched s v b ≠ true := by
  induction f generalizing i with
  | zero => intro v hi hv _; omega
  | succ f ih =>
    intro v hi hv hn
    simp only [Watch.getNext.goAsc] at h
    split at h
    · omega
    · split at h
      · simp at h
      · rename_i hb
        by_cases he : i = v
        · subst v; exact hb
        · exact ih _ h v (by omega) (by omega) hn

theorem fullScan_some (s : Watch.WS) (b : Bool) {v : Nat}
    (h : Watch.getNext.fullScan s b = some v) : Watch.getNext.branched s v b = true :=
  goAsc_some s 0 (s.nvars + 1) b h

theorem fullScan_none (s : Watch.WS) (b : Bool)
    (h : Watch.getNext.fullScan s b = none) :
    ∀ v, v < s.nvars → Watch.getNext.branched s v b ≠ true := by
  intro v hv
  exact goAsc_none s 0 (s.nvars + 1) b h v (Nat.zero_le _) (by omega) hv

theorem getNext_go_some (s : Watch.WS) (cur fuel : Nat) (b : Bool) {v : Nat}
    (h : (Watch.getNext.go s cur fuel b).2 = some v) :
    Watch.getNext.branched s v b = true := by
  induction fuel generalizing cur with
  | zero => exact fullScan_some s b h
  | succ fuel ih =>
    simp only [Watch.getNext.go] at h
    split at h
    · exact fullScan_some s b h
    · split at h
      · rename_i hb
        have he := Option.some.inj h
        subst v
        exact hb
      · exact ih _ h

theorem getNext_go_none (s : Watch.WS) (cur fuel : Nat) (b : Bool)
    (h : (Watch.getNext.go s cur fuel b).2 = none) :
    (Watch.getNext.go s cur fuel b).1 = s ∧
      ∀ v, v < s.nvars → Watch.getNext.branched s v b ≠ true := by
  induction fuel generalizing cur with
  | zero => exact ⟨rfl, fullScan_none s b h⟩
  | succ fuel ih =>
    simp only [Watch.getNext.go] at h ⊢
    by_cases hc : (cur == s.nvars) = true
    · simp only [ite_eq_left hc] at h ⊢
      exact ⟨True.intro, fullScan_none s b h⟩
    · simp only [ite_eq_right hc] at h ⊢
      by_cases hb : Watch.getNext.branched s cur b = true
      · simp only [ite_eq_left hb] at h
        simp at h
      · simp only [ite_eq_right hb] at h ⊢
        exact ih _ h

theorem getNext_some_valid {s : Watch.WS} (hsize : s.assign.size = s.nvars) {v : Nat}
    (h : (Watch.getNext s).2 = some v) : v < s.nvars ∧ Watch.isSet s (v + 1) = false := by
  have hb : ∃ b, Watch.getNext.branched s v b = true := by
    unfold Watch.getNext at h
    split at h
    · rename_i s' hg
      have hm := getNext_go_none s s.vsearch (s.nvars + 1) true
        (show (Watch.getNext.go s s.vsearch (s.nvars + 1) true).2 = none by rw [hg])
      have he : s' = s := by simpa only [hg] using hm.1
      subst s'
      exact ⟨false, getNext_go_some _ _ _ _ h⟩
    · exact ⟨true, getNext_go_some _ _ _ _ h⟩
  obtain ⟨b, hb⟩ := hb
  simp only [Watch.getNext.branched, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hb
  exact ⟨by omega, hb.1.2⟩

theorem getNext_none_all_set {s : Watch.WS} (hsize : s.assign.size = s.nvars)
    (h : (Watch.getNext s).2 = none) :
    ∀ v, 0 < v → v ≤ s.nvars → Watch.isSet s v = true := by
  have hn : ∀ i, i < s.nvars → Watch.getNext.branched s i false ≠ true := by
    unfold Watch.getNext at h
    cases hg : Watch.getNext.go s s.vsearch (s.nvars + 1) true with
    | mk s' r =>
      cases r with
      | none =>
        rw [hg] at h
        have hm := getNext_go_none s s.vsearch (s.nvars + 1) true
          (show (Watch.getNext.go s s.vsearch (s.nvars + 1) true).2 = none by rw [hg])
        have he : s' = s := by simpa only [hg] using hm.1
        subst s'
        exact (getNext_go_none _ _ _ _ h).2
      | some v => simp [hg] at h
  intro v hv hn'
  by_cases hs : Watch.isSet s v = true
  · exact hs
  · have hi : v - 1 < s.assign.size := by omega
    have he : v - 1 + 1 = v := by omega
    have hb : Watch.getNext.branched s (v - 1) false = true := by
      simp [Watch.getNext.branched, hi, he, hs]
    exact False.elim (hn (v - 1) (by omega) hb)

end Lynth.Sat.Proof
