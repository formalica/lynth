module

import all Lynth.Sat.Proof.ArrayProofs
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: NoDupHelpers. -/

namespace Lynth.Sat.Proof

theorem nodup_of_mem_length {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hx : xs.Nodup) (hm : ∀ x, x ∈ ys ↔ x ∈ xs)
    (hlen : ys.length = xs.length) : ys.Nodup := by
  induction ys generalizing xs with
  | nil => simp
  | cons a ys ih =>
    have ha : a ∈ xs := (hm a).mp (by simp)
    have hnot : a ∉ ys := by
      intro hy
      have hsub : xs ⊆ ys := by
        intro x hx'
        have hh := (hm x).mpr hx'
        rcases List.mem_cons.mp hh with rfl | hh
        · exact hy
        · exact hh
      have hle := hx.length_le_of_subset hsub
      simp only [List.length_cons] at hlen
      omega
    apply List.nodup_cons.mpr
    refine ⟨hnot, ih (List.Nodup.erase a hx) ?_ ?_⟩
    · intro x
      by_cases he : x = a
      · subst x
        simp only [hnot, hx.not_mem_erase]
      · rw [List.mem_erase_of_ne he]
        have hh := hm x
        simpa only [List.mem_cons, he, false_or] using hh
    · rw [List.length_erase_of_mem ha]
      simp only [List.length_cons] at hlen
      omega

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_, eraseDups_nodup _⟩
    intro ha
    have hh := List.mem_filter.mp (List.mem_eraseDups.mp ha)
    simpa using hh.2
termination_by xs.length
  decreasing_by
    have hh := List.length_filter_le (p := fun b => !(b == a)) xs
    simp only [List.length_cons]
    omega

theorem swapLits_nodup (xs : Array Int) (h : xs.toList.Nodup) (i j : Nat) :
    (Watch.swapLits xs i j).toList.Nodup := by
  apply nodup_of_mem_length h
  · exact mem_swapLits xs i j
  · simp [Watch.swapLits]

theorem wresolve_nodup {c r : Clause} (hc : c.Nodup) (hr : r.Nodup) (l : Lit) :
    (Watch.wresolve c r l).Nodup := by
  unfold Watch.wresolve
  dsimp only
  let c' := c.filter (· != l)
  let r' := r.filter (· != -l)
  have hc' : c'.Nodup := List.filter_sublist.nodup hc
  have hr' : r'.Nodup := List.filter_sublist.nodup hr
  split
  · apply List.nodup_append.mpr
    refine ⟨hc', List.filter_sublist.nodup hr', ?_⟩
    intro a ha b hb he
    have hb' := List.mem_filter.mp hb
    have hh : b ∉ c' := by
      intro hmem
      have ht : c'.contains b = true := List.contains_iff_mem.mpr hmem
      have hf := hb'.2
      change (!c'.contains b) = true at hf
      rw [ht] at hf
      cases hf
    exact hh (he ▸ ha)
  · apply List.nodup_append.mpr
    refine ⟨hc', List.filter_sublist.nodup hr', ?_⟩
    intro a ha b hb he
    have hb' := List.mem_filter.mp hb
    have hfalse : (c'.foldl (fun st x => st.insert x) (∅ : Std.HashSet Lit)).contains b = false := by
      simpa using hb'.2
    have htrue : (c'.foldl (fun st x => st.insert x) (∅ : Std.HashSet Lit)).contains b = true :=
      (hashSet_fold_insert_contains c' b).mpr (he ▸ ha)
    simp [htrue] at hfalse

end Lynth.Sat.Proof
