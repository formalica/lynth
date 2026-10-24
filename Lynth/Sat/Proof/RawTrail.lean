module

import all Lynth.Sat.Proof.WatchInvariant
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: RawTrail. -/

namespace Lynth.Sat.Proof

structure TrailShape (nvars : Nat) (assign : ByteArray)
    (trail : Array Int) (levels : Array Nat) (cap : Nat) : Prop where
  assignSize : assign.size = nvars
  levelSize : levels.size = trail.size
  nodup : (trail.toList.map Int.natAbs).Nodup
  valid : ∀ l ∈ trail.toList, 0 < l.natAbs ∧ l.natAbs ≤ nvars
  bytes : ∀ l ∈ trail.toList, assign[l.natAbs - 1]! = phase l
  cover : ∀ v, 0 < v → v ≤ nvars → assign[v - 1]! < 2 →
    ∃ l ∈ trail.toList, l.natAbs = v
  ordered : ∀ i j, i ≤ j → j < trail.size → levels[i]! ≤ levels[j]!
  bound : ∀ i, i < trail.size → levels[i]! ≤ cap

abbrev StateShape (s : Watch.WS) (cap : Nat) : Prop :=
  TrailShape s.nvars s.assign s.trail s.tlevel cap

theorem TrailShape.mono {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap cap' : Nat}
    (h : TrailShape n a t lv cap) (hc : cap ≤ cap') :
    TrailShape n a t lv cap' :=
  { h with bound := fun i hi => Nat.le_trans (h.bound i hi) hc }

theorem TrailShape.length_le {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap : Nat}
    (h : TrailShape n a t lv cap) : t.size ≤ n := by
  have hs : ∀ v ∈ t.toList.map Int.natAbs, v ∈ List.range' 1 n := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hh := h.valid l hl
    simp only [List.mem_range', Nat.one_mul]
    exact ⟨l.natAbs - 1, by omega, by omega⟩
  have hh := h.nodup.length_le_of_subset hs
  simpa using hh

theorem TrailShape.push {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap : Nat}
    (h : TrailShape n a t lv cap) (l : Lit) (level : Nat)
    (hz : 0 < l.natAbs) (hv : l.natAbs ≤ n)
    (hu : ¬ a[l.natAbs - 1]! < 2) (hlv : cap ≤ level)
    :
    TrailShape n (a.set! (l.natAbs - 1) (phase l))
      (t.push l) (lv.push level) level := by
  have hb : l.natAbs - 1 < a.size := by rw [h.assignSize]; omega
  have hfresh : l.natAbs ∉ t.toList.map Int.natAbs := by
    intro hm
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hm
    apply hu
    rw [← he, h.bytes m hm]
    exact phase_lt_two m
  refine {
    assignSize := by simp [h.assignSize]
    levelSize := by simp [h.levelSize]
    nodup := ?_
    valid := ?_
    bytes := ?_
    cover := ?_
    ordered := ?_
    bound := ?_
  }
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
      List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    intro x hx y hy he
    simp only [List.mem_singleton] at hy
    exact hfresh ((he.trans hy) ▸ hx)
  · intro m hm
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact h.valid m hm
    · exact ⟨hz, hv⟩
  · intro m hm
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · have hne : l.natAbs - 1 ≠ m.natAbs - 1 := by
        have hmpos := (h.valid m hm).1
        have hnm : l.natAbs ≠ m.natAbs := by
          intro he
          apply hfresh
          exact List.mem_map.mpr ⟨m, hm, he.symm⟩
        omega
      rw [ByteArray.getElem!_set!_ne _ _ _ _ hne]
      exact h.bytes m hm
    · exact ByteArray.getElem!_set!_self a _ _ hb
  · intro v hvpos hvbound hset
    by_cases he : l.natAbs - 1 = v - 1
    · have he' : l.natAbs = v := by omega
      exact ⟨l, by simp, he'⟩
    · rw [ByteArray.getElem!_set!_ne _ _ _ _ he] at hset
      obtain ⟨m, hm, he⟩ := h.cover v hvpos hvbound hset
      exact ⟨m, by simp [hm], he⟩
  · intro i j hij hj
    simp only [Array.size_push] at hj
    by_cases hjold : j < t.size
    · have hiold : i < t.size := by omega
      rw [getElem!_push_old lv level i (by rw [h.levelSize]; exact hiold),
        getElem!_push_old lv level j (by rw [h.levelSize]; exact hjold)]
      exact h.ordered i j hij hjold
    · have hjeq : j = lv.size := by rw [h.levelSize]; omega
      subst j
      rw [getElem!_push_last]
      by_cases hiold : i < t.size
      · rw [getElem!_push_old lv level i (by rw [h.levelSize]; exact hiold)]
        exact Nat.le_trans (h.bound i hiold) hlv
      · have hieq : i = lv.size := by rw [h.levelSize]; omega
        subst i
        exact Eq.mpr (congrArg (fun x : Nat => x ≤ level)
          (getElem!_push_last lv level)) (Nat.le_refl level)
  · intro i hi
    simp only [Array.size_push] at hi
    by_cases hiold : i < t.size
    · rw [getElem!_push_old lv level i (by rw [h.levelSize]; exact hiold)]
      exact Nat.le_trans (h.bound i hiold) hlv
    · have hieq : i = lv.size := by rw [h.levelSize]; omega
      subst i
      exact Eq.mpr (congrArg (fun x : Nat => x ≤ level)
        (getElem!_push_last lv level)) (Nat.le_refl level)

theorem TrailShape.pop {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap level : Nat} {l : Lit}
    (h : TrailShape n a (t.push l) (lv.push level) cap) :
    TrailShape n (a.set! (l.natAbs - 1) (a[l.natAbs - 1]! + 2)) t lv cap := by
  have hl : l ∈ (t.push l).toList := by simp
  have hb : l.natAbs - 1 < a.size := by
    have hp := h.valid l hl
    rw [h.assignSize]; omega
  have hbyte : a[l.natAbs - 1]! < 2 := by
    rw [h.bytes l hl]
    exact phase_lt_two l
  have hnod := h.nodup
  simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    List.nodup_append] at hnod
  have hfresh : ∀ m ∈ t.toList, l.natAbs - 1 ≠ m.natAbs - 1 := by
    intro m hm he
    have hm' : m ∈ (t.push l).toList := by simp [hm]
    have hp := h.valid l hl
    have hmp := h.valid m hm'
    have heq : m.natAbs = l.natAbs := by omega
    exact hnod.2.2 m.natAbs (List.mem_map.mpr ⟨m, hm, rfl⟩)
      l.natAbs (by simp) heq
  refine {
    assignSize := by simp [h.assignSize]
    levelSize := by have hh := h.levelSize; simpa using hh
    nodup := hnod.1
    valid := fun m hm => h.valid m (by simp [hm])
    bytes := ?_
    cover := ?_
    ordered := ?_
    bound := ?_
  }
  · intro m hm
    rw [ByteArray.getElem!_set!_ne _ _ _ _ (hfresh m hm)]
    exact h.bytes m (by simp [hm])
  · intro v hvpos hvbound hset
    by_cases he : l.natAbs - 1 = v - 1
    · rw [← he, ByteArray.getElem!_set!_self a _ _ hb] at hset
      exact False.elim (byte_add_two_not_lt _ hbyte hset)
    · rw [ByteArray.getElem!_set!_ne _ _ _ _ he] at hset
      obtain ⟨m, hm, heq⟩ := h.cover v hvpos hvbound hset
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ⟨m, hm, heq⟩
      · exact False.elim (he (congrArg (· - 1) heq))
  · intro i j hij hj
    have hh := h.ordered i j hij (by simp; omega)
    have hs : lv.size = t.size := by have hh := h.levelSize; simpa using hh
    simpa only [getElem!_push_old lv level i (by omega),
      getElem!_push_old lv level j (by omega)] using hh
  · intro i hi
    have hh := h.bound i (by simp; omega)
    have hs : lv.size = t.size := by have hh := h.levelSize; simpa using hh
    simpa only [getElem!_push_old lv level i (by omega)] using hh

theorem enqLit_shape {s s' : Watch.WS} {cap level : Nat}
    (hi : StateShape s cap) (hlev : cap ≤ level) {l : Lit} {reason : Option Nat}
    (he : Watch.enqLit s l reason level = (s', true)) :
    StateShape s' level := by
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hvalid
    split at he
    · have hss : s = s' := by injection he
      subst s'
      exact hi.mono hlev
    · rename_i hunset
      have hb := hvalid
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hb
      have hss := congrArg Prod.fst he
      dsimp only at hss
      rw [← hss]
      apply hi.push l level (by omega) (by rw [← hi.assignSize]; omega) _ hlev
      intro hlt
      apply hunset
      simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨hb.1, by omega⟩, hlt⟩

theorem popTrail_shape {s : Watch.WS} {cap : Nat}
    (hi : StateShape s cap) : StateShape (Watch.popTrail s).1 cap := by
  unfold Watch.popTrail
  dsimp only
  split
  · exact hi
  · rename_i l hl
    obtain ⟨t, ht⟩ := Array.back?_eq_some_iff.mp hl
    have hspos : 0 < s.tlevel.size := by rw [hi.levelSize, ht]; simp
    obtain ⟨lv, level, hlv⟩ := Array.exists_push_of_size_pos hspos
    have hvalid := hi.valid l (by simp [ht])
    have hb : ¬ (l.natAbs == 0 || s.assign.size ≤ l.natAbs - 1) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
      rw [hi.assignSize]
      omega
    dsimp only
    simp only [hb, ht, hlv, Array.pop_push]
    change TrailShape s.nvars
      (s.assign.set! (l.natAbs - 1) (s.assign[l.natAbs - 1]! + 2)) t lv cap
    have hip : TrailShape s.nvars s.assign (t.push l) (lv.push level) cap := by
      simpa only [StateShape, ht, hlv] using hi
    exact hip.pop

theorem TrailShape.cap_of_last_le {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap cap' : Nat}
    (h : TrailShape n a t lv cap) (hlast : t.size = 0 ∨ lv.back! ≤ cap') :
    TrailShape n a t lv cap' := by
  refine { h with bound := ?_ }
  intro i hi
  rcases hlast with he | he
  · omega
  · have hsz : 0 < lv.size := by rw [h.levelSize]; omega
    have hh := h.ordered i (lv.size - 1) (by rw [h.levelSize]; omega)
      (by rw [h.levelSize]; omega)
    exact Nat.le_trans hh he

theorem backjump_go_shape (blvl fuel : Nat) :
    ∀ (s : Watch.WS) (best cap : Nat), StateShape s cap → s.trail.size ≤ fuel →
      StateShape (Watch.backjump.go blvl s fuel best) blvl := by
  induction fuel with
  | zero =>
    intro s best cap hi hs
    exact hi.cap_of_last_le (Or.inl (by omega))
  | succ fuel ih =>
    intro s best cap hi hs
    simp only [Watch.backjump.go]
    split
    · rename_i he
      have ht := Array.back?_eq_none_iff.mp he
      exact hi.cap_of_last_le (Or.inl (by simp [ht]))
    · split
      · rename_i he
        exact hi.cap_of_last_le (Or.inr he)
      · apply ih _ _ cap (popTrail_shape hi)
        rw [popTrail_trail_size]
        omega

theorem backjump_shape {s : Watch.WS} {cap : Nat}
    (hi : StateShape s cap) (blvl : Nat) :
    StateShape (Watch.backjump s blvl) blvl :=
  backjump_go_shape blvl s.nvars s s.nvars cap hi hi.length_le

theorem initial_shape (n : Nat) :
    TrailShape n (ByteArray.mk (Array.replicate n 2)) #[] #[] 0 := by
  refine {
    assignSize := by simp [ByteArray.size]
    levelSize := rfl
    nodup := by simp
    valid := by simp
    bytes := by simp
    cover := ?_
    ordered := by simp
    bound := by simp
  }
  intro v hvpos hvbound hset
  have hb : v - 1 < (ByteArray.mk (Array.replicate n 2)).size := by
    simp only [ByteArray.size, Array.size_replicate]
    omega
  rw [getElem!_pos (ByteArray.mk (Array.replicate n 2)) (v - 1) hb] at hset
  change (Array.replicate n (2 : UInt8))[v - 1]'(by simp; omega) < 2 at hset
  simp at hset

end Lynth.Sat.Proof
