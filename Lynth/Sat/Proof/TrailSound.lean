module

import all Lynth.Sat.Proof.ResolutionSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: TrailSound. -/

namespace Lynth.Sat.Proof

def phase (l : Lit) : UInt8 := if 0 < l then 1 else 0

theorem phase_lt_two (l : Lit) : phase l < 2 := by
  unfold phase
  split <;> decide

theorem byte_lt_two (b : UInt8) : b < 2 ↔ b = 0 ∨ b = 1 := by
  simp only [UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
  change b.toNat < 2 ↔ b.toNat = 0 ∨ b.toNat = 1
  omega

theorem byte_add_two_not_lt (b : UInt8) (h : b < 2) : ¬ b + 2 < 2 := by
  rcases byte_lt_two b |>.mp h with rfl | rfl <;> decide

structure TrailInv (ρ : Valuation) (nvars : Nat) (assign : ByteArray)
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
  root : ∀ i, i < trail.size → levels[i]! = 0 → LitHolds ρ trail[i]!

abbrev StateTrailInv (ρ : Valuation) (s : Watch.WS) (cap : Nat) : Prop :=
  TrailInv ρ s.nvars s.assign s.trail s.tlevel cap

theorem TrailInv.mono {ρ : Valuation} {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap cap' : Nat}
    (h : TrailInv ρ n a t lv cap) (hc : cap ≤ cap') :
    TrailInv ρ n a t lv cap' :=
  { h with bound := fun i hi => Nat.le_trans (h.bound i hi) hc }

theorem litSat_implies_isSet {s : Watch.WS} {l : Lit}
    (h : Watch.litSat s l = true) : Watch.isSet s l.natAbs = true := by
  simp only [Watch.litSat, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨hz, hb⟩, hv⟩
  simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨⟨hz, hb⟩, hv ▸ phase_lt_two l⟩

theorem TrailInv.length_le {ρ : Valuation} {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap : Nat}
    (h : TrailInv ρ n a t lv cap) : t.size ≤ n := by
  have hs : ∀ v ∈ t.toList.map Int.natAbs, v ∈ List.range' 1 n := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hh := h.valid l hl
    simp only [List.mem_range', Nat.one_mul]
    exact ⟨l.natAbs - 1, by omega, by omega⟩
  have hh := h.nodup.length_le_of_subset hs
  simpa using hh

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem getElem!_push_old {α : Type} [Inhabited α]
    (xs : Array α) (x : α) (i : Nat) (hi : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  simp only [getElem!_pos (xs.push x) i (by simp; omega),
    Array.getElem_push_lt hi, getElem!_pos xs i hi]

theorem getElem!_push_last {α : Type} [Inhabited α]
    (xs : Array α) (x : α) : (xs.push x)[xs.size]! = x := by
  simp only [getElem!_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]

theorem TrailInv.push {ρ : Valuation} {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap : Nat}
    (h : TrailInv ρ n a t lv cap) (l : Lit) (level : Nat)
    (hz : 0 < l.natAbs) (hv : l.natAbs ≤ n)
    (hu : ¬ a[l.natAbs - 1]! < 2) (hlv : cap ≤ level)
    (hr : level = 0 → LitHolds ρ l) :
    TrailInv ρ n (a.set! (l.natAbs - 1) (phase l))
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
    root := ?_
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
  · intro i hi hzero
    simp only [Array.size_push] at hi
    by_cases hiold : i < t.size
    · rw [getElem!_push_old lv level i (by rw [h.levelSize]; exact hiold)] at hzero
      rw [getElem!_push_old t l i hiold]
      exact h.root i hiold hzero
    · have hieq : i = t.size := by omega
      subst i
      rw [← h.levelSize, getElem!_push_last] at hzero
      rw [getElem!_push_last]
      exact hr hzero

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem TrailInv.pop {ρ : Valuation} {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap level : Nat} {l : Lit}
    (h : TrailInv ρ n a (t.push l) (lv.push level) cap) :
    TrailInv ρ n (a.set! (l.natAbs - 1) (a[l.natAbs - 1]! + 2)) t lv cap := by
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
    root := ?_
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
  · intro i hi hzero
    have hs : lv.size = t.size := by have hh := h.levelSize; simpa using hh
    have hh := h.root i (by simp; omega) (by
      rw [getElem!_push_old lv level i (by omega)]; exact hzero)
    simpa only [getElem!_push_old t l i hi] using hh

theorem enqLit_trail_inv {ρ : Valuation} {s s' : Watch.WS} {cap level : Nat}
    (hi : StateTrailInv ρ s cap) (hlev : cap ≤ level) {l : Lit} {reason : Option Nat}
    (hr : level = 0 → LitHolds ρ l)
    (he : Watch.enqLit s l reason level = (s', true)) :
    StateTrailInv ρ s' level := by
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
      apply hi.push l level (by omega) (by rw [← hi.assignSize]; omega) _ hlev hr
      intro hlt
      apply hunset
      simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨hb.1, by omega⟩, hlt⟩

theorem popTrail_trail_inv {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (hi : StateTrailInv ρ s cap) : StateTrailInv ρ (Watch.popTrail s).1 cap := by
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
    change TrailInv ρ s.nvars
      (s.assign.set! (l.natAbs - 1) (s.assign[l.natAbs - 1]! + 2)) t lv cap
    have hip : TrailInv ρ s.nvars s.assign (t.push l) (lv.push level) cap := by
      simpa only [StateTrailInv, ht, hlv] using hi
    exact hip.pop

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem TrailInv.cap_of_last_le {ρ : Valuation} {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat} {cap cap' : Nat}
    (h : TrailInv ρ n a t lv cap) (hlast : t.size = 0 ∨ lv.back! ≤ cap') :
    TrailInv ρ n a t lv cap' := by
  refine { h with bound := ?_ }
  intro i hi
  rcases hlast with he | he
  · omega
  · have hsz : 0 < lv.size := by rw [h.levelSize]; omega
    have hh := h.ordered i (lv.size - 1) (by rw [h.levelSize]; omega)
      (by rw [h.levelSize]; omega)
    exact Nat.le_trans hh he

@[simp] theorem popTrail_nvars (s : Watch.WS) : (Watch.popTrail s).1.nvars = s.nvars := by
  unfold Watch.popTrail
  split <;> rfl

theorem popTrail_trail_size (s : Watch.WS) :
    (Watch.popTrail s).1.trail.size = s.trail.size - 1 := by
  unfold Watch.popTrail
  split
  · rename_i he
    have ht := Array.back?_eq_none_iff.mp he
    simp only [ht, Array.size_empty, Nat.zero_sub]
  · exact Array.size_pop

theorem backjump_go_trail_inv (blvl fuel : Nat) :
    ∀ (s : Watch.WS) (best cap : Nat), StateTrailInv ρ s cap → s.trail.size ≤ fuel →
      StateTrailInv ρ (Watch.backjump.go blvl s fuel best) blvl := by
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
      · apply ih _ _ cap (popTrail_trail_inv hi)
        rw [popTrail_trail_size]
        omega

theorem backjump_trail_inv {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (hi : StateTrailInv ρ s cap) (blvl : Nat) :
    StateTrailInv ρ (Watch.backjump s blvl) blvl :=
  backjump_go_trail_inv blvl s.nvars s s.nvars cap hi hi.length_le

theorem LitHolds.phase_eq {ρ : Valuation} {l : Lit} (h : LitHolds ρ l) :
    phase l = if ρ l.natAbs then 1 else 0 := by
  obtain ⟨_, hh⟩ := h
  unfold phase
  by_cases hp : 0 < l <;> simp [hp] at hh ⊢ <;> simp [hh]

theorem TrailInv.root_literal {ρ : Valuation} {n : Nat} {a : ByteArray}
    {t : Array Int} {lv : Array Nat}
    (h : TrailInv ρ n a t lv 0) {l : Lit} (hl : l ∈ t.toList) : LitHolds ρ l := by
  have ha : l ∈ t := by simpa using hl
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp ha
  have hh := h.root i hi (by have hb := h.bound i hi; omega)
  simpa only [getElem!_pos t i hi, he] using hh

theorem litUnsat_false_at_root {ρ : Valuation} {s : Watch.WS}
    (hi : StateTrailInv ρ s 0) {l : Lit} (hl : Watch.litUnsat s l = true) :
    ¬ LitHolds ρ l := by
  intro htrue
  simp only [Watch.litUnsat, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨hz, hb⟩, hbyte⟩ := hl
  have hlt : s.assign[l.natAbs - 1]! < 2 := by
    rw [hbyte]
    split <;> decide
  obtain ⟨m, hm, hv⟩ := hi.cover l.natAbs (by omega)
    (by rw [← hi.assignSize]; omega) hlt
  have hmt := hi.root_literal hm
  have hph : phase m = phase l := by rw [hmt.phase_eq, htrue.phase_eq, hv]
  have hh := hi.bytes m hm
  rw [hv, hbyte, hph] at hh
  unfold phase at hh
  split at hh <;> simp at hh

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem enqLit_frame (s : Watch.WS) (l : Lit) (reason : Option Nat) (level : Nat) :
    (Watch.enqLit s l reason level).1.clauses = s.clauses ∧
    (Watch.enqLit s l reason level).1.nvars = s.nvars ∧
    (Watch.enqLit s l reason level).1.clevel = s.clevel ∧
    (Watch.enqLit s l reason level).1.watches = s.watches := by
  unfold Watch.enqLit
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem enqLit_true_at_root {ρ : Valuation} {s : Watch.WS}
    (hi : StateTrailInv ρ s 0) {l : Lit}
    (hz : 0 < l.natAbs) (hv : l.natAbs ≤ s.nvars) (ht : LitHolds ρ l)
    (reason : Option Nat) : (Watch.enqLit s l reason 0).2 = true := by
  have hb : ¬(l.natAbs == 0 || s.assign.size ≤ l.natAbs - 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    rw [hi.assignSize]
    omega
  unfold Watch.enqLit
  dsimp only
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hs
    have hh := hs
    simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hh
    obtain ⟨m, hm, he⟩ := hi.cover l.natAbs hz hv hh.2
    have hmt := hi.root_literal hm
    have hph : phase m = phase l := by rw [hmt.phase_eq, ht.phase_eq, he]
    have hbyte := hi.bytes m hm
    rw [he, hph] at hbyte
    simp only [Watch.savedPhase, hb, Bool.false_eq_true, ↓reduceIte, hbyte]
    unfold phase
    split <;> simp_all
  · rfl

theorem initial_trail_inv (ρ : Valuation) (n : Nat) :
    TrailInv ρ n (ByteArray.mk (Array.replicate n 2)) #[] #[] 0 := by
  refine {
    assignSize := by simp [ByteArray.size]
    levelSize := rfl
    nodup := by simp
    valid := by simp
    bytes := by simp
    cover := ?_
    ordered := by simp
    bound := by simp
    root := by simp
  }
  intro v hvpos hvbound hset
  have hb : v - 1 < (ByteArray.mk (Array.replicate n 2)).size := by
    simp only [ByteArray.size, Array.size_replicate]
    omega
  rw [getElem!_pos (ByteArray.mk (Array.replicate n 2)) (v - 1) hb] at hset
  change (Array.replicate n (2 : UInt8))[v - 1]'(by simp; omega) < 2 at hset
  simp at hset

end Lynth.Sat.Proof
