module

import all Lynth.Sat.Proof.PropagationSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: TrailMetadata. -/

namespace Lynth.Sat.Proof

theorem litSat_iff (s : Watch.WS) (l : Lit) :
    Watch.litSat s l = true ↔
      0 < l.natAbs ∧ l.natAbs ≤ s.assign.size ∧ s.assign[l.natAbs - 1]! = phase l := by
  simp only [Watch.litSat, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    beq_iff_eq, phase]
  constructor
  · rintro ⟨⟨hz, hb⟩, he⟩
    exact ⟨by omega, by omega, he⟩
  · rintro ⟨hz, hb, he⟩
    exact ⟨⟨by omega, by omega⟩, he⟩

theorem litUnsat_eq_neg_sat (s : Watch.WS) (l : Lit) :
    Watch.litUnsat s l = Watch.litSat s (-l) := by
  dsimp only [Lit] at *
  by_cases hz : l = (0 : Int)
  · subst l; simp [Watch.litUnsat, Watch.litSat]
  · by_cases hp : (0 : Int) < l
    · have hn : ¬(l : Int) < 0 := by
        change ¬ @LT.lt Int _ l 0
        omega
      simp [Watch.litUnsat, Watch.litSat, Int.natAbs_neg, hp, hn]
    · have hn : (l : Int) < 0 := by
        change @LT.lt Int _ l 0
        have hz0 : @Ne Int l 0 := hz
        omega
      simp [Watch.litUnsat, Watch.litSat, Int.natAbs_neg, hp, hn]

theorem litSat_neg_exclusive {s : Watch.WS} {l : Lit}
    (h : Watch.litSat s l = true) : Watch.litSat s (-l) = false := by
  dsimp only [Lit] at *
  apply Bool.eq_false_iff.mpr
  intro hn
  have h' := (litSat_iff s l).mp h
  have hn' := (litSat_iff s (-l)).mp hn
  rw [Int.natAbs_neg] at hn'
  have hz : l ≠ (0 : Int) := by intro he; simp [he] at h'
  unfold phase at h' hn'
  by_cases hp : (0 : Int) < l
  · have hnp : ¬(l : Int) < 0 := by
        change ¬ @LT.lt Int _ l 0
        omega
    simp [hp, hnp] at h' hn'
    grind
  · have hnp : (l : Int) < 0 := by
        change @LT.lt Int _ l 0
        have hz0 : @Ne Int l 0 := hz
        omega
    simp [hp, hnp] at h' hn'
    grind

theorem sat_same_var {s : Watch.WS} {l m : Lit} (he : l.natAbs = m.natAbs)
    (hl : Watch.litSat s l = true) (hm : Watch.litSat s m = true) : l = m := by
  rcases Int.natAbs_eq_natAbs_iff.mp he with hh | hh
  · exact hh
  · subst l
    have hf := litSat_neg_exclusive hm
    simp [hf] at hl

theorem StateShape.trail_sat {s : Watch.WS} {cap : Nat} (h : StateShape s cap)
    {l : Lit} (hl : l ∈ s.trail.toList) : Watch.litSat s l = true := by
  have hv := h.valid l hl
  exact (litSat_iff s l).mpr ⟨hv.1, by rw [h.assignSize]; exact hv.2, h.bytes l hl⟩

theorem StateShape.sat_in_trail {s : Watch.WS} {cap : Nat} (h : StateShape s cap)
    {l : Lit} (hl : Watch.litSat s l = true) : l ∈ s.trail.toList := by
  have hv := (litSat_iff s l).mp hl
  have hlt : s.assign[l.natAbs - 1]! < 2 := by rw [hv.2.2]; exact phase_lt_two _
  obtain ⟨m, hm, he⟩ := h.cover l.natAbs hv.1 (by rw [← h.assignSize]; exact hv.2.1) hlt
  have heq : m = l := sat_same_var he (h.trail_sat hm) hl
  exact heq ▸ hm

structure TrailMetadata (s : Watch.WS) : Prop where
  levelSize : s.alevel.size = s.nvars
  posSize : s.tpos.size = s.nvars
  reasonSize : s.reason.size = s.nvars
  entry : ∀ j, j < s.trail.size →
    s.tpos[s.trail[j]!.natAbs - 1]! = j ∧
    s.alevel[s.trail[j]!.natAbs - 1]! = s.tlevel[j]!

def MetaCore (s : Watch.WS) := (s.nvars, s.alevel, s.tpos, s.reason, s.trail, s.tlevel)

theorem TrailMetadata.frame {s t : Watch.WS} (h : TrailMetadata s)
    (he : MetaCore t = MetaCore s) : TrailMetadata t := by
  simp only [MetaCore, Prod.mk.injEq] at he
  obtain ⟨hn, ha, hp, hr, ht, hl⟩ := he
  refine ⟨by simpa only [ha, hn] using h.levelSize,
    by simpa only [hp, hn] using h.posSize,
    by simpa only [hr, hn] using h.reasonSize, ?_⟩
  intro j hj
  simpa only [hp, ha, ht, hl] using h.entry j (by simpa only [ht] using hj)

theorem TrailMetadata.position {s : Watch.WS} {cap : Nat} (h : TrailMetadata s)
    (hs : StateShape s cap) {l : Lit} (hl : Watch.litSat s l = true) :
    ∃ j, j < s.trail.size ∧ s.trail[j]! = l ∧
      s.tpos[l.natAbs - 1]! = j ∧ Watch.levelOf s l.natAbs = s.tlevel[j]! := by
  have hm := hs.sat_in_trail hl
  have ha : l ∈ s.trail := by simpa using hm
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp ha
  have he' : s.trail[j]! = l := (getElem!_pos s.trail j hj).trans he
  have hm := h.entry j hj
  rw [he'] at hm
  refine ⟨j, hj, he', hm.1, ?_⟩
  simp only [Watch.levelOf, litSat_implies_isSet hl, ↓reduceIte]
  exact hm.2

theorem getElem!_setIfInBounds {α : Type} [Inhabited α] (a : Array α)
    (i : Nat) (x : α) (j : Nat) (hj : j < a.size) :
    (a.setIfInBounds i x)[j]! = if i = j then x else a[j]! := by
  simp only [getElem!_pos (a.setIfInBounds i x) j (by simpa using hj),
    getElem!_pos a j hj]
  exact Array.getElem_setIfInBounds hj

theorem TrailMetadata.enq {s t : Watch.WS} {cap level : Nat} (h : TrailMetadata s)
    (hs : StateShape s cap) {l : Lit} {reason : Option Nat}
    (he : Watch.enqLit s l reason level = (t, true)) : TrailMetadata t := by
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hvalid
    split at he
    · have ht : s = t := by injection he
      exact ht ▸ h
    · rename_i hunset
      have hv := hvalid
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hv
      have hb : l.natAbs - 1 < s.nvars := by rw [← hs.assignSize]; omega
      have ht := congrArg Prod.fst he
      dsimp only at ht
      rw [← ht]
      refine ⟨by simpa using h.levelSize, by simpa using h.posSize,
        by simpa using h.reasonSize, ?_⟩
      intro j hj
      change j < (s.trail.push l).size at hj
      simp only [Array.size_push] at hj
      by_cases hjold : j < s.trail.size
      · have hjmem : s.trail[j]! ∈ s.trail.toList := by
          simpa using getElem!_mem s.trail j hjold
        have hvj := hs.valid s.trail[j]! hjmem
        have hne : l.natAbs - 1 ≠ s.trail[j]!.natAbs - 1 := by
          intro heq
          have hva : l.natAbs = s.trail[j]!.natAbs := by omega
          apply hunset
          have hh := litSat_implies_isSet (hs.trail_sat hjmem)
          simpa only [hva] using hh
        change (s.tpos.setIfInBounds (l.natAbs - 1) s.trail.size)[(s.trail.push l)[j]!.natAbs - 1]! = j ∧
          (s.alevel.setIfInBounds (l.natAbs - 1) level)[(s.trail.push l)[j]!.natAbs - 1]! =
            (s.tlevel.push level)[j]!
        rw [getElem!_push_old _ _ _ hjold,
          getElem!_push_old _ _ _ (by rw [hs.levelSize]; exact hjold),
          getElem!_setIfInBounds _ _ _ _ (by rw [h.posSize]; omega),
          getElem!_setIfInBounds _ _ _ _ (by rw [h.levelSize]; omega)]
        simpa only [hne, ↓reduceIte] using h.entry j hjold
      · have heq : j = s.trail.size := by omega
        subst j
        change (s.tpos.setIfInBounds (l.natAbs - 1) s.trail.size)[(s.trail.push l)[s.trail.size]!.natAbs - 1]! = s.trail.size ∧
          (s.alevel.setIfInBounds (l.natAbs - 1) level)[(s.trail.push l)[s.trail.size]!.natAbs - 1]! =
            (s.tlevel.push level)[s.trail.size]!
        rw [getElem!_push_last, ← hs.levelSize, getElem!_push_last]
        simp only [getElem!_setIfInBounds _ _ _ _ (by rw [h.posSize]; exact hb),
          getElem!_setIfInBounds _ _ _ _ (by rw [h.levelSize]; exact hb), ↓reduceIte,
          hs.levelSize, and_self]

theorem initial_metadata (s : Watch.WS) (ht : s.trail = #[])
    (ha : s.alevel.size = s.nvars) (hp : s.tpos.size = s.nvars)
    (hr : s.reason.size = s.nvars) : TrailMetadata s :=
  ⟨ha, hp, hr, by simp [ht]⟩

theorem getElem!_pop_old {α : Type} [Inhabited α] (a : Array α) (j : Nat)
    (hj : j < a.size - 1) : a.pop[j]! = a[j]! := by
  rw [getElem!_pos a.pop j (by simpa using hj)]
  rw [Array.getElem_pop]
  exact (getElem!_pos a j (by omega)).symm

theorem TrailMetadata.pop {s : Watch.WS} {cap : Nat} (h : TrailMetadata s)
    (hs : StateShape s cap) : TrailMetadata (Watch.popTrail s).1 := by
  unfold Watch.popTrail
  dsimp only
  split
  · exact h
  · rename_i l hl
    obtain ⟨a, ha⟩ := Array.back?_eq_some_iff.mp hl
    have hv := hs.valid l (by simp [ha])
    have hguardA : ¬(l.natAbs == 0 || s.assign.size ≤ l.natAbs - 1) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
      rw [hs.assignSize]
      omega
    have hguardP : ¬(l.natAbs == 0 || s.tpos.size ≤ l.natAbs - 1) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
      rw [h.posSize]
      omega
    simp only [hguardA, hguardP, ↓reduceIte]
    refine ⟨h.levelSize, by simpa using h.posSize, h.reasonSize, ?_⟩
    intro j hj
    change j < s.trail.pop.size at hj
    have hjold : j < s.trail.size - 1 := by simpa using hj
    have ht := h.entry j (by omega)
    have hpLast := (h.entry a.size (by simp [ha])).1
    have hlLast : s.trail[a.size]! = l := by rw [ha, getElem!_push_last]
    rw [hlLast] at hpLast
    have hne : l.natAbs - 1 ≠ s.trail[j]!.natAbs - 1 := by
      intro he
      rw [he, ht.1] at hpLast
      have hz : s.trail.size = a.size + 1 := by simp [ha]
      omega
    have hb : s.trail[j]!.natAbs - 1 < s.tpos.size := by
      have hvalid := hs.valid s.trail[j]! (by simpa using getElem!_mem s.trail j (by omega))
      rw [h.posSize]
      omega
    change (s.tpos.setIfInBounds (l.natAbs - 1) s.nvars)[s.trail.pop[j]!.natAbs - 1]! = j ∧
      s.alevel[s.trail.pop[j]!.natAbs - 1]! = s.tlevel.pop[j]!
    rw [getElem!_pop_old _ _ hjold,
      getElem!_pop_old _ _ (by rw [hs.levelSize]; exact hjold),
      getElem!_setIfInBounds _ _ _ _ hb]
    simpa only [hne, ↓reduceIte] using ht

theorem backjump_go_metadata (blvl fuel : Nat) : ∀ (s : Watch.WS) (best cap : Nat),
    TrailMetadata s → StateShape s cap → TrailMetadata (Watch.backjump.go blvl s fuel best) := by
  induction fuel with
  | zero =>
    intro s best cap h hs
    exact h.frame rfl
  | succ fuel ih =>
    intro s best cap h hs
    simp only [Watch.backjump.go]
    split
    · exact h.frame rfl
    · split
      · exact h.frame rfl
      · exact ih _ _ cap (h.pop hs) (popTrail_shape hs)

theorem backjump_metadata {s : Watch.WS} {cap : Nat} (h : TrailMetadata s)
    (hs : StateShape s cap) (blvl : Nat) : TrailMetadata (Watch.backjump s blvl) :=
  backjump_go_metadata blvl s.nvars s s.nvars cap h hs

end Lynth.Sat.Proof
