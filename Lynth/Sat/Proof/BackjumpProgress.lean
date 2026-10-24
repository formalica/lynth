module

import all Lynth.Sat.Proof.ReasonInvariant
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: BackjumpProgress. -/

namespace Lynth.Sat.Proof

theorem litUnset_eq_not_isSet (s : Watch.WS) (l : Lit) :
    Watch.litUnset s l = !Watch.isSet s l.natAbs := by
  by_cases hset : Watch.isSet s l.natAbs = true
  · rw [hset, Bool.not_true]
    apply Bool.eq_false_iff.mpr
    intro hu
    simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hset
    simp only [Watch.litUnset, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
    rcases hu with (hz | hb) | hv
    · exact hset.1.1 hz
    · omega
    · have hlt := hset.2
      change (s.assign[l.natAbs - 1]!).toNat < (2 : UInt8).toNat at hlt
      change (2 : UInt8).toNat ≤ (s.assign[l.natAbs - 1]!).toNat at hv
      omega
  · have hs : Watch.isSet s l.natAbs = false := Bool.eq_false_iff.mpr hset
    rw [hs, Bool.not_false]
    cases hu : Watch.litUnset s l with
    | true => rfl
    | false =>
      have hsat : Watch.litSat s l = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        exact hset (litSat_implies_isSet hh)
      have hun := litUnsat_of_not_sat_not_unset hsat hu
      rw [litUnsat_eq_neg_sat] at hun
      have hh := litSat_implies_isSet hun
      rw [Int.natAbs_neg] at hh
      simp [hs] at hh

theorem TrailMetadata.sat_level_bound {s : Watch.WS} {cap : Nat} (hm : TrailMetadata s)
    (hs : StateShape s cap) {l : Lit} (hl : Watch.litSat s l = true) :
    Watch.levelOf s l.natAbs ≤ cap := by
  obtain ⟨i, hi, _, _, hlev⟩ := hm.position hs hl
  rw [hlev]
  exact hs.bound i hi

theorem TrailMetadata.false_level_bound {s : Watch.WS} {cap : Nat} (hm : TrailMetadata s)
    (hs : StateShape s cap) {l : Lit} (hl : Watch.litUnsat s l = true) :
    Watch.levelOf s l.natAbs ≤ cap := by
  rw [litUnsat_eq_neg_sat] at hl
  simpa only [Int.natAbs_neg] using hm.sat_level_bound hs hl

theorem TrailMetadata.set_level_bound {s : Watch.WS} {cap : Nat} (hm : TrailMetadata s)
    (hs : StateShape s cap) {v : Nat} (hv : Watch.isSet s v = true) : Watch.levelOf s v ≤ cap := by
  have h := hv
  simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨l, hl, he⟩ := hs.cover v (by omega) (by rw [← hs.assignSize]; omega) h.2
  have hb := hm.sat_level_bound hs (hs.trail_sat hl)
  simpa only [he] using hb

private def BackStatic (s : Watch.WS) := (s.clauses, s.watches, s.nvars, s.alevel, s.reason)

private theorem popTrail_backStatic (s : Watch.WS) : BackStatic (Watch.popTrail s).1 = BackStatic s := by
  unfold Watch.popTrail
  split <;> rfl

private theorem backjump_go_backStatic (blvl fuel : Nat) : ∀ (s : Watch.WS) (best : Nat),
    BackStatic (Watch.backjump.go blvl s fuel best) = BackStatic s := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro s best
    simp only [Watch.backjump.go]
    split
    · rfl
    · split
      · rfl
      · exact (ih _ _).trans (popTrail_backStatic s)

theorem backjump_alevel (s : Watch.WS) (blvl : Nat) : (Watch.backjump s blvl).alevel = s.alevel := by
  have h := backjump_go_backStatic blvl s.nvars s s.nvars
  simp only [BackStatic, Prod.mk.injEq] at h
  exact h.2.2.2.1

theorem levelOf_eq_of_alevel {s t : Watch.WS} {v : Nat} (he : t.alevel = s.alevel)
    (hs : Watch.isSet s v = true) (ht : Watch.isSet t v = true) :
    Watch.levelOf t v = Watch.levelOf s v := by simp [Watch.levelOf, he, hs, ht]

theorem StateShape.back_level {s : Watch.WS} {cap : Nat} (hs : StateShape s cap)
    (hm : TrailMetadata s) {l : Lit} (hl : s.trail.back? = some l) :
    Watch.levelOf s l.natAbs = s.tlevel.back! := by
  obtain ⟨a, ha⟩ := Array.back?_eq_some_iff.mp hl
  have hi : a.size < s.trail.size := by simp [ha]
  have ht : s.trail[a.size]! = l := by rw [ha, getElem!_push_last]
  have he := (hm.entry a.size hi).2
  rw [ht] at he
  have hset : Watch.isSet s l.natAbs = true := litSat_implies_isSet (hs.trail_sat (by simp [ha]))
  have hidx : a.size = s.tlevel.size - 1 := by rw [hs.levelSize, ha]; simp
  simpa only [Watch.levelOf, hset, ↓reduceIte, hidx, Array.back!] using he

theorem popTrail_other_sat {s : Watch.WS} {l x : Lit}
    (hl : Watch.litSat s l = true) (hb : s.trail.back? = some x)
    (hne : x.natAbs ≠ l.natAbs) : Watch.litSat (Watch.popTrail s).1 l = true := by
  unfold Watch.popTrail
  rw [hb]
  dsimp only
  split
  · exact hl
  · rename_i hvalid
    have hv := hvalid
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hv
    have hls := (litSat_iff s l).mp hl
    apply (litSat_iff _ l).mpr
    refine ⟨hls.1, by simpa using hls.2.1, ?_⟩
    change (s.assign.set! (x.natAbs - 1) (s.assign[x.natAbs - 1]! + 2))[l.natAbs - 1]! = phase l
    have hidx : x.natAbs - 1 ≠ l.natAbs - 1 := by omega
    rw [ByteArray.getElem!_set!_ne _ _ _ _ hidx]
    exact hls.2.2

private theorem backjump_go_low (blvl fuel : Nat) : ∀ (s : Watch.WS) (best cap : Nat),
    StateShape s cap → TrailMetadata s → ∀ l, Watch.litSat s l = true →
    Watch.levelOf s l.natAbs ≤ blvl → Watch.litSat (Watch.backjump.go blvl s fuel best) l = true := by
  induction fuel with
  | zero => intro s best cap hs hm l hl hlev; exact hl
  | succ fuel ih =>
    intro s best cap hs hm l hl hlev
    simp only [Watch.backjump.go]
    split
    · exact hl
    · rename_i x hx
      split
      · exact hl
      · rename_i hlast
        have hne : x.natAbs ≠ l.natAbs := by
          intro he
          have hxl := hs.back_level hm hx
          rw [he] at hxl
          omega
        have hl' := popTrail_other_sat hl hx hne
        have hstatic := popTrail_backStatic s
        simp only [BackStatic, Prod.mk.injEq] at hstatic
        have hlevel' := levelOf_eq_of_alevel hstatic.2.2.2.1
          (litSat_implies_isSet hl) (litSat_implies_isSet hl')
        exact ih _ _ cap (popTrail_shape hs) (hm.pop hs) l hl' (by rw [hlevel']; exact hlev)

theorem backjump_low {s : Watch.WS} {cap : Nat} (hs : StateShape s cap)
    (hm : TrailMetadata s) (blvl : Nat) {l : Lit} (hl : Watch.litSat s l = true)
    (hlev : Watch.levelOf s l.natAbs ≤ blvl) :
    Watch.litSat (Watch.backjump s blvl) l = true :=
  backjump_go_low blvl s.nvars s s.nvars cap hs hm l hl hlev

theorem backjump_high_unset {s : Watch.WS} {cap : Nat} (hs : StateShape s cap)
    (hm : TrailMetadata s) (blvl : Nat) {l : Lit} (hl : Watch.litSat s l = true)
    (hlev : blvl < Watch.levelOf s l.natAbs) :
    Watch.litUnset (Watch.backjump s blvl) l = true := by
  rw [litUnset_eq_not_isSet]
  have hs' := backjump_shape hs blvl
  have hm' := backjump_metadata hm hs blvl
  have hfalse : Watch.isSet (Watch.backjump s blvl) l.natAbs = false := by
    apply Bool.eq_false_iff.mpr
    intro hset
    have hbound := hm'.set_level_bound hs' hset
    have he := levelOf_eq_of_alevel (backjump_alevel s blvl) (litSat_implies_isSet hl) hset
    omega
  simp [hfalse]

end Lynth.Sat.Proof
