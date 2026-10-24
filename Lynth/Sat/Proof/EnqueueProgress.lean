module

import all Lynth.Sat.Proof.RawBasics
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: EnqueueProgress. -/

namespace Lynth.Sat.Proof

theorem enqLit_static {s : Watch.WS} {cap : Nat} (hs : StateShape s cap) (l : Lit) (r : Option Nat) (level : Nat) :
    let t := (Watch.enqLit s l r level).1
    t.qhead = s.qhead ∧ s.trail.size ≤ t.trail.size ∧
      ∀ i, i < s.trail.size → t.trail[i]! = s.trail[i]! ∧ t.tlevel[i]! = s.tlevel[i]! := by
  dsimp only
  unfold Watch.enqLit
  dsimp only
  split
  · exact ⟨rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  · split
    · exact ⟨rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
    · refine ⟨rfl, by simp, ?_⟩
      intro i hi
      constructor
      · exact getElem!_push_old _ _ _ hi
      · exact getElem!_push_old _ _ _ (by rw [hs.levelSize]; exact hi)

/-- Existing assignments, their polarity, and their levels survive enqueueing. -/
theorem enqLit_old_sat {s t : Watch.WS} {cap level : Nat}
    (hs : StateShape s cap) (hm : TrailMetadata s) {l : Lit} {r : Option Nat}
    (he : Watch.enqLit s l r level = (t, true)) {x : Lit} (hx : Watch.litSat s x = true) :
    Watch.litSat t x = true ∧ Watch.levelOf t x.natAbs = Watch.levelOf s x.natAbs := by
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hv
    split at he
    · have ht : s = t := by injection he
      subst t
      exact ⟨hx, rfl⟩
    · rename_i hu
      have hxv := (litSat_iff s x).mp hx
      have hv' := hv
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hv'
      have hne : l.natAbs - 1 ≠ x.natAbs - 1 := by
        intro hh
        have habs : l.natAbs = x.natAbs := by omega
        exact hu (by rw [habs]; exact litSat_implies_isSet hx)
      have ht := congrArg Prod.fst he
      dsimp only at ht
      rw [← ht]
      let ss : Watch.WS := {s with
          assign := s.assign.set! (l.natAbs-1) (phase l),
          alevel := s.alevel.setIfInBounds (l.natAbs-1) level,
          reason := s.reason.setIfInBounds (l.natAbs-1) r,
          tpos := s.tpos.setIfInBounds (l.natAbs-1) s.trail.size,
          trail := s.trail.push l, tlevel := s.tlevel.push level}
      change Watch.litSat ss x = true ∧ Watch.levelOf ss x.natAbs = Watch.levelOf s x.natAbs
      have hxs : Watch.litSat ss x = true := by
        apply (litSat_iff ss x).mpr
        exact ⟨hxv.1, by simpa [ss] using hxv.2.1, by
          change (s.assign.set! _ _)[x.natAbs - 1]! = _
          rw [ByteArray.getElem!_set!_ne _ _ _ _ hne]
          exact hxv.2.2⟩
      refine ⟨hxs, ?_⟩
      simp only [Watch.levelOf, litSat_implies_isSet hx, litSat_implies_isSet hxs, ↓reduceIte]
      change (s.alevel.setIfInBounds (l.natAbs - 1) level)[x.natAbs - 1]! = _
      rw [getElem!_setIfInBounds _ _ _ _ (by rw [hm.levelSize, ← hs.assignSize]; omega), ite_eq_right hne]

/-- A newly assigned variable is at the queue's end, never in its processed prefix. -/
theorem enqLit_processed_false {s t : Watch.WS} {cap level : Nat}
    (hs : StateShape s cap) (hm : TrailMetadata s) (hq : s.qhead ≤ s.trail.size)
    {l : Lit} {r : Option Nat} (he : Watch.enqLit s l r level = (t, true))
    {x : Lit} (hx : Watch.litUnsat t x = true) (hp : t.tpos[x.natAbs - 1]! < t.qhead) :
    Watch.litUnsat s x = true ∧ s.tpos[x.natAbs - 1]! < s.qhead ∧
      Watch.levelOf t x.natAbs = Watch.levelOf s x.natAbs := by
  have hst := enqLit_static hs l r level
  rw [he] at hst
  dsimp only at hst
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hv
    split at he
    · have ht : s = t := by injection he
      subst t
      exact ⟨hx, hp, rfl⟩
    · rename_i hu
      have ht := congrArg Prod.fst he
      dsimp only at ht
      rw [← ht] at hx hp ⊢
      have hxf := (litSat_iff _ (-x)).mp (by rwa [← litUnsat_eq_neg_sat])
      simp only [Int.natAbs_neg, ByteArray.size_set!] at hxf
      have hb : x.natAbs - 1 < s.tpos.size := by rw [hm.posSize, ← hs.assignSize]; omega
      have hne : l.natAbs - 1 ≠ x.natAbs - 1 := by
        intro hh
        change (s.tpos.setIfInBounds (l.natAbs-1) s.trail.size)[x.natAbs-1]! < s.qhead at hp
        rw [getElem!_setIfInBounds _ _ _ _ hb, ite_eq_left hh] at hp
        omega
      have hxs : Watch.litUnsat s x = true := by
        rw [litUnsat_eq_neg_sat]
        apply (litSat_iff _ (-x)).mpr
        refine ⟨by simpa using hxf.1, by simpa using hxf.2.1, ?_⟩
        have hxbyte := hxf.2.2
        change (s.assign.set! (l.natAbs-1) (phase l))[x.natAbs-1]! = phase (-x) at hxbyte
        rw [ByteArray.getElem!_set!_ne _ _ _ _ hne] at hxbyte
        simpa only [Int.natAbs_neg] using hxbyte
      have hp' : s.tpos[x.natAbs - 1]! < s.qhead := by
        change (s.tpos.setIfInBounds (l.natAbs-1) s.trail.size)[x.natAbs-1]! < s.qhead at hp
        rwa [getElem!_setIfInBounds _ _ _ _ hb, ite_eq_right hne] at hp
      refine ⟨hxs, hp', ?_⟩
      have hxset := litSat_implies_isSet (show Watch.litSat s (-x) = true by rwa [← litUnsat_eq_neg_sat])
      have htsetsat := hx
      rw [litUnsat_eq_neg_sat] at htsetsat
      have htset := litSat_implies_isSet htsetsat
      simp only [Int.natAbs_neg] at hxset htset
      simp only [Watch.levelOf, hxset, htset, ↓reduceIte]
      change (s.alevel.setIfInBounds (l.natAbs-1) level)[x.natAbs-1]! = s.alevel[x.natAbs-1]!
      rw [getElem!_setIfInBounds _ _ _ _ (by rw [hm.levelSize, ← hs.assignSize]; omega), ite_eq_right hne]

end Lynth.Sat.Proof
