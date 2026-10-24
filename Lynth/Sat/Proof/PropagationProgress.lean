module

import all Lynth.Sat.Proof.VisitProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: PropagationProgress. -/

namespace Lynth.Sat.Proof

structure LiteralPost (cnf : CNF) (s t : Watch.WS) (po : Watch.POut) : Prop where
  inv : BasicInv cnf t
  frame : OpFrame s t
  queue : t.qhead = s.qhead
  status : match po with
    | .ok => WatchSafe t
    | .conflict c => c < t.clauses.size ∧ (∀ l ∈ t.clauses[c]!.lits.toList, Watch.litUnsat t l = true) ∧ WatchLow t
    | .stuck => False

theorem BasicInv.watch_key {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hp : Watch.litSat s p = true) : Watch.widx p < s.watches.size := by
  have hvalid := (litSat_iff s p).mp hp
  rw [h.table.size]
  exact widx_lt hvalid.1 (by rw [← h.shape.assignSize]; exact hvalid.2.1)

theorem propLit_eventual {cnf : CNF} (s : Watch.WS) (p : Int) (j : Nat)
    (hb : BasicInv cnf s) (hs : WatchSafeAt s p j) (hp : Watch.litSat s p = true)
    (hl : Watch.levelOf s p.natAbs = s.clevel) :
    ∃ t po threshold, LiteralPost cnf s t po ∧
      ∀ fuel, threshold ≤ fuel → ∃ rest, Watch.propLit s p j fuel = (t, po, rest) := by
  have ho := hb.watch_key hp
  have hg : s.watches.getD (Watch.widx p) #[] = s.watches[Watch.widx p]! :=
    (Array.getElem_eq_getD (xs := s.watches) (i := Watch.widx p) (h := ho) #[]).symm.trans
      (getElem!_pos s.watches (Watch.widx p) ho).symm
  by_cases hj : j < s.watches[Watch.widx p]!.size
  · have hv := visitWatch_progress hb hs hp hl (hb.watch_key hp) hj
    cases he : Watch.visitWatch s p j with
    | mk t vr =>
      rw [he] at hv
      cases vr with
      | adv =>
        have hlen : t.watches[Watch.widx p]!.size = s.watches[Watch.widx p]!.size := hv.progress.1
        have hp' := hv.frame.oldSat p hp
        have hlev : Watch.levelOf t p.natAbs = t.clevel := hp'.2.trans (hl.trans hv.frame.clevel.symm)
        obtain ⟨u, po, n, hpost, hstable⟩ := propLit_eventual t p (j+1) hv.inv hv.progress.2 hp'.1 hlev
        refine ⟨u, po, n+1, ⟨hpost.inv, hv.frame.trans hpost.frame, hpost.queue.trans hv.queue, hpost.status⟩, ?_⟩
        intro fuel hf
        cases fuel with
        | zero => omega
        | succ fuel =>
          obtain ⟨rest, hr⟩ := hstable fuel (by omega)
          refine ⟨rest, ?_⟩
          simp only [Watch.propLit, hg]
          rw [ite_eq_left hj, he]
          exact hr
      | stay =>
        have hlen : t.watches[Watch.widx p]!.size + 1 = s.watches[Watch.widx p]!.size := hv.progress.1
        have hp' := hv.frame.oldSat p hp
        have hlev : Watch.levelOf t p.natAbs = t.clevel := hp'.2.trans (hl.trans hv.frame.clevel.symm)
        obtain ⟨u, po, n, hpost, hstable⟩ := propLit_eventual t p j hv.inv hv.progress.2 hp'.1 hlev
        refine ⟨u, po, n+1, ⟨hpost.inv, hv.frame.trans hpost.frame, hpost.queue.trans hv.queue, hpost.status⟩, ?_⟩
        intro fuel hf
        cases fuel with
        | zero => omega
        | succ fuel =>
          obtain ⟨rest, hr⟩ := hstable fuel (by omega)
          refine ⟨rest, ?_⟩
          simp only [Watch.propLit, hg]
          rw [ite_eq_left hj, he]
          exact hr
      | conflict c =>
        have hp' := hv.frame.oldSat p hp
        have hlev : Watch.levelOf t p.natAbs = t.clevel := hp'.2.trans (hl.trans hv.frame.clevel.symm)
        have hlow := hv.progress.2.2.low hv.inv.shape hv.inv.metadata hv.inv.queue hv.inv.table hv.inv.valid hp'.1 hlev
        refine ⟨t, .conflict c, 1, ⟨hv.inv, hv.frame, hv.queue, hv.progress.1, hv.progress.2.1, hlow⟩, ?_⟩
        intro fuel hf
        cases fuel with
        | zero => omega
        | succ fuel =>
          refine ⟨fuel, ?_⟩
          simp only [Watch.propLit, hg]
          rw [ite_eq_left hj, he]
  · refine ⟨s, .ok, 1, ⟨hb, OpFrame.refl _, rfl, hs.toSafe (by omega)⟩, ?_⟩
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨fuel, ?_⟩
      simp only [Watch.propLit, hg]
      rw [ite_eq_right hj]
termination_by s.watches[Watch.widx p]!.size - j
  decreasing_by all_goals omega

structure LoopPost (cnf : CNF) (s t : Watch.WS) (po : Watch.POut) : Prop where
  inv : BasicInv cnf t
  frame : OpFrame s t
  status : match po with
    | .ok => WatchSafe t ∧ t.qhead = t.trail.size
    | .conflict c => c < t.clauses.size ∧ (∀ l ∈ t.clauses[c]!.lits.toList, Watch.litUnsat t l = true) ∧ WatchLow t
    | .stuck => False

theorem propLoop_eventual {cnf : CNF} (s : Watch.WS) (hb : BasicInv cnf s) (hs : WatchSafe s) :
    ∃ t po threshold, LoopPost cnf s t po ∧
      ∀ fuel, threshold ≤ fuel → ∃ rest, Watch.propLoop s fuel = (t, po, rest) := by
  by_cases hq : s.qhead < s.trail.size
  · let u := {s with qhead := s.qhead+1}
    have hu : BasicInv cnf u := hb.advance_queue hq
    have hsu : WatchSafeAt u s.trail[s.qhead]! 0 := hs.advance_queue hb hq
    have hp := hb.pending_level hq
    have huf : OpFrame s u := ⟨ClausesEquiv.refl _, rfl, rfl, Nat.le_refl _, fun _ hh => ⟨hh, rfl⟩⟩
    obtain ⟨t, po, n, hpost, hstable⟩ := propLit_eventual u s.trail[s.qhead]! 0 hu hsu hp.1 hp.2
    cases po with
    | stuck => exact False.elim hpost.status
    | conflict c =>
      refine ⟨t, .conflict c, n+1, ⟨hpost.inv, huf.trans hpost.frame, hpost.status⟩, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ fuel =>
        obtain ⟨rest, hr⟩ := hstable fuel (by omega)
        refine ⟨fuel, ?_⟩
        simp only [Watch.propLoop]
        rw [ite_eq_left hq, hr]
    | ok =>
      have hqeq : t.qhead = s.qhead+1 := hpost.queue
      have hn : t.nvars = s.nvars := hpost.frame.nvars
      have hbound : t.qhead ≤ s.nvars := by
        have htl := hpost.inv.shape.length_le
        have hqt := hpost.inv.queue.1
        omega
      obtain ⟨v, po, m, hloop, hloopStable⟩ := propLoop_eventual t hpost.inv hpost.status
      refine ⟨v, po, Nat.max n m + 1, ⟨hloop.inv, (huf.trans hpost.frame).trans hloop.frame, hloop.status⟩, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hnf : n ≤ fuel := by have hh : n ≤ Nat.max n m := Nat.le_max_left n m; omega
        have hmf : m ≤ fuel := by have hh : m ≤ Nat.max n m := Nat.le_max_right n m; omega
        obtain ⟨rest, hr⟩ := hstable fuel hnf
        obtain ⟨rest', hr'⟩ := hloopStable fuel hmf
        refine ⟨rest', ?_⟩
        simp only [Watch.propLoop]
        rw [ite_eq_left hq, hr]
        exact hr'
  · have hqe : s.qhead = s.trail.size := by have hh := hb.queue.1; omega
    refine ⟨s, .ok, 1, ⟨hb, OpFrame.refl _, hs, hqe⟩, ?_⟩
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨fuel, ?_⟩
      simp only [Watch.propLoop]
      rw [ite_eq_right hq]
termination_by s.nvars - s.qhead
  decreasing_by omega

end Lynth.Sat.Proof
