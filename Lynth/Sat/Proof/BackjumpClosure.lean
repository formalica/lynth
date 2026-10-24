module

import all Lynth.Sat.Proof.PropagationProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: BackjumpClosure. -/

namespace Lynth.Sat.Proof

private theorem popTrail_prefix {s : Watch.WS} {cap : Nat} (h : StateShape s cap) :
    (Watch.popTrail s).1.trail.size ≤ s.trail.size ∧
    ∀ i, i < (Watch.popTrail s).1.trail.size →
      (Watch.popTrail s).1.trail[i]! = s.trail[i]! ∧ (Watch.popTrail s).1.tlevel[i]! = s.tlevel[i]! := by
  unfold Watch.popTrail
  dsimp only
  split
  · exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  · refine ⟨by simp, ?_⟩
    intro i hi
    have hi' : i < s.trail.size-1 := by simpa using hi
    exact ⟨getElem!_pop_old _ _ hi', getElem!_pop_old _ _ (by rw [h.levelSize]; exact hi')⟩

private theorem backjump_go_prefix (back fuel : Nat) : ∀ (s : Watch.WS) (best cap : Nat), StateShape s cap →
    (Watch.backjump.go back s fuel best).trail.size ≤ s.trail.size ∧
    ∀ i, i < (Watch.backjump.go back s fuel best).trail.size →
      (Watch.backjump.go back s fuel best).trail[i]! = s.trail[i]! ∧
      (Watch.backjump.go back s fuel best).tlevel[i]! = s.tlevel[i]! := by
  induction fuel with
  | zero => intro s best cap h; exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ fuel ih =>
    intro s best cap h
    simp only [Watch.backjump.go]
    split
    · exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
    · split
      · exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
      · have hp := popTrail_prefix h
        let u := (Watch.popTrail s).1
        let v := (Watch.popTrail s).2
        let next := if v == 0 || u.vts.size ≤ v-1 then best
          else if best == s.nvars || u.vts[best]! < u.vts[v-1]! then v-1 else best
        have hr := ih u next cap (popTrail_shape h)
        refine ⟨Nat.le_trans hr.1 hp.1, ?_⟩
        intro i hi
        have hpi := hp.2 i (Nat.lt_of_lt_of_le hi hr.1)
        have hri := hr.2 i hi
        exact ⟨hri.1.trans hpi.1, hri.2.trans hpi.2⟩

theorem backjump_prefix {s : Watch.WS} {cap : Nat} (h : StateShape s cap) (back : Nat) :
    (Watch.backjump s back).trail.size ≤ s.trail.size ∧
    ∀ i, i < (Watch.backjump s back).trail.size →
      (Watch.backjump s back).trail[i]! = s.trail[i]! ∧ (Watch.backjump s back).tlevel[i]! = s.tlevel[i]! :=
  backjump_go_prefix back s.nvars s s.nvars cap h

private theorem backjump_go_qhead (back fuel : Nat) : ∀ (s : Watch.WS) (best : Nat),
    (Watch.backjump.go back s fuel best).qhead = Nat.min s.qhead (Watch.backjump.go back s fuel best).trail.size := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro s best
    simp only [Watch.backjump.go]
    split
    · rfl
    · split
      · rfl
      · have hq : (Watch.popTrail s).1.qhead = s.qhead := by unfold Watch.popTrail; split <;> rfl
        rw [← hq]
        exact ih _ _

theorem backjump_qhead_closed {s : Watch.WS} (hs : StateShape s s.clevel) (hq : QueueCurrent s)
    (back : Nat) (hb : back < s.clevel) : (Watch.backjump s back).qhead = (Watch.backjump s back).trail.size := by
  have hnew := backjump_shape hs back
  have hp := backjump_prefix hs back
  have hle : (Watch.backjump s back).trail.size ≤ s.qhead := by
    by_cases hh : (Watch.backjump s back).trail.size ≤ s.qhead
    · exact hh
    · have hi : s.qhead < (Watch.backjump s back).trail.size := by omega
      have hold := hq.2 s.qhead (Nat.le_refl _) (Nat.lt_of_lt_of_le hi hp.1)
      have hnewbound := hnew.bound s.qhead hi
      rw [(hp.2 s.qhead hi).2, hold] at hnewbound
      omega
  have h := backjump_go_qhead back s.nvars s s.nvars
  change (Watch.backjump s back).qhead = Nat.min s.qhead (Watch.backjump s back).trail.size at h
  rw [h]
  exact Nat.min_eq_right hle

theorem backjump_sat_old {s : Watch.WS} {cap : Nat} (hs : StateShape s cap) (back : Nat)
    {l : Lit} (hl : Watch.litSat (Watch.backjump s back) l = true) :
    Watch.litSat s l = true ∧ Watch.levelOf (Watch.backjump s back) l.natAbs = Watch.levelOf s l.natAbs := by
  have hn := backjump_shape hs back
  have hin := hn.sat_in_trail hl
  obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp (show l ∈ (Watch.backjump s back).trail from by simpa using hin)
  have hp := backjump_prefix hs back
  have hli : s.trail[i]! = l := ((hp.2 i hi).1).symm.trans ((getElem!_pos (Watch.backjump s back).trail i hi).trans hei)
  have hold := hs.trail_sat (show l ∈ s.trail.toList from by
    rw [← hli]; simpa using getElem!_mem s.trail i (Nat.lt_of_lt_of_le hi hp.1))
  exact ⟨hold, levelOf_eq_of_alevel (backjump_alevel s back) (litSat_implies_isSet hold) (litSat_implies_isSet hl)⟩

theorem RawInv.backjump {cnf : CNF} {s : Watch.WS} (h : RawInv cnf s) (back : Nat) (hb : back < s.clevel) :
    RawInv cnf (Watch.backjump s back) := by
  have hf := backjump_go_static back s.nvars s s.nvars
  change (Watch.backjump s back).clauses = s.clauses ∧ (Watch.backjump s back).watches = s.watches ∧
    (Watch.backjump s back).nvars = s.nvars at hf
  have hc := backjump_clevel s back
  refine {
    shape := by rw [hc]; exact backjump_shape h.shape back
    metadata := backjump_metadata h.metadata h.shape back
    reason := backjump_reason h.reason h.shape back
    valid := by simpa only [DatabaseValid, hf.1, hf.2.2] using h.valid
    nodup := by simpa only [DatabaseNodup, hf.1] using h.nodup
    table := h.table.frame hf.1 hf.2.1 hf.2.2
    queue := ⟨by simpa only [backjump_qhead_closed h.shape h.queue back hb] using
      (Nat.le_refl (Watch.backjump s back).trail.size), ?_⟩
    nonempty := by simpa only [hf.1] using h.nonempty
    input := by simpa only [CoversInput, DatabaseHolds, hf.1] using h.input
    nvars := h.nvars.trans hf.2.2.symm
  }
  intro i hqi hi
  rw [backjump_qhead_closed h.shape h.queue back hb] at hqi
  omega

theorem BasicInv.backjump {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s) (back : Nat) (hb : back < s.clevel) :
    BasicInv cnf (Watch.backjump s back) := by
  refine ⟨h.toRawInv.backjump back hb, ?_⟩
  have hf := backjump_go_static back s.nvars s s.nvars
  change (Watch.backjump s back).clauses = s.clauses ∧ _ at hf
  intro c hc hsz
  have hc' : c < s.clauses.size := by simpa only [hf.1] using hc
  have hsz' : s.clauses[c]!.lits.size = 1 := by simpa only [hf.1] using hsz
  have hu := h.units c hc' hsz'
  have hl := backjump_low h.shape h.metadata back hu.1 (by omega)
  have hlev := levelOf_eq_of_alevel (backjump_alevel s back) (litSat_implies_isSet hu.1) (litSat_implies_isSet hl)
  have hhead := congrArg (fun cs : Array Watch.WClause => cs[c]!.lits[0]!) hf.1
  rw [hhead]
  exact ⟨hl, hlev.trans hu.2⟩

def LowUpTo (s : Watch.WS) (limit : Nat) : Prop :=
  ∀ cref, cref < limit → cref < s.clauses.size → 2 ≤ s.clauses[cref]!.lits.size → ∀ i, i < 2 → i < s.clauses[cref]!.lits.size →
    Watch.litUnsat s s.clauses[cref]!.lits[i]! = true → Watch.levelOf s s.clauses[cref]!.lits[i]!.natAbs < s.clevel →
      ∃ x ∈ s.clauses[cref]!.lits.toList, Watch.litSat s x = true ∧ Watch.levelOf s x.natAbs ≤ Watch.levelOf s s.clauses[cref]!.lits[i]!.natAbs

def SafeUpTo (s : Watch.WS) (limit : Nat) : Prop :=
  ∀ key, key < s.watches.size → ∀ w ∈ s.watches[key]!, w.cref < limit → ∀ l,
    key = Watch.widx (-l) → Watch.litUnsat s l = true → s.tpos[l.natAbs-1]! < s.qhead →
      ∃ x ∈ s.clauses[w.cref]!.lits.toList, Watch.litSat s x = true ∧ Watch.levelOf s x.natAbs ≤ Watch.levelOf s l.natAbs

theorem WatchLow.toUpTo {s : Watch.WS} (h : WatchLow s) (limit : Nat) : LowUpTo s limit :=
  fun c _ hc => h c hc

theorem WatchSafe.low {cnf : CNF} {s : Watch.WS} (h : WatchSafe s) (hb : BasicInv cnf s) : WatchLow s := by
  intro c hc h2 i hi2 hi hf hlev
  have hv := hb.valid.atIndex hc hi
  have hk : Watch.widx (-s.clauses[c]!.lits[i]!) < s.watches.size := by
    rw [hb.table.size]; exact widx_lt (by simpa using hv.1) (by simpa using hv.2)
  obtain ⟨w, hw, hwc⟩ := hb.table.cover hc h2 i hi2 hk
  have hh := h _ hk w hw _ rfl hf (below_current_processed hb.shape hb.metadata hb.queue hf hlev)
  rwa [hwc] at hh

theorem WatchTable.watched_literal {s : Watch.WS} (h : WatchTable s) (hv : DatabaseValid s)
    {key : Nat} (hk : key < s.watches.size) {w : Watch.Watcher} (hw : w ∈ s.watches[key]!)
    {l : Lit} (hl : Watch.litUnsat s l = true) (he : key = Watch.widx (-l)) :
    ∃ i, i < 2 ∧ i < s.clauses[w.cref]!.lits.size ∧ l = s.clauses[w.cref]!.lits[i]! := by
  have href := h.refs _ (getElem!_mem _ _ hk) w (by simpa using hw)
  have hlv := (litSat_iff s (-l)).mp (by rwa [← litUnsat_eq_neg_sat])
  have hlz : -l ≠ 0 := by intro hh; simp [hh] at hlv
  have hhead : ∀ i, i < 2 → key = Watch.widx (-s.clauses[w.cref]!.lits[i]!) → l = s.clauses[w.cref]!.lits[i]! := by
    intro i hi hh
    have hv' := hv.atIndex href.1 (show i < s.clauses[w.cref]!.lits.size by omega)
    have hz : -s.clauses[w.cref]!.lits[i]! ≠ 0 := by
      intro he
      have ha := congrArg Int.natAbs he
      simp only [Int.natAbs_neg, Int.natAbs_zero] at ha
      omega
    have heq := widx_injective hlz hz (he.symm.trans hh)
    simpa using congrArg Neg.neg heq
  rcases h.heads hk hw with h0 | h1
  · exact ⟨0, by decide, by omega, hhead 0 (by decide) h0⟩
  · exact ⟨1, by decide, by omega, hhead 1 (by decide) h1⟩

theorem LowUpTo.backjump_safe {cnf : CNF} {s : Watch.WS} {limit : Nat} (h : LowUpTo s limit)
    (hb : RawInv cnf s) (back : Nat) (hback : back < s.clevel) : SafeUpTo (Watch.backjump s back) limit := by
  let t := Watch.backjump s back
  have ht : RawInv cnf t := hb.backjump back hback
  have hf := backjump_go_static back s.nvars s s.nvars
  change t.clauses = s.clauses ∧ t.watches = s.watches ∧ t.nvars = s.nvars at hf
  change SafeUpTo t limit
  intro key hk w hw hwlim l he hl _
  have hls : Watch.litSat t (-l) = true := by rwa [← litUnsat_eq_neg_sat]
  have hpre : Watch.litSat s (-l) = true ∧ Watch.levelOf t l.natAbs = Watch.levelOf s l.natAbs := by
    simpa only [Int.natAbs_neg] using backjump_sat_old hb.shape back hls
  have hfalse : Watch.litUnsat s l = true := by rw [litUnsat_eq_neg_sat]; exact hpre.1
  have hk' : key < s.watches.size := by simpa only [hf.2.1] using hk
  have hw' : w ∈ s.watches[key]! := by simpa only [hf.2.1] using hw
  obtain ⟨i, hi2, hi, hli⟩ := hb.table.watched_literal hb.valid hk' hw' hfalse he
  have href := hb.table.refs _ (getElem!_mem _ _ hk') w (by simpa using hw')
  have hbound := ht.metadata.false_level_bound ht.shape hl
  have hlev : Watch.levelOf s l.natAbs < s.clevel := by
    have hcur : t.clevel = back := backjump_clevel s back
    omega
  obtain ⟨x, hx, hxs, hxl⟩ := h w.cref hwlim href.1 href.2 i hi2 hi (by rwa [← hli]) (by rwa [← hli])
  have hxl' : Watch.levelOf s x.natAbs ≤ back := by rw [← hli] at hxl; have hcur : t.clevel = back := backjump_clevel s back; omega
  have hxt := backjump_low hb.shape hb.metadata back hxs hxl'
  have hxlev := levelOf_eq_of_alevel (backjump_alevel s back) (litSat_implies_isSet hxs) (litSat_implies_isSet hxt)
  refine ⟨x, by simpa only [hf.1] using hx, hxt, ?_⟩
  rw [hxlev, hpre.2, hli]
  exact hxl

theorem SafeUpTo.enq {cnf : CNF} {s t : Watch.WS} {limit : Nat}
    (h : SafeUpTo s limit) (hb : RawInv cnf s)
    {l : Lit} {r : Option Nat} (he : Watch.enqLit s l r s.clevel = (t, true)) : SafeUpTo t limit := by
  have hf := enqLit_frame s l r s.clevel
  rw [he] at hf
  dsimp only at hf
  intro key hk w hw hlim x hx hfalse hpos
  have hpre := enqLit_processed_false hb.shape hb.metadata hb.queue.1 he hfalse hpos
  obtain ⟨y, hy, hys, hyl⟩ := h key (by simpa only [hf.2.2.2] using hk) w
    (by simpa only [hf.2.2.2] using hw) hlim x hx hpre.1 hpre.2.1
  have hys' := enqLit_old_sat hb.shape hb.metadata he hys
  exact ⟨y, by simpa only [hf.1] using hy, hys'.1, by rw [hys'.2, hpre.2.2]; exact hyl⟩

theorem WatchLow.backjump_safe {cnf : CNF} {s : Watch.WS} (h : WatchLow s) (hb : BasicInv cnf s)
    (back : Nat) (hback : back < s.clevel) : WatchSafe (Watch.backjump s back) := by
  have hh := (h.toUpTo s.clauses.size).backjump_safe hb.toRawInv back hback
  have hf := backjump_go_static back s.nvars s s.nvars
  change (Watch.backjump s back).clauses = s.clauses ∧ _ at hf
  intro key hk w hw l he hl hp
  have hr := (hb.backjump back hback).table.refs _ (getElem!_mem _ _ hk) w (by simpa using hw)
  exact hh key hk w hw (by rw [← hf.1]; exact hr.1) l he hl hp

end Lynth.Sat.Proof
