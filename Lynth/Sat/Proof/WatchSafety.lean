module

import all Lynth.Sat.Proof.LowWatchProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: WatchSafety. -/

namespace Lynth.Sat.Proof

theorem widx_not_false {s : Watch.WS} {p l : Lit} (hp : Watch.litSat s p = true)
    (hl : l ≠ 0) (hf : Watch.litUnsat s l ≠ true) : Watch.widx p ≠ Watch.widx (-l) := by
  intro he
  have hpz : p ≠ 0 := by intro he; have hv := (litSat_iff s p).mp hp; simp [he] at hv
  have heq : p = -l := widx_injective hpz (by simpa using hl) he
  apply hf
  rw [litUnsat_eq_neg_sat, ← heq]
  exact hp

theorem relocated_eq (s : Watch.WS) (p : Int) (j k : Nat)
    (hc : s.watches[Watch.widx p]![j]!.cref < s.clauses.size) (hk2 : 2 ≤ k)
    (hk : k < s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.size) :
    let w := s.watches[Watch.widx p]![j]!
    let m := Watch.visitWatch.moveWatch s w.cref p k
    relocated s p j k = {m with watches :=
      (s.watches.modify (Watch.widx p) (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify (Watch.widx (-s.clauses[w.cref]!.lits[k]!)) (·.push w)} := by
  dsimp only
  unfold relocated
  dsimp only
  rw [(moveWatch_heads s _ p k hc hk2 hk).1]
  rfl

private theorem relocation_prefix (ws : Array (Array Watch.Watcher)) (oldKey newKey j key i : Nat)
    (hk : key < ws.size) (hne : key ≠ newKey) (hr : key ≠ oldKey ∨ i < j)
    (hi : i < ((ws.modify oldKey (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify newKey
      (·.push ws[oldKey]![j]!))[key]!.size) :
    i < ws[key]!.size ∧
      ((ws.modify oldKey (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify newKey
        (·.push ws[oldKey]![j]!))[key]![i]! = ws[key]![i]! := by
  rw [getElem!_modify _ _ _ _ (by simpa using hk), ite_eq_right (Ne.symm hne),
    getElem!_modify _ _ _ _ hk] at hi ⊢
  by_cases he : oldKey = key
  · simp only [he, ↓reduceIte] at hi ⊢
    have hij : i < j := by rcases hr with hh | hh; exact False.elim (hh he.symm); exact hh
    have hpop : i < ws[key]!.size - 1 := by simpa using hi
    refine ⟨by omega, ?_⟩
    rw [getElem!_pop_old _ _ (by simpa using hpop),
      getElem!_setIfInBounds _ _ _ _ (by omega), ite_eq_right (by omega)]
  · simp only [he, ↓reduceIte] at hi ⊢
    exact ⟨hi, by trivial⟩

theorem WatchSafeAt.clauses {s : Watch.WS} (h : WatchSafeAt s p j) (hr : WatchRefs s)
    (cs : Array Watch.WClause) (hc : ClausesEquiv cs s.clauses) :
    WatchSafeAt {s with clauses := cs} p j := by
  intro key hk i hi hp l he hf hpos
  have hsat := h key hk i hi hp l he hf hpos
  obtain ⟨x, hx, hxs, hxl⟩ := hsat
  have href := hr _ (getElem!_mem _ _ hk) _ (getElem!_mem _ _ hi)
  have hcc : s.watches[key]![i]!.cref < cs.size := by rw [hc.1]; exact href.1
  exact ⟨x, ((hc.2 _ hcc).1 _).mpr hx, hxs, hxl⟩

theorem WatchSafeAt.relocate {cnf : CNF} {s : Watch.WS} (h : WatchSafeAt s p j)
    (hb : BasicInv cnf s) (hp : Watch.litSat s p = true) (ho : Watch.widx p < s.watches.size)
    (hj : j < s.watches[Watch.widx p]!.size) (k : Nat) (hk2 : 2 ≤ k)
    (hk : k < s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.size)
    (hnew : Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[k]! ≠ true) :
    WatchSafeAt (relocated s p j k) p j := by
  let w := s.watches[Watch.widx p]![j]!
  let newLit := s.clauses[w.cref]!.lits[k]!
  let newKey := Watch.widx (-newLit)
  let m := Watch.visitWatch.moveWatch s w.cref p k
  have href := hb.table.refs _ (getElem!_mem _ _ ho) w (getElem!_mem _ _ hj)
  have hv := hb.valid.atIndex href.1 hk
  have hnz : newLit ≠ 0 := by
    intro he
    have hh : 0 < newLit.natAbs := hv.1
    simp [he] at hh
  have hnk : Watch.widx p ≠ newKey := widx_not_false hp hnz hnew
  have hrel := relocated_eq s p j k href.1 hk2 hk
  have hdb := moveWatch_clause_equiv s w.cref p k
  rw [hrel]
  intro key hkey i hi hprefix l he hf hpos
  have hkey' : key < s.watches.size := by simpa only [Array.size_modify] using hkey
  change Watch.litUnsat s l = true at hf
  change s.tpos[l.natAbs-1]! < s.qhead at hpos
  by_cases hkn : key = newKey
  · have hlv := (litSat_iff s (-l)).mp (by rwa [← litUnsat_eq_neg_sat])
    have hlz : -l ≠ 0 := by intro hh; simp [hh] at hlv
    have hln : -l = -newLit := widx_injective hlz (by simpa using hnz) (he.symm.trans hkn)
    have hln' : l = newLit := by simpa using congrArg Neg.neg hln
    have hh : Watch.litUnsat s newLit = true := by rw [← hln']; exact hf
    exact False.elim (hnew hh)
  · have hpr := relocation_prefix s.watches (Watch.widx p) newKey j key i hkey' hkn hprefix hi
    obtain ⟨x, hx, hxs, hxl⟩ := h key hkey' i hpr.1 hprefix l he hf hpos
    have href' := hb.table.refs _ (getElem!_mem _ _ hkey') _ (getElem!_mem _ _ hpr.1)
    have hcc : s.watches[key]![i]!.cref < m.clauses.size := by rw [hdb.1]; exact href'.1
    change ∃ x ∈ m.clauses[((s.watches.modify (Watch.widx p) (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify
      newKey (·.push w))[key]![i]!.cref]!.lits.toList, Watch.litSat s x = true ∧ Watch.levelOf s x.natAbs ≤ Watch.levelOf s l.natAbs
    rw [hpr.2]
    exact ⟨x, ((hdb.2 _ hcc).1 _).mpr hx, hxs, hxl⟩

theorem WatchSafeAt.advance {s : Watch.WS} (h : WatchSafeAt s p j)
    (hp : Watch.litSat s p = true) (hl : Watch.levelOf s p.natAbs = s.clevel)
    (hw : ∃ x ∈ s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.toList,
      Watch.litSat s x = true ∧ Watch.levelOf s x.natAbs ≤ s.clevel) : WatchSafeAt s p (j+1) := by
  intro key hk i hi hprefix l he hf hpos
  by_cases hki : key ≠ Watch.widx p ∨ i < j
  · exact h key hk i hi hki l he hf hpos
  · have hkey : key = Watch.widx p := by
      by_cases heq : key = Watch.widx p
      · exact heq
      · exact False.elim (hki (Or.inl heq))
    have hij : i = j := by rcases hprefix with hh | hh; exact False.elim (hh hkey); by_cases hi' : i < j; exact False.elim (hki (Or.inr hi')); omega
    rw [hkey] at hk hi he ⊢
    subst i
    have hpz : p ≠ 0 := by intro hh; have h := (litSat_iff s p).mp hp; simp [hh] at h
    have hlv := (litSat_iff s (-l)).mp (by rwa [← litUnsat_eq_neg_sat])
    have hlz : -l ≠ 0 := by intro hh; simp [hh] at hlv
    have heq : p = -l := widx_injective hpz hlz he
    have habs : p.natAbs = l.natAbs := by simpa using congrArg Int.natAbs heq
    obtain ⟨x, hx, hxs, hxl⟩ := hw
    exact ⟨x, hx, hxs, by rw [← habs, hl]; exact hxl⟩

theorem BasicInv.advance_queue {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hq : s.qhead < s.trail.size) : BasicInv cnf {s with qhead := s.qhead+1} := by
  apply h.qhead
  change s.qhead+1 ≤ s.trail.size ∧ ∀ i, s.qhead+1 ≤ i → i < s.trail.size → s.tlevel[i]! = s.clevel
  refine ⟨by omega, ?_⟩
  intro i hi hib
  exact h.queue.2 i (by omega) hib

theorem WatchSafe.advance_queue {cnf : CNF} {s : Watch.WS} (h : WatchSafe s)
    (hb : BasicInv cnf s) (hq : s.qhead < s.trail.size) :
    WatchSafeAt {s with qhead := s.qhead+1} s.trail[s.qhead]! 0 := by
  intro key hk i hi hprefix l he hf hpos
  change Watch.litUnsat s l = true at hf
  change s.tpos[l.natAbs-1]! < s.qhead+1 at hpos
  by_cases hbefore : s.tpos[l.natAbs-1]! < s.qhead
  · exact h key hk _ (getElem!_mem _ _ hi) l he hf hbefore
  · have hneq : key ≠ Watch.widx s.trail[s.qhead]! := by
      rcases hprefix with hh | hh
      · exact hh
      · omega
    have hsat : Watch.litSat s (-l) = true := by rwa [← litUnsat_eq_neg_sat]
    obtain ⟨q, hqb, hqt, hqp, _⟩ := hb.metadata.position hb.shape hsat
    simp only [Int.natAbs_neg] at hqp
    have hqe : q = s.qhead := by omega
    rw [hqe] at hqt
    exact False.elim (hneq (he.trans (congrArg Watch.widx hqt.symm)))

theorem BasicInv.pending_level {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hq : s.qhead < s.trail.size) :
    Watch.litSat s s.trail[s.qhead]! = true ∧ Watch.levelOf s s.trail[s.qhead]!.natAbs = s.clevel := by
  have hp := h.shape.trail_sat (by simpa using getElem!_mem s.trail s.qhead hq)
  refine ⟨hp, ?_⟩
  simp only [Watch.levelOf, litSat_implies_isSet hp, ↓reduceIte]
  exact (h.metadata.entry s.qhead hq).2.trans (h.queue.2 s.qhead (Nat.le_refl _) hq)

end Lynth.Sat.Proof
