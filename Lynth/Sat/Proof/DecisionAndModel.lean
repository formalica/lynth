module

import all Lynth.Sat.Proof.DecisionProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: DecisionAndModel. -/

namespace Lynth.Sat.Proof

theorem WatchSafe.frame {s t : Watch.WS} (h : WatchSafe s) (he : SameData t s) : WatchSafe t := by
  simpa only [WatchSafe, litUnsat_assign_eq he.assign, litSat_assign_eq he.assign,
    levelOf_data_eq he.assign he.alevel, he.clauses, he.watches, he.tpos, he.qhead] using h

theorem WatchSafe.enq {cnf : CNF} {s t : Watch.WS} (h : WatchSafe s) (hb : BasicInv cnf s)
    {l : Lit} {r : Option Nat} {level : Nat} (he : Watch.enqLit s l r level = (t, true)) : WatchSafe t := by
  have hh := (h.toAt 0 s.watches[Watch.widx 0]!.size).enq hb.shape hb.metadata hb.queue.1 he
  apply hh.toSafe
  have hf := enqLit_frame s l r level
  rw [he] at hf
  dsimp only at hf
  simpa only [hf.2.2.2] using (Nat.le_refl s.watches[Watch.widx 0]!.size)

def decisionLit (s : Watch.WS) (v : Nat) : Lit :=
  if Watch.savedPhase s (v+1) then Int.ofNat (v+1) else -Int.ofNat (v+1)

def decidedState (s : Watch.WS) (v : Nat) : Watch.WS :=
  let t := (Watch.enqLit s (decisionLit s v) none (s.clevel+1)).1
  {t with clevel := t.clevel+1}

structure DecidePost (cnf : CNF) (s t : Watch.WS) (v : Nat) : Prop where
  enqueued : (Watch.enqLit t (decisionLit t v) none (t.clevel+1)).2 = true
  inv : BasicInv cnf (decidedState t v)
  safe : WatchSafe (decidedState t v)
  clauses : (decidedState t v).clauses = s.clauses
  nvars : (decidedState t v).nvars = s.nvars
  trailSize : (decidedState t v).trail.size = s.trail.size+1

theorem decision_progress {cnf : CNF} {s t : Watch.WS} (h : BasicInv cnf s) (hs : WatchSafe s)
    (hq : s.qhead = s.trail.size) {v : Nat} (hg : Watch.getNext s = (t, some v)) : DecidePost cnf s t v := by
  have hd := getNext_data s
  rw [hg] at hd
  dsimp only at hd
  have ht : BasicInv cnf t := h.frame hd
  have hts : WatchSafe t := hs.frame hd
  have hp := decision_enq_progress h.shape.assignSize hg
  let lit := decisionLit t v
  let e := Watch.enqLit t lit none (t.clevel+1)
  change e.2 = true ∧ e.1.trail.size = t.trail.size+1 at hp
  have he : Watch.enqLit t lit none (t.clevel+1) = (e.1, true) := Prod.ext rfl hp.1
  have hf := enqLit_frame t lit none (t.clevel+1)
  rw [he] at hf
  dsimp only at hf
  have hr : EnqReason t lit none (t.clevel+1) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    have hh := ht.shape.bound i hi
    omega
  have hComplete : t.qhead = t.trail.size := hd.qhead.trans (hq.trans (congrArg Array.size hd.trail.symm))
  have hinv := ht.enq_at (Nat.le_succ _) (Or.inr hComplete) hr he
  have hsnew := hts.enq ht he
  refine ⟨hp.1, ?_, hsnew, hf.1.trans hd.clauses, hf.2.1.trans hd.nvars, ?_⟩
  · change BasicInv cnf {e.1 with clevel := e.1.clevel+1}
    rw [hf.2.2.1]
    exact hinv
  · change e.1.trail.size = s.trail.size+1
    rw [hp.2, hd.trail]

def stateModel (s : Watch.WS) : Assignment :=
  (List.range s.nvars).map fun i =>
    let a := s.assign[i]!
    if a < 2 then some (a == 1) else none

def stateVal (s : Watch.WS) : Valuation := fun v => s.assign[v-1]! == 1

theorem litSat_stateVal {s : Watch.WS} {l : Lit} (h : Watch.litSat s l = true) : LitHolds (stateVal s) l := by
  have hv := (litSat_iff s l).mp h
  refine ⟨by intro he; simp [he] at hv, ?_⟩
  change (s.assign[l.natAbs-1]! == 1) = decide (0 < l)
  rw [hv.2.2]
  unfold phase
  split <;> simp_all

theorem stateModel_get {s : Watch.WS} {v : Nat} (hv : 0 < v) (hn : v ≤ s.nvars)
    (hs : Watch.isSet s v = true) : (stateModel s).toArray[v-1]! = some (stateVal s v) := by
  have hset := hs
  simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hset
  have hb : v-1 < (stateModel s).toArray.size := by simp only [stateModel, List.size_toArray, List.length_map, List.length_range]; omega
  rw [getElem!_pos (stateModel s).toArray (v-1) hb]
  change ((List.range s.nvars).map fun i => if s.assign[i]! < 2 then some (s.assign[i]! == 1) else none)[v-1]'(by simpa [stateModel] using hb) = _
  rw [List.getElem_map, List.getElem_range]
  exact if_pos hset.2

theorem BasicInv.database_sat {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s) (hs : WatchSafe s)
    (hq : s.qhead = s.trail.size) (hall : ∀ v, 0 < v → v ≤ s.nvars → Watch.isSet s v = true) :
    ∀ c, c < s.clauses.size → ∃ l ∈ s.clauses[c]!.lits.toList, Watch.litSat s l = true := by
  intro c hc
  have hn := h.nonempty c hc
  let l := s.clauses[c]!.lits[0]!
  have hmem : l ∈ s.clauses[c]!.lits.toList := by simpa using getElem!_mem s.clauses[c]!.lits 0 hn
  by_cases hs0 : Watch.litSat s l = true
  · exact ⟨l, hmem, hs0⟩
  · by_cases hunit : s.clauses[c]!.lits.size = 1
    · exact ⟨l, hmem, (h.units c hc hunit).1⟩
    · have h2 : 2 ≤ s.clauses[c]!.lits.size := by omega
      have hv := h.valid c hc l hmem
      have hlset := hall l.natAbs hv.1 hv.2
      have hunset : Watch.litUnset s l = false := by rw [litUnset_eq_not_isSet, hlset]; rfl
      have hfalse := litUnsat_of_not_sat_not_unset (Bool.eq_false_iff.mpr hs0) hunset
      have hk : Watch.widx (-l) < s.watches.size := by rw [h.table.size]; exact widx_lt (by simpa using hv.1) (by simpa using hv.2)
      obtain ⟨w, hw, hwc⟩ := h.table.cover hc h2 0 (by decide) hk
      have hneg : Watch.litSat s (-l) = true := by rwa [← litUnsat_eq_neg_sat]
      obtain ⟨i, hi, _, hpos, _⟩ := h.metadata.position h.shape hneg
      simp only [Int.natAbs_neg] at hpos
      have hp : s.tpos[l.natAbs-1]! < s.qhead := by rw [hq, hpos]; exact hi
      obtain ⟨x, hx, hxs, _⟩ := hs _ hk w hw l rfl hfalse hp
      rw [hwc] at hx
      exact ⟨x, hx, hxs⟩

theorem completion_checked {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s) (hs : WatchSafe s)
    (hq : s.qhead = s.trail.size) (hall : ∀ v, 0 < v → v ≤ s.nvars → Watch.isSet s v = true) :
    checkSat cnf (stateModel s) = true := by
  have hdb : DatabaseHolds (stateVal s) s := by
    intro c hc
    obtain ⟨l, hl, hls⟩ := h.database_sat hs hq hall c hc
    exact ⟨l, hl, litSat_stateVal hls⟩
  have hin := h.input (stateVal s) hdb
  simp only [checkSat, List.all_eq_true]
  intro cl hcl
  obtain ⟨l, hl, hlv⟩ := hin cl hcl
  apply List.any_eq_true.mpr
  refine ⟨l, hl, ?_⟩
  have hp : 0 < l.natAbs := by
    have hh : l.natAbs ≠ 0 := fun he => hlv.1 (Int.natAbs_eq_zero.mp he)
    omega
  have hb : l.natAbs ≤ s.nvars := by rw [← h.nvars]; exact varOf_le_numVars hcl hl
  have ha : (stateModel s).toArray.size = s.nvars := by simp [stateModel]
  have hinvalid : ¬(varOf l == 0 || (stateModel s).toArray.size ≤ varOf l - 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, varOf, ha]
    omega
  rw [ite_eq_right hinvalid]
  simp only [varOf]
  rw [stateModel_get hp hb (hall l.natAbs hp hb)]
  have hh := hlv.2
  by_cases hpos : 0 < l <;> simp [hpos] at hh ⊢ <;> exact hh

end Lynth.Sat.Proof
