module

import all Lynth.Sat.Proof.FiniteProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: DriverProgress. -/

namespace Lynth.Sat.Proof

/-- A decision that survives the original outer model-checking gate. -/
def CheckedResult (cnf : CNF) : Option SatResult → Prop
  | none => False
  | some .unsat => True
  | some (.sat m) => checkSat cnf m = true

theorem CheckedResult.ne_none {cnf : CNF} {r : Option SatResult}
    (h : CheckedResult cnf r) : r ≠ none := by
  intro he
  rw [he] at h
  exact h

theorem remainingClauses_congr {s t : Watch.WS}
    (hc : t.clauses = s.clauses) (hn : t.nvars = s.nvars) :
    remainingClauses t = remainingClauses s := by
  unfold remainingClauses
  rw [hc, hn]

theorem OpFrame.remaining {s t : Watch.WS} (h : OpFrame s t) :
    remainingClauses t = remainingClauses s := by
  unfold remainingClauses
  rw [h.nvars, h.db.knownClauses]

theorem restartLimitW_pos (base idx : Nat) : 0 < Watch.restartLimitW base idx := by
  apply Nat.mul_pos
  · have hh : 1 ≤ Nat.max base 1 := Nat.le_max_right base 1
    omega
  · exact Nat.pow_pos (by decide)

theorem false_valid {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    {l : Lit} (hf : Watch.litUnsat s l = true) :
    0 < l.natAbs ∧ l.natAbs ≤ s.nvars := by
  have hh := (litSat_iff s (-l)).mp (by rwa [← litUnsat_eq_neg_sat])
  have hv : 0 < (-l).natAbs ∧ (-l).natAbs ≤ s.assign.size := ⟨hh.1, hh.2.1⟩
  simpa only [Int.natAbs_neg, h.shape.assignSize] using hv

/-- Uniform eventual adequacy of the actual, unchanged recursive driver.
The threshold is independent of the trace accumulator. -/
theorem wcdcl_eventual {cnf : CNF} (s : Watch.WS) (hb : BasicInv cnf s) (hs : WatchSafe s)
    (learnt confTotal rIdx sinceR rBase : Nat) :
    ∃ threshold, ∀ fuel, threshold ≤ fuel → ∀ acc,
      CheckedResult cnf (Watch.wcdcl s fuel learnt confTotal rIdx sinceR rBase acc).result := by
  by_cases hr : (Watch.restartLimitW rBase rIdx ≤ sinceR && s.clevel != 0) = true
  · have hparts := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hparts
    have hsince : 0 < sinceR := Nat.lt_of_lt_of_le (restartLimitW_pos rBase rIdx) hparts.1
    have hcur : 0 < s.clevel := by omega
    let t := Watch.backjump s 0
    have ht : BasicInv cnf t := hb.backjump 0 hcur
    have hsafe : WatchSafe t := (hs.low hb).backjump_safe hb 0 hcur
    have hstat := backjump_go_static 0 s.nvars s s.nvars
    change t.clauses = s.clauses ∧ t.watches = s.watches ∧ t.nvars = s.nvars at hstat
    have hdec : searchRank t 0 < searchRank s sinceR :=
      searchRank_restart hsince (remainingClauses_congr hstat.1 hstat.2.2) hstat.2.2
    obtain ⟨n, hn⟩ := wcdcl_eventual t ht hsafe learnt confTotal (rIdx+1) 0 rBase
    refine ⟨n+1, ?_⟩
    intro fuel hf acc
    cases fuel with
    | zero => omega
    | succ f =>
      rw [Watch.wcdcl, ite_eq_left hr]
      exact hn f (by omega) acc
  · obtain ⟨t, po, pn, hp, hprop⟩ := propLoop_eventual s hb hs
    have hpropRank : searchRank t sinceR ≤ searchRank s sinceR :=
      searchRank_propagation sinceR hp.frame.remaining hp.frame.nvars hp.frame.trailSize
    cases po with
    | stuck => exact False.elim hp.status
    | conflict c =>
      obtain ⟨hc, hfalse, hlow⟩ := hp.status
      by_cases hz : t.clevel = 0
      · refine ⟨pn+1, ?_⟩
        intro fuel hf acc
        cases fuel with
        | zero => omega
        | succ f =>
          obtain ⟨rest, he⟩ := hprop f (by omega)
          rw [Watch.wcdcl, ite_eq_right hr, he]
          simp only [hz, beq_self_eq_true, ↓reduceIte]
          trivial
      · have hpositive : 0 < t.clevel := by omega
        have hheads := hp.inv.false_heads_current hlow hc hfalse
        let conflict := t.clauses[c]!.lits.toList
        have hcur : ∃ l ∈ conflict, Watch.levelOf t (varOf l) = t.clevel := by
          refine ⟨t.clauses[c]!.lits[0]!, ?_, ?_⟩
          · simpa [conflict] using getElem!_mem t.clauses[c]!.lits 0 (by omega)
          · exact hheads.2 0 (by decide)
        obtain ⟨out, steps, an, hon, hof, hoc, han⟩ :=
          analyzeW_eventual hp.inv.shape hp.inv.metadata hp.inv.reason hp.inv.nodup
            conflict (hp.inv.nodup c hc) hfalse hcur
        obtain ⟨prepared, back, hprep, hinfo⟩ := prepareLearnt_total hpositive out hof
          (fun l hl => hp.inv.metadata.false_level_bound hp.inv.shape (hof l hl)) hoc
        have hpnodup := prepareLearnt_nodup hprep hon
        have hpf : ∀ l ∈ prepared, Watch.litUnsat t l = true := by
          intro l hl
          exact hof l ((prepareLearnt_mem hprep l).mp hl)
        have hpv : ∀ l ∈ prepared, 0 < l.natAbs ∧ l.natAbs ≤ t.nvars := by
          intro l hl
          exact false_valid hp.inv (hpf l hl)
        have hfresh := hp.inv.learnt_fresh hlow hpf hinfo.unique
        have ha := asserting_progress hp.inv hlow prepared back hpnodup hpf hpv hinfo
        let u := assertedState t prepared back
        have hremaining : remainingClauses u + 1 = remainingClauses t := by
          have he : remainingClauses u = remainingClauses {t with clauses := t.clauses.push ⟨prepared.toArray, 2⟩} :=
            remainingClauses_congr ha.clauses ha.nvars
          rw [he]
          exact fresh_clause_decreases (by simpa using fun l hl => (hpv l hl).2) (by simpa using hfresh)
        have hdec : searchRank u (sinceR+1) < searchRank s sinceR :=
          Nat.lt_of_lt_of_le (searchRank_learning sinceR hremaining ha.nvars) hpropRank
        obtain ⟨n, hn⟩ := wcdcl_eventual u ha.inv ha.safe (learnt+1) (confTotal+1) rIdx (sinceR+1) rBase
        have houtne : out ≠ [] := by
          intro he
          simp [he] at hoc
        have houtb : out.isEmpty = false := by cases out <;> simp_all
        have hzbool : (t.clevel == 0) = false := beq_eq_false_iff_ne.mpr hz
        have henq : Watch.enqLit (Watch.backjump (learntState t prepared) back) prepared.toArray[0]!
            (some t.clauses.size) (Watch.backjump (learntState t prepared) back).clevel = (u, true) :=
          Prod.ext rfl ha.enqueued
        refine ⟨pn+an+n+1, ?_⟩
        intro fuel hf acc
        cases fuel with
        | zero => omega
        | succ f =>
          obtain ⟨rest, he⟩ := hprop f (by omega)
          rw [Watch.wcdcl, ite_eq_right hr, he]
          simp only [hzbool, Bool.false_eq_true, ↓reduceIte]
          rw [han f (by omega)]
          simp only [houtb, Bool.false_eq_true, ↓reduceIte]
          rw [hprep]
          change CheckedResult cnf ((if !(Watch.litUnset (Watch.backjump (learntState t prepared) back) prepared.toArray[0]!) ||
            !(prepared.tail.all (Watch.litUnsat (Watch.backjump (learntState t prepared) back))) then _ else _) : Watch.WOut).result
          rw [ha.unset, ha.tail]
          simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          change CheckedResult cnf ((if !(Watch.enqLit (Watch.backjump (learntState t prepared) back) prepared.toArray[0]!
            (some t.clauses.size) (Watch.backjump (learntState t prepared) back).clevel).2 then _ else _) : Watch.WOut).result
          rw [ha.enqueued]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hn f (by omega) ((conflict, steps, prepared) :: acc)
    | ok =>
      obtain ⟨hsafe, hclosed⟩ := hp.status
      cases heNext : Watch.getNext t with
      | mk picked next =>
        have hdata := getNext_data t
        rw [heNext] at hdata
        dsimp only at hdata
        cases next with
        | none =>
          have hset : ∀ v, 0 < v → v ≤ t.nvars → Watch.isSet t v = true :=
            getNext_none_all_set hp.inv.shape.assignSize (by rw [heNext])
          have hchecked := completion_checked hp.inv hsafe hclosed hset
          have hmodel : stateModel picked = stateModel t := by
            simp only [stateModel, hdata.nvars, hdata.assign]
          refine ⟨pn+1, ?_⟩
          intro fuel hf acc
          cases fuel with
          | zero => omega
          | succ f =>
            obtain ⟨rest, he⟩ := hprop f (by omega)
            rw [Watch.wcdcl, ite_eq_right hr, he]
            dsimp only
            rw [heNext]
            change checkSat cnf (stateModel picked) = true
            rw [hmodel]
            exact hchecked
        | some v =>
          have hd := decision_progress hp.inv hsafe hclosed heNext
          let u := decidedState picked v
          have hremaining : remainingClauses u = remainingClauses t := remainingClauses_congr hd.clauses hd.nvars
          have hdec : searchRank u sinceR < searchRank s sinceR :=
            Nat.lt_of_lt_of_le (searchRank_decision sinceR hremaining hd.nvars (by rw [hd.trailSize]; omega) hd.inv.shape.length_le) hpropRank
          obtain ⟨n, hn⟩ := wcdcl_eventual u hd.inv hd.safe learnt confTotal rIdx sinceR rBase
          have henq : Watch.enqLit picked (decisionLit picked v) none (picked.clevel+1) =
              ((Watch.enqLit picked (decisionLit picked v) none (picked.clevel+1)).1, true) := Prod.ext rfl hd.enqueued
          refine ⟨pn+n+1, ?_⟩
          intro fuel hf acc
          cases fuel with
          | zero => omega
          | succ f =>
            obtain ⟨rest, he⟩ := hprop f (by omega)
            rw [Watch.wcdcl, ite_eq_right hr, he]
            dsimp only
            rw [heNext]
            change CheckedResult cnf ((match Watch.enqLit picked (decisionLit picked v) none (picked.clevel+1) with
              | (s3, ok) => if !ok then _ else _) : Watch.WOut).result
            rw [henq]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hn f (by omega) acc
termination_by searchRank s sinceR
  decreasing_by all_goals exact hdec

end Lynth.Sat.Proof
