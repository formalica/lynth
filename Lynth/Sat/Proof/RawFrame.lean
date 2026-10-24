module

import all Lynth.Sat.Proof.WatchRelocate
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: RawFrame. -/

namespace Lynth.Sat.Proof

theorem litSat_assign_eq {s t : Watch.WS} (he : t.assign = s.assign) (l : Lit) :
    Watch.litSat t l = Watch.litSat s l :=
  congrArg (fun a => Watch.litSat {s with assign := a} l) he

theorem levelOf_data_eq {s t : Watch.WS} (ha : t.assign = s.assign) (hl : t.alevel = s.alevel) (v : Nat) :
    Watch.levelOf t v = Watch.levelOf s v :=
  (congrArg (fun a => Watch.levelOf {s with assign := a, alevel := t.alevel} v) ha).trans
    (congrArg (fun lv => Watch.levelOf {s with alevel := lv} v) hl)

theorem WatchTable.frame {s t : Watch.WS} (h : WatchTable s)
    (hc : t.clauses = s.clauses) (hw : t.watches = s.watches) (hn : t.nvars = s.nvars) : WatchTable t := by
  refine ⟨by simpa only [hw, hn] using h.size,
    by simpa only [WatchRefs, hc, hw] using h.refs, ?_, ?_⟩
  · intro key hk cref
    simpa only [hw, hc] using h.counts key (by simpa only [hw] using hk) cref
  · intro key hk w hw'
    simpa only [hc] using h.blockers key (by simpa only [hw] using hk) w (by simpa only [hw] using hw')

theorem RawInv.frame {cnf : CNF} {s t : Watch.WS} (h : RawInv cnf s) (he : SameData t s) : RawInv cnf t := by
  refine {
    shape := by simpa only [StateShape, he.nvars, he.assign, he.trail, he.tlevel, he.clevel] using h.shape
    metadata := h.metadata.frame (by simp only [MetaCore, he.nvars, he.alevel, he.tpos, he.reason, he.trail, he.tlevel])
    reason := by simpa only [ReasonInv, he.reason, he.clauses, he.trail, he.tlevel] using h.reason
    valid := by simpa only [DatabaseValid, he.clauses, he.nvars] using h.valid
    nodup := by simpa only [DatabaseNodup, he.clauses] using h.nodup
    table := h.table.frame he.clauses he.watches he.nvars
    queue := by simpa only [QueueCurrent, he.qhead, he.trail, he.tlevel, he.clevel] using h.queue
    nonempty := by simpa only [he.clauses] using h.nonempty
    input := by simpa only [CoversInput, DatabaseHolds, he.clauses] using h.input
    nvars := h.nvars.trans he.nvars.symm
  }

theorem BasicInv.frame {cnf : CNF} {s t : Watch.WS} (h : BasicInv cnf s) (he : SameData t s) : BasicInv cnf t := by
  refine ⟨h.toRawInv.frame he, ?_⟩
  intro c hct hsz
  have hcs : c < s.clauses.size := by simpa only [he.clauses] using hct
  have hsz' : s.clauses[c]!.lits.size = 1 := by simpa only [he.clauses] using hsz
  have hhead := congrArg (fun cs : Array Watch.WClause => cs[c]!.lits[0]!) he.clauses
  rw [litSat_assign_eq he.assign _, levelOf_data_eq he.assign he.alevel _, hhead]
  exact h.units c hcs hsz' 

theorem RawInv.represent {cnf : CNF} {s t : Watch.WS} (h : RawInv cnf s)
    (he : SameData t {s with clauses := t.clauses, watches := t.watches})
    (hc : ClausesEquiv t.clauses s.clauses) (ht : WatchTable t) : RawInv cnf t := by
  refine {
    shape := by simpa only [StateShape, he.nvars, he.assign, he.trail, he.tlevel, he.clevel] using h.shape
    metadata := h.metadata.frame (by simp only [MetaCore, he.nvars, he.alevel, he.tpos, he.reason, he.trail, he.tlevel])
    reason := hc.reason he.trail he.tlevel he.reason h.reason
    valid := hc.valid he.nvars h.valid
    nodup := hc.nodup h.nodup
    table := ht
    queue := by simpa only [QueueCurrent, he.qhead, he.trail, he.tlevel, he.clevel] using h.queue
    nonempty := ?_
    input := ?_
    nvars := h.nvars.trans he.nvars.symm
  }
  · intro c hcc
    rw [(hc.2 c hcc).2]
    exact h.nonempty c (by rw [← hc.1]; exact hcc)
  · intro ρ hρ
    apply h.input ρ
    intro c hcc
    have hct : c < t.clauses.size := by rw [hc.1]; exact hcc
    obtain ⟨l, hl, hv⟩ := hρ c hct
    exact ⟨l, ((hc.2 c hct).1 l).mp hl, hv⟩

theorem BasicInv.represent {cnf : CNF} {s t : Watch.WS} (h : BasicInv cnf s)
    (he : SameData t {s with clauses := t.clauses, watches := t.watches})
    (hc : ClausesEquiv t.clauses s.clauses) (ht : WatchTable t) : BasicInv cnf t := by
  refine ⟨h.toRawInv.represent he hc ht, ?_⟩
  intro c hct hsz
  have hcs : c < s.clauses.size := by rw [← hc.1]; exact hct
  have hsz' : s.clauses[c]!.lits.size = 1 := by rw [← (hc.2 c hct).2]; exact hsz
  have hhead : t.clauses[c]!.lits[0]! = s.clauses[c]!.lits[0]! := by
    apply singleton_array_mem hsz'
    apply ((hc.2 c hct).1 _).mp
    simpa using getElem!_mem t.clauses[c]!.lits 0 (by omega)
  rw [hhead]
  rw [litSat_assign_eq he.assign _, levelOf_data_eq he.assign he.alevel _]
  exact h.units c hcs hsz'

theorem BasicInv.relocated {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    {p : Int} (hp : Watch.litSat s p = true) (ho : Watch.widx p < s.watches.size)
    (j k : Nat) (hj : j < s.watches[Watch.widx p]!.size) (hk2 : 2 ≤ k)
    (hk : k < s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.size)
    (hno0 : Watch.litSat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[0]! ≠ true)
    (hnew : Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[k]! ≠ true) :
    BasicInv cnf (relocated s p j k) := by
  apply h.represent
  · unfold Lynth.Sat.Proof.relocated Watch.visitWatch.moveWatch
    dsimp only
    constructor <;> rfl
  · exact moveWatch_clause_equiv s _ p k
  · exact relocated_table h.table h.valid hp ho j k hj hk2 hk hno0 hnew

end Lynth.Sat.Proof
