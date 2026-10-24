module

import all Lynth.Sat.Proof.RawEnqueue
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: OperationalFrame. -/

namespace Lynth.Sat.Proof

theorem ClausesEquiv.refl (a : Array Watch.WClause) : ClausesEquiv a a :=
  ⟨rfl, fun _ _ => ⟨fun _ => Iff.rfl, rfl⟩⟩

theorem ClausesEquiv.trans {a b c : Array Watch.WClause} (h : ClausesEquiv a b)
    (h' : ClausesEquiv b c) : ClausesEquiv a c := by
  refine ⟨h.1.trans h'.1, ?_⟩
  intro i hi
  have hi' : i < b.size := by rw [← h.1]; exact hi
  exact ⟨fun l => ((h.2 i hi).1 l).trans ((h'.2 i hi').1 l),
    ((h.2 i hi).2).trans ((h'.2 i hi').2)⟩

structure OpFrame (s t : Watch.WS) : Prop where
  db : ClausesEquiv t.clauses s.clauses
  nvars : t.nvars = s.nvars
  clevel : t.clevel = s.clevel
  trailSize : s.trail.size ≤ t.trail.size
  oldSat : ∀ l, Watch.litSat s l = true → Watch.litSat t l = true ∧
    Watch.levelOf t l.natAbs = Watch.levelOf s l.natAbs

theorem OpFrame.refl (s : Watch.WS) : OpFrame s s :=
  ⟨ClausesEquiv.refl _, rfl, rfl, Nat.le_refl _, fun _ h => ⟨h, rfl⟩⟩

theorem OpFrame.trans {s t u : Watch.WS} (h : OpFrame s t) (h' : OpFrame t u) : OpFrame s u := by
  refine ⟨h'.db.trans h.db, h'.nvars.trans h.nvars, h'.clevel.trans h.clevel,
    Nat.le_trans h.trailSize h'.trailSize, ?_⟩
  intro l hl
  have ht := h.oldSat l hl
  have hu := h'.oldSat l ht.1
  exact ⟨hu.1, hu.2.trans ht.2⟩

theorem OpFrame.enq {s t : Watch.WS} {cap level : Nat} (hs : StateShape s cap)
    (hm : TrailMetadata s) {l : Lit} {r : Option Nat}
    (he : Watch.enqLit s l r level = (t, true)) : OpFrame s t := by
  have hf := enqLit_frame s l r level
  have ht := enqLit_static hs l r level
  rw [he] at hf ht
  dsimp only at hf ht
  refine ⟨?_, hf.2.1, hf.2.2.1, ht.2.1, fun _ hx => enqLit_old_sat hs hm he hx⟩
  rw [hf.1]
  exact ClausesEquiv.refl _

theorem OpFrame.relocated (s : Watch.WS) (p : Int) (j k : Nat) : OpFrame s (relocated s p j k) := by
  refine ⟨moveWatch_clause_equiv s _ p k, rfl, rfl, Nat.le_refl _, fun _ hx => ⟨hx, rfl⟩⟩

theorem OpFrame.swap (s : Watch.WS) (cref : Nat) :
    OpFrame s {s with clauses := s.clauses.modify cref fun c => {c with lits := Watch.swapLits c.lits 0 1}} :=
  ⟨swap_clause_equiv s cref, rfl, rfl, Nat.le_refl _, fun _ hx => ⟨hx, rfl⟩⟩

theorem WatchTable.clauses {s : Watch.WS} (h : WatchTable s) (cs : Array Watch.WClause)
    (hc : ClausesEquiv cs s.clauses) (hp : ∀ i, i < cs.size → ∀ key, PairCount cs[i]! key = PairCount s.clauses[i]! key) :
    WatchTable {s with clauses := cs} := by
  refine ⟨h.size, ?_, ?_, ?_⟩
  · intro wl hwl w hw
    have hr := h.refs wl hwl w hw
    have hcc : w.cref < cs.size := by rw [hc.1]; exact hr.1
    exact ⟨hcc, by rw [(hc.2 w.cref hcc).2]; exact hr.2⟩
  · intro key hk i
    rw [h.counts key hk i]
    unfold ExpectedCount
    by_cases hi : i < cs.size
    · have hi' : i < s.clauses.size := by rw [← hc.1]; exact hi
      simp only [hi, hi', ↓reduceIte, hp i hi key]
    · have hi' : ¬ i < s.clauses.size := by rw [← hc.1]; exact hi
      simp only [hi, hi', ↓reduceIte]
  · intro key hk w hw
    have hr := h.refs _ (getElem!_mem _ _ hk) w (by simpa using hw)
    have hcc : w.cref < cs.size := by rw [hc.1]; exact hr.1
    exact ((hc.2 w.cref hcc).1 _).mpr (h.blockers key hk w hw)

theorem WatchTable.swap {s : Watch.WS} (h : WatchTable s) (cref : Nat) :
    WatchTable {s with clauses := s.clauses.modify cref fun c => {c with lits := Watch.swapLits c.lits 0 1}} := by
  apply h.clauses _ (swap_clause_equiv s cref)
  intro i hi key
  have hi' : i < s.clauses.size := by simpa using hi
  rw [getElem!_modify _ _ _ _ hi']
  split
  · unfold PairCount
    simp only [Watch.swapLits, Array.size_swapIfInBounds]
    split
    · rename_i h2
      change (if key = Watch.widx (-(Watch.swapLits s.clauses[i]!.lits 0 1)[0]!) then 1 else 0) +
        (if key = Watch.widx (-(Watch.swapLits s.clauses[i]!.lits 0 1)[1]!) then 1 else 0) = _
      rw [swap_left _ 0 1 (by omega) (by omega), swap_right _ 0 1 (by omega) (by omega)]
      exact Nat.add_comm _ _
    · rfl
  · rfl

theorem BasicInv.swap {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s) (cref : Nat) :
    BasicInv cnf {s with clauses := s.clauses.modify cref fun c => {c with lits := Watch.swapLits c.lits 0 1}} := by
  apply h.represent
  · constructor <;> rfl
  · exact swap_clause_equiv s cref
  · exact h.table.swap cref

theorem BasicInv.qhead {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s) (q : Nat)
    (hq : QueueCurrent {s with qhead := q}) : BasicInv cnf {s with qhead := q} := by
  refine ⟨{
    shape := h.shape
    metadata := h.metadata.frame rfl
    reason := h.reason
    valid := h.valid
    nodup := h.nodup
    table := h.table.frame rfl rfl rfl
    queue := hq
    nonempty := h.nonempty
    input := h.input
    nvars := h.nvars
  }, h.units⟩

end Lynth.Sat.Proof
