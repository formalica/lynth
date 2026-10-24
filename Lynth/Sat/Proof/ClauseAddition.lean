module

import all Lynth.Sat.Proof.BackjumpClosure
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: ClauseAddition. -/

namespace Lynth.Sat.Proof

def added (s : Watch.WS) (arr : Array Int) : Watch.WS :=
  let cs := s.clauses.push {lits := arr, search := 2}
  {s with clauses := cs, watches := attachPair cs s.watches s.clauses.size}

theorem ExpectedCount_push (cs : Array Watch.WClause) (c : Watch.WClause) (key r : Nat) :
    ExpectedCount (cs.push c) key r = ExpectedCount cs key r + if r = cs.size then PairCount c key else 0 := by
  unfold ExpectedCount
  by_cases hi : r < cs.size
  · have hi' : r < (cs.push c).size := by simpa using Nat.lt_succ_of_lt hi
    have hne : r ≠ cs.size := by omega
    simp only [hi, hi', ↓reduceIte, hne, getElem!_push_old _ _ _ hi, Nat.add_zero]
  · by_cases he : r = cs.size
    · subst r
      simp only [Array.size_push, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, getElem!_push_last, Nat.zero_add]
    · have hi' : ¬ r < (cs.push c).size := by simp only [Array.size_push]; omega
      simp only [hi, hi', he, ↓reduceIte, Nat.add_zero]

private theorem watch_all_push {P : Watch.Watcher → Prop} {ws : Array (Array Watch.Watcher)}
    (h : ∀ wl ∈ ws, ∀ w ∈ wl, P w) (key : Nat) (w : Watch.Watcher) (hw : P w) :
    ∀ wl ∈ ws.modify key (·.push w), ∀ w ∈ wl, P w := by
  apply array_forall_modify h
  intro wl hwl x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h wl hwl x hx
  · exact hw

theorem attachPair_all (cs : Array Watch.WClause) (ws : Array (Array Watch.Watcher)) (c : Nat)
    {P : Watch.Watcher → Prop} (h : ∀ wl ∈ ws, ∀ w ∈ wl, P w)
    (hp : 1 < cs[c]!.lits.size → P {cref := c, blocker := cs[c]!.lits[0]!} ∧ P {cref := c, blocker := cs[c]!.lits[1]!}) :
    ∀ wl ∈ attachPair cs ws c, ∀ w ∈ wl, P w := by
  unfold attachPair
  split
  · rename_i h2
    exact watch_all_push (watch_all_push h _ _ (hp h2).2) _ _ (hp h2).1
  · exact h

theorem WatchTable.added {s : Watch.WS} (h : WatchTable s) (arr : Array Int) : WatchTable (Lynth.Sat.Proof.added s arr) := by
  let cs := s.clauses.push (⟨arr, 2⟩ : Watch.WClause)
  have hn : s.clauses.size < cs.size := by simp [cs]
  have hall : ∀ wl ∈ (Lynth.Sat.Proof.added s arr).watches, ∀ w ∈ wl,
      w.cref < cs.size ∧ 2 ≤ cs[w.cref]!.lits.size ∧ w.blocker ∈ cs[w.cref]!.lits.toList := by
    apply attachPair_all cs s.watches s.clauses.size (P := fun w =>
      w.cref < cs.size ∧ 2 ≤ cs[w.cref]!.lits.size ∧ w.blocker ∈ cs[w.cref]!.lits.toList)
    · intro wl hwl w hw
      have hr := h.refs wl hwl w hw
      have hmem : w.blocker ∈ s.clauses[w.cref]!.lits.toList := by
        obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp hwl
        exact h.blockers i hi w (by rw [getElem!_pos s.watches i hi, hei]; simpa using hw)
      exact ⟨by simpa [cs] using Nat.lt_succ_of_lt hr.1,
        by simpa only [cs, getElem!_push_old _ _ _ hr.1] using hr.2,
        by simpa only [cs, getElem!_push_old _ _ _ hr.1] using hmem⟩
    · intro h2
      constructor
      · refine ⟨hn, Nat.succ_le_of_lt h2, ?_⟩
        simpa using getElem!_mem cs[s.clauses.size]!.lits 0 (by omega)
      · refine ⟨hn, Nat.succ_le_of_lt h2, ?_⟩
        simpa using getElem!_mem cs[s.clauses.size]!.lits 1 h2

  refine ⟨by simpa only [Lynth.Sat.Proof.added, attachPair_size] using h.size, ?_, ?_, ?_⟩
  · intro wl hwl w hw
    exact ⟨(hall wl hwl w hw).1, (hall wl hwl w hw).2.1⟩
  · intro key hk r
    have hk' : key < s.watches.size := by simpa only [Lynth.Sat.Proof.added, attachPair_size] using hk
    change watchCount (attachPair cs s.watches s.clauses.size) key r = ExpectedCount cs key r
    rw [attachPair_count _ _ _ _ _ hk', h.counts key hk' r]
    rw [ExpectedCount_push]
    simp only [cs, getElem!_push_last, eq_comm]
  · intro key hk w hw
    exact (hall _ (getElem!_mem _ _ hk) w (by simpa using hw)).2.2

theorem ReasonInv.pushClause {s : Watch.WS} (h : ReasonInv s) (c : Watch.WClause) :
    ReasonInv {s with clauses := s.clauses.push c} := by
  intro i hi
  have hh := h i hi
  cases hr : s.reason[s.trail[i]!.natAbs - 1]! with
  | none => simpa only [hr] using hh
  | some r =>
    simp only [hr] at hh ⊢
    exact ⟨by simpa using Nat.lt_succ_of_lt hh.1, by simpa only [getElem!_push_old _ _ _ hh.1] using hh.2⟩

theorem RawInv.added {cnf : CNF} {s : Watch.WS} (h : RawInv cnf s) (arr : Array Int)
    (hv : ∀ l ∈ arr.toList, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars)
    (hn : arr.toList.Nodup) (he : 0 < arr.size) : RawInv cnf (Lynth.Sat.Proof.added s arr) := by
  refine {
    shape := h.shape
    metadata := h.metadata.frame rfl
    reason := h.reason.pushClause ⟨arr, 2⟩
    valid := ?_
    nodup := ?_
    table := h.table.added arr
    queue := h.queue
    nonempty := ?_
    input := ?_
    nvars := h.nvars
  }
  · intro i hi l hl
    by_cases hib : i < s.clauses.size
    · change l ∈ (s.clauses.push _)[i]!.lits.toList at hl
      rw [getElem!_push_old _ _ _ hib] at hl
      exact h.valid i hib l hl
    · have hie : i = s.clauses.size := by change i < (s.clauses.push _).size at hi; simp only [Array.size_push] at hi; omega
      subst i
      change l ∈ (s.clauses.push _)[s.clauses.size]!.lits.toList at hl
      rw [getElem!_push_last] at hl
      exact hv l hl
  · intro i hi
    change (s.clauses.push _)[i]!.lits.toList.Nodup
    by_cases hib : i < s.clauses.size
    · rw [getElem!_push_old _ _ _ hib]; exact h.nodup i hib
    · have hie : i = s.clauses.size := by change i < (s.clauses.push _).size at hi; simp only [Array.size_push] at hi; omega
      rw [hie, getElem!_push_last]; exact hn
  · intro i hi
    change 0 < (s.clauses.push _)[i]!.lits.size
    by_cases hib : i < s.clauses.size
    · rw [getElem!_push_old _ _ _ hib]; exact h.nonempty i hib
    · have hie : i = s.clauses.size := by change i < (s.clauses.push _).size at hi; simp only [Array.size_push] at hi; omega
      rw [hie, getElem!_push_last]; exact he
  · intro ρ hρ
    apply h.input ρ
    intro i hi
    have hh := hρ i (by change i < (s.clauses.push _).size; simpa using Nat.lt_succ_of_lt hi)
    change ClauseHolds ρ (s.clauses.push (⟨arr, 2⟩ : Watch.WClause))[i]!.lits.toList at hh
    rwa [getElem!_push_old _ _ _ hi] at hh

theorem litUnsat_assign_eq {s t : Watch.WS} (he : t.assign = s.assign) (l : Lit) :
    Watch.litUnsat t l = Watch.litUnsat s l := congrArg (fun a => Watch.litUnsat {s with assign := a} l) he

theorem LowUpTo.frame {s t : Watch.WS} {limit : Nat}
    (h : LowUpTo s limit) (he : SameData t s) : LowUpTo t limit := by
  simpa only [LowUpTo, litUnsat_assign_eq he.assign, litSat_assign_eq he.assign,
    levelOf_data_eq he.assign he.alevel, he.clauses, he.clevel] using h

theorem WatchLow.added {s : Watch.WS} (h : WatchLow s) (arr : Array Int) : LowUpTo (Lynth.Sat.Proof.added s arr) s.clauses.size := by
  intro c hc hcc h2 i hi2 hi hf hlev
  change 2 ≤ (s.clauses.push _)[c]!.lits.size at h2
  change i < (s.clauses.push _)[c]!.lits.size at hi
  change Watch.litUnsat s (s.clauses.push _)[c]!.lits[i]! = true at hf
  change Watch.levelOf s (s.clauses.push _)[c]!.lits[i]!.natAbs < s.clevel at hlev
  change ∃ x ∈ (s.clauses.push _)[c]!.lits.toList, Watch.litSat s x = true ∧ Watch.levelOf s x.natAbs ≤ Watch.levelOf s (s.clauses.push _)[c]!.lits[i]!.natAbs
  rw [getElem!_push_old _ _ _ hc] at h2 hi hf hlev ⊢
  exact h c hc h2 i hi2 hi hf hlev

theorem SameData.learntWatched {s t : Watch.WS} (h : SameData t s) (arr : Array Int) (nc : Nat) :
    SameData (learntWatched t arr nc) (learntWatched s arr nc) := by
  unfold Lynth.Sat.Proof.learntWatched
  split
  · constructor <;> simp only [h.clauses, h.watches, h.nvars, h.assign, h.alevel, h.reason, h.tpos, h.trail, h.tlevel, h.qhead, h.clevel]
  · exact h

theorem learntWatched_push (s : Watch.WS) (arr : Array Int) :
    learntWatched {s with clauses := s.clauses.push ⟨arr, 2⟩} arr s.clauses.size = added s arr := by
  unfold learntWatched added attachPair
  dsimp only
  rw [getElem!_push_last]
  dsimp only
  by_cases h2 : 1 < arr.size
  · have h0 : 0 < arr.size := by omega
    rw [getElem?_pos arr 0 h0, getElem?_pos arr 1 h2, ite_eq_left h2]
    simp only [getElem!_pos arr 0 h0, getElem!_pos arr 1 h2]
  · rw [getElem?_neg arr 1 h2, ite_eq_right h2]
    cases arr[0]? <;> rfl

end Lynth.Sat.Proof
