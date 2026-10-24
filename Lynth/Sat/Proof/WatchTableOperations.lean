module

import all Lynth.Sat.Proof.FullInitSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: WatchTableOperations. -/

namespace Lynth.Sat.Proof

theorem watchCount_modify_push (ws : Array (Array Watch.Watcher)) (idx : Nat)
    (w : Watch.Watcher) (key cref : Nat) (hk : key < ws.size) :
    watchCount (ws.modify idx (·.push w)) key cref = watchCount ws key cref +
      if key = idx ∧ w.cref = cref then 1 else 0 := by
  unfold watchCount
  rw [getElem!_modify _ _ _ _ hk]
  by_cases he : idx = key
  · subst idx
    simp [cnt, List.countP_append]
  · simp [he, Ne.symm he]

/-- Attach the two occurrences belonging to a single clause. -/
def attachPair (cs : Array Watch.WClause) (ws : Array (Array Watch.Watcher)) (cref : Nat) :=
  if 1 < cs[cref]!.lits.size then
    let l0 := cs[cref]!.lits[0]!
    let l1 := cs[cref]!.lits[1]!
    let ws := ws.modify (Watch.widx (-l0)) (·.push {cref := cref, blocker := l1})
    ws.modify (Watch.widx (-l1)) (·.push {cref := cref, blocker := l0})
  else ws

theorem attachPair_size (cs : Array Watch.WClause) (ws : Array (Array Watch.Watcher)) (cref : Nat) :
    (attachPair cs ws cref).size = ws.size := by unfold attachPair; split <;> simp

theorem attachPair_count (cs : Array Watch.WClause) (ws : Array (Array Watch.Watcher))
    (cref key target : Nat) (hk : key < ws.size) :
    watchCount (attachPair cs ws cref) key target = watchCount ws key target +
      if cref = target then PairCount cs[cref]! key else 0 := by
  unfold attachPair
  split
  · rename_i hlen
    rw [watchCount_modify_push _ _ _ _ _ (by simpa using hk), watchCount_modify_push _ _ _ _ _ hk]
    dsimp only
    unfold PairCount
    simp only [show 2 ≤ cs[cref]!.lits.size by omega, ↓reduceIte]
    by_cases he : cref = target <;> simp only [he, and_true, and_false, ↓reduceIte, Nat.add_zero]
    omega
  · rename_i hlen
    have hn : ¬ 2 ≤ cs[cref]!.lits.size := by omega
    simp [PairCount, hn]

def initialWatches (cs : Array Watch.WClause) (nvars n : Nat) : Array (Array Watch.Watcher) :=
  (List.range n).foldl (attachPair cs) (Array.replicate (2*nvars) #[])

theorem initialWatches_size (cs : Array Watch.WClause) (nvars n : Nat) :
    (initialWatches cs nvars n).size = 2*nvars := by
  unfold initialWatches
  apply List.foldlRecOn (motive := fun (ws : Array (Array Watch.Watcher)) => ws.size = 2*nvars)
  · simp
  · intro ws hw i hi; simpa only [attachPair_size] using hw

theorem initialWatches_count (cs : Array Watch.WClause) (nvars n key cref : Nat)
    (hk : key < 2*nvars) :
    watchCount (initialWatches cs nvars n) key cref =
      if cref < n then PairCount cs[cref]! key else 0 := by
  induction n with
  | zero =>
    have hkey : key < (Array.replicate (2*nvars) (#[] : Array Watch.Watcher)).size := by simpa using hk
    simp [initialWatches, watchCount, cnt, getElem!_pos (Array.replicate (2*nvars) (#[] : Array Watch.Watcher)) key hkey]
  | succ n ih =>
    change watchCount ((List.range (n+1)).foldl (attachPair cs) _) _ _ = _
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change watchCount (attachPair cs (initialWatches cs nvars n) n) key cref = _
    rw [attachPair_count _ _ _ _ _ (by rw [initialWatches_size]; exact hk), ih]
    by_cases he : n = cref
    · subst cref; simp
    · have hc : (cref < n + 1) = (cref < n) := propext (by omega)
      simp [he, hc]

private theorem allWatchers_modify_push {P : Watch.Watcher → Prop}
    {ws : Array (Array Watch.Watcher)} (h : ∀ wl ∈ ws, ∀ w ∈ wl, P w)
    (i : Nat) (w : Watch.Watcher) (hw : P w) :
    ∀ wl ∈ ws.modify i (·.push w), ∀ w ∈ wl, P w := by
  apply array_forall_modify h
  intro wl hwl x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h wl hwl x hx
  · exact hw

theorem initialWatches_blockers (cs : Array Watch.WClause) (nvars n : Nat) :
    ∀ wl ∈ initialWatches cs nvars n, ∀ w ∈ wl, w.blocker ∈ cs[w.cref]!.lits.toList := by
  unfold initialWatches
  apply List.foldlRecOn (motive := fun (ws : Array (Array Watch.Watcher)) => ∀ wl ∈ ws, ∀ w ∈ wl,
    w.blocker ∈ cs[w.cref]!.lits.toList)
  · intro wl hwl w hw
    have he : wl = #[] := (Array.mem_replicate.mp hwl).2
    simp [he] at hw
  · intro ws hws i hi
    unfold attachPair
    split
    · rename_i hlen
      apply allWatchers_modify_push
      · apply allWatchers_modify_push hws
        simpa using getElem!_mem cs[i]!.lits 1 (by omega)
      · simpa using getElem!_mem cs[i]!.lits 0 (by omega)
    · exact hws

theorem initial_watch_table (s : Watch.WS) :
    WatchTable {s with watches := initialWatches s.clauses s.nvars s.clauses.size} := by
  refine ⟨initialWatches_size _ _ _, ?_, ?_, ?_⟩
  · exact initial_watches_refs _ _
  · intro key hk cref
    change watchCount (initialWatches s.clauses s.nvars s.clauses.size) key cref = _
    rw [initialWatches_count _ _ _ _ _ (by simpa only [initialWatches_size] using hk)]
    rfl
  · intro key hk w hw
    apply initialWatches_blockers s.clauses s.nvars s.clauses.size _ (getElem!_mem _ _ hk) w
    simpa using hw

theorem WatchTable.heads {s : Watch.WS} (h : WatchTable s) {key : Nat}
    (hk : key < s.watches.size) {w : Watch.Watcher} (hw : w ∈ s.watches[key]!) :
    key = Watch.widx (-s.clauses[w.cref]!.lits[0]!) ∨
      key = Watch.widx (-s.clauses[w.cref]!.lits[1]!) := by
  have hpos : 0 < watchCount s.watches key w.cref := by
    apply List.countP_pos_iff.mpr
    exact ⟨w, by simpa using hw, by simp⟩
  rw [h.counts key hk w.cref] at hpos
  unfold ExpectedCount PairCount at hpos
  split at hpos
  · split at hpos
    · by_cases h0 : key = Watch.widx (-s.clauses[w.cref]!.lits[0]!)
      · exact Or.inl h0
      · by_cases h1 : key = Watch.widx (-s.clauses[w.cref]!.lits[1]!)
        · exact Or.inr h1
        · simp [h0, h1] at hpos
    · omega
  · omega

theorem WatchTable.cover {s : Watch.WS} (h : WatchTable s) {cref : Nat}
    (hc : cref < s.clauses.size) (h2 : 2 ≤ s.clauses[cref]!.lits.size)
    (i : Nat) (hi : i < 2)
    (hb : Watch.widx (-s.clauses[cref]!.lits[i]!) < s.watches.size) :
    ∃ w ∈ s.watches[Watch.widx (-s.clauses[cref]!.lits[i]!)]!, w.cref = cref := by
  let key := Watch.widx (-s.clauses[cref]!.lits[i]!)
  have hp : 0 < ExpectedCount s.clauses key cref := by
    unfold ExpectedCount PairCount
    simp only [hc, h2, ↓reduceIte]
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> simp [key] <;> omega
  rw [← h.counts key hb cref] at hp
  obtain ⟨w, hw, he⟩ := List.countP_pos_iff.mp hp
  exact ⟨w, by simpa using hw, by simpa using he⟩

end Lynth.Sat.Proof
