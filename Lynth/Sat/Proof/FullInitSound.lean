module

import all Lynth.Sat.Proof.EnqueueProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: FullInitSound. -/

namespace Lynth.Sat.Proof

theorem enqUnits_sound (refs : List Nat) :
    ∀ (s s' : Watch.WS), SoundInv ρ s 0 → (∀ i ∈ refs, i < s.clauses.size) →
      Watch.mkWS.enqUnits s refs = some s' → SoundInv ρ s' 0 ∧ s'.clevel = s.clevel := by
  induction refs with
  | nil =>
    intro s s' h href he
    simp only [Watch.mkWS.enqUnits, Option.some.injEq] at he
    subst s'
    exact ⟨h, rfl⟩
  | cons cref refs ih =>
    intro s s' h href he
    simp only [Watch.mkWS.enqUnits] at he
    split at he
    · exact ih s s' h (fun i hh => href i (by simp [hh])) he
    · rename_i hsz
      have hsz' : s.clauses[cref]!.lits.size = 1 := by simpa using hsz
      have hb := href cref (by simp)
      obtain ⟨l, hl, ht⟩ := h.db cref hb
      have heq := singleton_array_mem hsz' hl
      subst l
      split at he
      · rename_i s1 hstep
        have h1 := h.enq (Nat.le_refl 0) (fun _ => ht) hstep
        have hf := enqLit_frame s s.clauses[cref]!.lits[0]! (some cref) 0
        rw [hstep] at hf
        obtain ⟨hout, hlev⟩ := ih s1 s' h1 (fun i hh => by
          rw [hf.1]
          exact href i (by simp [hh])) he
        exact ⟨hout, hlev.trans hf.2.2.1⟩
      · simp at he

private theorem refs_add (clauses : Array Watch.WClause) (watches : Array (Array Watch.Watcher))
    (h : ∀ wl ∈ watches, ∀ w ∈ wl,
      w.cref < clauses.size ∧ 2 ≤ clauses[w.cref]!.lits.size)
    (i : Nat) (w : Watch.Watcher)
    (hw : w.cref < clauses.size ∧ 2 ≤ clauses[w.cref]!.lits.size) :
    ∀ wl ∈ watches.modify i (·.push w), ∀ w' ∈ wl,
      w'.cref < clauses.size ∧ 2 ≤ clauses[w'.cref]!.lits.size := by
  apply array_forall_modify h
  intro wl hwl w' hw'
  rcases Array.mem_push.mp hw' with hh | rfl
  · exact h wl hwl w' hh
  · exact hw

theorem initial_watches_refs (clauses : Array Watch.WClause) (nvars : Nat) :
    let watches := (List.range clauses.size).foldl (fun (watches : Array (Array Watch.Watcher)) cref =>
      if 1 < clauses[cref]!.lits.size then
        let l0 := clauses[cref]!.lits[0]!
        let l1 := clauses[cref]!.lits[1]!
        let ws := watches.modify (Watch.widx (-l0)) (·.push {cref := cref, blocker := l1})
        ws.modify (Watch.widx (-l1)) (·.push {cref := cref, blocker := l0})
      else watches) (Array.replicate (2 * nvars) #[])
    ∀ wl ∈ watches, ∀ w ∈ wl,
      w.cref < clauses.size ∧ 2 ≤ clauses[w.cref]!.lits.size := by
  dsimp only
  apply List.foldlRecOn (motive := fun (watches : Array (Array Watch.Watcher)) => ∀ wl ∈ watches, ∀ w ∈ wl,
    w.cref < clauses.size ∧ 2 ≤ clauses[w.cref]!.lits.size)
  · intro wl hwl w hw
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hwl
    simp only [Array.getElem_replicate] at he
    rw [← he] at hw
    simp at hw
  · intro ws hws cref href
    have hb := List.mem_range.mp href
    split
    · rename_i hlen
      have h2 : 2 ≤ clauses[cref]!.lits.size := by omega
      apply refs_add
      · apply refs_add clauses ws hws
        exact ⟨hb, h2⟩
      · exact ⟨hb, h2⟩
    · exact hws

private theorem fullInit_ite_pure_yield {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (pure (ForInStep.yield a) : Option _) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if p then a else b)) := by split <;> rfl

theorem mkWS_sound {ρ : Valuation} {cnf : CNF}
    (h : ∀ cl ∈ cnf, ClauseHolds ρ cl) (branch : Std.HashSet Nat) {s : Watch.WS}
    (he : Watch.mkWS cnf branch = some s) : SoundInv ρ s 0 ∧ s.clevel = 0 := by
  unfold Watch.mkWS at he
  dsimp only at he
  split at he
  · simp at he
  · simp only [Array.forIn_pure_yield_eq_foldl, pure_bind, fullInit_ite_pure_yield,
      List.forIn_pure_yield_eq_foldl] at he
    split at he
    · simp at he
    · rename_i s' hunits
      have hs := Option.some.inj he
      subst s
      apply enqUnits_sound _ _ s' ?_ ?_ hunits
      · refine ⟨initial_trail_inv ρ _, ?_, ?_, ?_⟩
        · intro i hi
          exact (initial_clauses ρ cnf h _
            (Array.mem_iff_getElem.mpr ⟨i, hi, (getElem!_pos _ i hi).symm⟩)).1
        · intro i hi l hl
          exact (initial_clauses ρ cnf h _
            (Array.mem_iff_getElem.mpr ⟨i, hi, (getElem!_pos _ i hi).symm⟩)).2 l hl
        · exact initial_watches_refs _ (numVars cnf)
      · intro i hi
        exact List.mem_range.mp hi

end Lynth.Sat.Proof
