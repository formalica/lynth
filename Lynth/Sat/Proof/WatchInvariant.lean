module

import all Lynth.Sat.Proof.PrepareSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: WatchInvariant. -/

namespace Lynth.Sat.Proof

def WatchRefs (s : Watch.WS) : Prop :=
  ∀ wl ∈ s.watches, ∀ w ∈ wl,
    w.cref < s.clauses.size ∧ 2 ≤ s.clauses[w.cref]!.lits.size

structure SoundInv (ρ : Valuation) (s : Watch.WS) (cap : Nat) : Prop where
  trail : StateTrailInv ρ s cap
  db : DatabaseHolds ρ s
  valid : DatabaseValid s
  refs : WatchRefs s

def Core (s : Watch.WS) := (s.clauses, s.watches, s.nvars, s.assign, s.trail, s.tlevel, s.clevel)

theorem SoundInv.frame {ρ : Valuation} {s s' : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (he : Core s' = Core s) : SoundInv ρ s' cap := by
  simp only [Core, Prod.mk.injEq] at he
  obtain ⟨hc, hw, hn, ha, ht, hl, _⟩ := he
  exact {
    trail := by simpa only [StateTrailInv, hn, ha, ht, hl] using h.trail
    db := by simpa only [DatabaseHolds, hc] using h.db
    valid := by simpa only [DatabaseValid, hc, hn] using h.valid
    refs := by simpa only [WatchRefs, hc, hw] using h.refs
  }

theorem SoundInv.enq {ρ : Valuation} {s s' : Watch.WS} {cap level : Nat}
    (h : SoundInv ρ s cap) (hlevel : cap ≤ level) {l : Lit} {reason : Option Nat}
    (hr : level = 0 → LitHolds ρ l) (he : Watch.enqLit s l reason level = (s', true)) :
    SoundInv ρ s' level := by
  have hf := enqLit_frame s l reason level
  rw [he] at hf
  dsimp only at hf
  exact {
    trail := enqLit_trail_inv h.trail hlevel hr he
    db := by simpa only [DatabaseHolds, hf.1] using h.db
    valid := by simpa only [DatabaseValid, hf.1, hf.2.1] using h.valid
    refs := by simpa only [WatchRefs, hf.1, hf.2.2.2] using h.refs
  }

theorem SoundInv.modifyClauses {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (i : Nat) (f : Watch.WClause → Watch.WClause)
    (hsize : ∀ c, (f c).lits.size = c.lits.size)
    (hmem : ∀ c l, l ∈ (f c).lits.toList ↔ l ∈ c.lits.toList) :
    SoundInv ρ { s with clauses := s.clauses.modify i f } cap := by
  refine ⟨h.trail, ?_, ?_, ?_⟩
  · intro j hj
    have hb : j < s.clauses.size := by simpa using hj
    change ClauseHolds ρ (s.clauses.modify i f)[j]!.lits.toList
    rw [getElem!_modify _ _ _ _ hb]
    split
    · obtain ⟨l, hl, ht⟩ := h.db j hb
      exact ⟨l, (hmem _ l).mpr hl, ht⟩
    · exact h.db j hb
  · intro j hj l hl
    have hb : j < s.clauses.size := by simpa using hj
    change l ∈ (s.clauses.modify i f)[j]!.lits.toList at hl
    rw [getElem!_modify _ _ _ _ hb] at hl
    split at hl
    · exact h.valid j hb l ((hmem _ l).mp hl)
    · exact h.valid j hb l hl
  · intro wl hwl w hw
    obtain ⟨hb, hlen⟩ := h.refs wl hwl w hw
    refine ⟨by simpa using hb, ?_⟩
    change 2 ≤ (s.clauses.modify i f)[w.cref]!.lits.size
    rw [getElem!_modify _ _ _ _ hb]
    split
    · simpa only [hsize] using hlen
    · exact hlen

theorem SoundInv.pushClause {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (c : Watch.WClause) (hc : ClauseHolds ρ c.lits.toList)
    (hv : ∀ l ∈ c.lits.toList, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars) :
    SoundInv ρ { s with clauses := s.clauses.push c } cap := by
  refine ⟨h.trail, ?_, ?_, ?_⟩
  · intro j hj
    change ClauseHolds ρ (s.clauses.push c)[j]!.lits.toList
    by_cases hb : j < s.clauses.size
    · rw [getElem!_push_old _ _ _ hb]
      exact h.db j hb
    · have he : j = s.clauses.size := by
        change j < (s.clauses.push c).size at hj
        rw [Array.size_push] at hj
        omega
      subst j
      rw [getElem!_push_last]
      exact hc
  · intro j hj l hl
    change l ∈ (s.clauses.push c)[j]!.lits.toList at hl
    by_cases hb : j < s.clauses.size
    · rw [getElem!_push_old _ _ _ hb] at hl
      exact h.valid j hb l hl
    · have he : j = s.clauses.size := by
        change j < (s.clauses.push c).size at hj
        rw [Array.size_push] at hj
        omega
      subst j
      rw [getElem!_push_last] at hl
      exact hv l hl
  · intro wl hwl w hw
    obtain ⟨hb, hlen⟩ := h.refs wl hwl w hw
    exact ⟨by simpa using Nat.lt_succ_of_lt hb,
      by simpa only [getElem!_push_old _ _ _ hb] using hlen⟩

theorem SoundInv.changeWatches {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (watches : Array (Array Watch.Watcher))
    (hw : ∀ wl ∈ watches, ∀ w ∈ wl,
      w.cref < s.clauses.size ∧ 2 ≤ s.clauses[w.cref]!.lits.size) :
    SoundInv ρ {s with watches := watches} cap :=
  ⟨h.trail, h.db, h.valid, hw⟩

theorem moveWatch_sound_inv {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (cref : Nat) (p : Int) (k : Nat) :
    SoundInv ρ (Watch.visitWatch.moveWatch s cref p k) cap := by
  unfold Watch.visitWatch.moveWatch
  apply h.modifyClauses
  · intro c
    dsimp only
    split <;> simp [Watch.swapLits]
  · intro c l
    dsimp only
    split <;> simp only [mem_swapLits]

theorem popTrail_static (s : Watch.WS) :
    (Watch.popTrail s).1.clauses = s.clauses ∧
    (Watch.popTrail s).1.watches = s.watches ∧
    (Watch.popTrail s).1.nvars = s.nvars := by
  unfold Watch.popTrail
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem SoundInv.pop {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) : SoundInv ρ (Watch.popTrail s).1 cap := by
  obtain ⟨hc, hw, hn⟩ := popTrail_static s
  exact {
    trail := popTrail_trail_inv h.trail
    db := by simpa only [DatabaseHolds, hc] using h.db
    valid := by simpa only [DatabaseValid, hc, hn] using h.valid
    refs := by simpa only [WatchRefs, hc, hw] using h.refs
  }

theorem backjump_go_static (blvl fuel : Nat) : ∀ (s : Watch.WS) (best : Nat),
    (Watch.backjump.go blvl s fuel best).clauses = s.clauses ∧
    (Watch.backjump.go blvl s fuel best).watches = s.watches ∧
    (Watch.backjump.go blvl s fuel best).nvars = s.nvars := by
  induction fuel with
  | zero => intros; exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro s best
    simp only [Watch.backjump.go]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨hc, hw, hn⟩ := popTrail_static s
        obtain ⟨hc', hw', hn'⟩ := ih (Watch.popTrail s).1 _
        exact ⟨hc'.trans hc, hw'.trans hw, hn'.trans hn⟩

theorem SoundInv.backjump {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (blvl : Nat) : SoundInv ρ (Watch.backjump s blvl) blvl := by
  obtain ⟨hc, hw, hn⟩ := backjump_go_static blvl s.nvars s s.nvars
  exact {
    trail := backjump_trail_inv h.trail blvl
    db := by simpa only [Watch.backjump, DatabaseHolds, hc] using h.db
    valid := by simpa only [Watch.backjump, DatabaseValid, hc, hn] using h.valid
    refs := by simpa only [Watch.backjump, WatchRefs, hc, hw] using h.refs
  }

end Lynth.Sat.Proof


namespace Lynth.Sat.Proof

theorem SoundInv.modifyWatches {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (i : Nat) (f : Array Watch.Watcher → Array Watch.Watcher)
    (hf : ∀ wl ∈ s.watches, ∀ w ∈ f wl,
      w.cref < s.clauses.size ∧ 2 ≤ s.clauses[w.cref]!.lits.size) :
    SoundInv ρ {s with watches := s.watches.modify i f} cap := by
  apply h.changeWatches
  exact array_forall_modify h.refs i f hf

theorem SoundInv.addWatch {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (i : Nat) (w : Watch.Watcher)
    (hw : w.cref < s.clauses.size ∧ 2 ≤ s.clauses[w.cref]!.lits.size) :
    SoundInv ρ {s with watches := s.watches.modify i (·.push w)} cap := by
  apply h.modifyWatches
  intro wl hwl w' hw'
  rcases Array.mem_push.mp hw' with hh | rfl
  · exact h.refs wl hwl w' hh
  · exact hw

private theorem forall_mem_setBack_pop {α : Type} [Inhabited α]
    {xs : Array α} {P : α → Prop} (h : ∀ x ∈ xs, P x) (i : Nat) :
    ∀ x ∈ (xs.setIfInBounds i xs.back!).pop, P x := by
  by_cases he : xs = #[]
  · simp [he]
  · obtain ⟨ys, last, hxs⟩ := Array.exists_push_of_ne_empty he
    apply array_forall_pop
    intro x hx
    rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | hx
    · exact h x hx
    · rw [hx]
      apply h
      rw [hxs]
      simp

theorem SoundInv.removeWatch {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (i j : Nat) :
    SoundInv ρ {s with watches := s.watches.modify i (fun wl => (wl.setIfInBounds j wl.back!).pop)} cap := by
  apply h.modifyWatches
  intro wl hwl
  exact forall_mem_setBack_pop (h.refs wl hwl) j

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem Core.clevel_eq {s s' : Watch.WS} (h : Core s' = Core s) : s'.clevel = s.clevel := by
  simp only [Core, Prod.mk.injEq] at h
  exact h.2.2.2.2.2.2

theorem SoundInv.setClevel {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (level : Nat) : SoundInv ρ {s with clevel := level} cap :=
  ⟨h.trail, h.db, h.valid, h.refs⟩

theorem backjump_go_clevel (blvl fuel : Nat) : ∀ (s : Watch.WS) (best : Nat),
    (Watch.backjump.go blvl s fuel best).clevel = blvl := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro s best
    simp only [Watch.backjump.go]
    split
    · rfl
    · split
      · rfl
      · exact ih _ _

theorem backjump_clevel (s : Watch.WS) (blvl : Nat) :
    (Watch.backjump s blvl).clevel = blvl := backjump_go_clevel blvl s.nvars s s.nvars

theorem moveToFront_core (s : Watch.WS) (v : Nat) : Core (Watch.moveToFront s v) = Core s := by
  unfold Watch.moveToFront
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

theorem bumpVmtf_core (s : Watch.WS) (vars : List Nat) : Core (Watch.bumpVmtf s vars) = Core s := by
  unfold Watch.bumpVmtf
  dsimp only
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := fun s' => Core s' = Core s)
  · rfl
  · intro st hst pair hpair
    split
    · exact hst
    · exact (moveToFront_core st _).trans hst

theorem getNext_go_core (s : Watch.WS) (cur fuel : Nat) (onlyBranch : Bool) :
    Core (Watch.getNext.go s cur fuel onlyBranch).1 = Core s := by
  fun_induction Watch.getNext.go s cur fuel onlyBranch <;> simp_all [Core]

theorem getNext_core (s : Watch.WS) : Core (Watch.getNext s).1 = Core s := by
  unfold Watch.getNext
  split
  · rename_i s' he
    have hh := getNext_go_core s s.vsearch (s.nvars + 1) true
    rw [he] at hh
    exact (getNext_go_core s' s'.vsearch (s'.nvars + 1) false).trans hh
  · rename_i r he
    exact getNext_go_core s s.vsearch (s.nvars + 1) true

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem Core.clauses_eq {s s' : Watch.WS} (h : Core s' = Core s) : s'.clauses = s.clauses :=
  congrArg Prod.fst h

def learntWatched (s : Watch.WS) (arr : Array Int) (nc : Nat) : Watch.WS :=
  match arr[0]?, arr[1]? with
  | some l0, some l1 =>
    let ws := s.watches.modify (Watch.widx (-l0)) (·.push {cref := nc, blocker := l1})
    let ws := ws.modify (Watch.widx (-l1)) (·.push {cref := nc, blocker := l0})
    {s with watches := ws}
  | _, _ => s

theorem learntWatched_inv {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (arr : Array Int) (nc : Nat) (hc : nc < s.clauses.size)
    (hsize : s.clauses[nc]!.lits.size = arr.size) :
    SoundInv ρ (learntWatched s arr nc) cap := by
  unfold learntWatched
  split
  · rename_i l0 l1 h0 h1
    have hlen : 2 ≤ s.clauses[nc]!.lits.size := by
      rw [hsize]
      obtain ⟨hb, _⟩ := Array.getElem?_eq_some_iff.mp h1
      omega
    exact (h.addWatch (Watch.widx (-l0)) {cref := nc, blocker := l1} ⟨hc, hlen⟩).addWatch
      (Watch.widx (-l1)) {cref := nc, blocker := l0} ⟨hc, hlen⟩
  · exact h

theorem learntWatched_clevel (s : Watch.WS) (arr : Array Int) (nc : Nat) :
    (learntWatched s arr nc).clevel = s.clevel := by unfold learntWatched; split <;> rfl

end Lynth.Sat.Proof
