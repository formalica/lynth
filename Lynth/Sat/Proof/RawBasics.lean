module

import all Lynth.Sat.Proof.WatchDynamics
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: RawBasics. -/

namespace Lynth.Sat.Proof

def DatabaseNodup (s : Watch.WS) : Prop :=
  ∀ i, i < s.clauses.size → s.clauses[i]!.lits.toList.Nodup

/-- Literal membership and length, independently of clause order. -/
def ClausesEquiv (a b : Array Watch.WClause) : Prop :=
  a.size = b.size ∧ ∀ i, i < a.size →
    (∀ l, l ∈ a[i]!.lits.toList ↔ l ∈ b[i]!.lits.toList) ∧ a[i]!.lits.size = b[i]!.lits.size

theorem ClausesEquiv.modify (cs : Array Watch.WClause) (i : Nat) (f : Watch.WClause → Watch.WClause)
    (hsz : ∀ c, (f c).lits.size = c.lits.size)
    (hmem : ∀ c l, l ∈ (f c).lits.toList ↔ l ∈ c.lits.toList) :
    ClausesEquiv (cs.modify i f) cs := by
  refine ⟨by simp, ?_⟩
  intro j hj
  have hj' : j < cs.size := by simpa using hj
  rw [getElem!_modify _ _ _ _ hj']
  split
  · exact ⟨hmem _, hsz _⟩
  · exact ⟨fun _ => Iff.rfl, rfl⟩

theorem ClausesEquiv.valid {s t : Watch.WS} (h : ClausesEquiv t.clauses s.clauses)
    (hn : t.nvars = s.nvars) (hv : DatabaseValid s) : DatabaseValid t := by
  intro i hi l hl
  rw [hn]
  exact hv i (by rw [← h.1]; exact hi) l (((h.2 i hi).1 l).mp hl)

theorem ClausesEquiv.nodup {s t : Watch.WS} (h : ClausesEquiv t.clauses s.clauses)
    (hn : DatabaseNodup s) : DatabaseNodup t := by
  intro i hi
  apply nodup_of_mem_length (hn i (by rw [← h.1]; exact hi)) ((h.2 i hi).1)
  simpa using (h.2 i hi).2

theorem ClausesEquiv.reason {s t : Watch.WS} (h : ClausesEquiv t.clauses s.clauses)
    (ht : t.trail = s.trail) (hl : t.tlevel = s.tlevel) (hr : t.reason = s.reason)
    (hs : ReasonInv s) : ReasonInv t := by
  intro j hj
  have hj' : j < s.trail.size := by simpa only [ht] using hj
  have hh := hs j hj'
  unfold ReasonInv at hs
  rw [ht, hr, hl]
  cases hopt : s.reason[s.trail[j]!.natAbs - 1]! with
  | none => simpa only [hopt] using hh
  | some c =>
    simp only [hopt] at hh
    have hc : c < t.clauses.size := by rw [h.1]; exact hh.1
    refine ⟨hc, ((h.2 c hc).1 _).mpr hh.2.1, ?_⟩
    intro l hl' hne
    exact hh.2.2 l (((h.2 c hc).1 l).mp hl') hne

theorem moveWatch_clause_equiv (s : Watch.WS) (cref : Nat) (p : Int) (k : Nat) :
    ClausesEquiv (Watch.visitWatch.moveWatch s cref p k).clauses s.clauses := by
  unfold Watch.visitWatch.moveWatch
  dsimp only
  apply ClausesEquiv.modify
  · intro c
    split <;> simp [Watch.swapLits]
  · intro c l
    split <;> simp only [mem_swapLits]

theorem swap_clause_equiv (s : Watch.WS) (cref : Nat) :
    ClausesEquiv (s.clauses.modify cref fun c => {c with lits := Watch.swapLits c.lits 0 1}) s.clauses := by
  apply ClausesEquiv.modify
  · intro c; simp [Watch.swapLits]
  · intro c l; exact mem_swapLits _ _ _ _

structure SameData (s t : Watch.WS) : Prop where
  clauses : s.clauses = t.clauses
  watches : s.watches = t.watches
  nvars : s.nvars = t.nvars
  assign : s.assign = t.assign
  alevel : s.alevel = t.alevel
  reason : s.reason = t.reason
  tpos : s.tpos = t.tpos
  trail : s.trail = t.trail
  tlevel : s.tlevel = t.tlevel
  qhead : s.qhead = t.qhead
  clevel : s.clevel = t.clevel

theorem SameData.refl (s : Watch.WS) : SameData s s := by constructor <;> rfl

theorem SameData.trans {s t u : Watch.WS} (h : SameData s t) (h' : SameData t u) : SameData s u := by
  exact ⟨h.clauses.trans h'.clauses, h.watches.trans h'.watches, h.nvars.trans h'.nvars,
    h.assign.trans h'.assign, h.alevel.trans h'.alevel, h.reason.trans h'.reason,
    h.tpos.trans h'.tpos, h.trail.trans h'.trail, h.tlevel.trans h'.tlevel,
    h.qhead.trans h'.qhead, h.clevel.trans h'.clevel⟩

theorem moveToFront_data (s : Watch.WS) (v : Nat) : SameData (Watch.moveToFront s v) s := by
  unfold Watch.moveToFront
  split
  · exact SameData.refl s
  · dsimp only
    split <;> split <;> constructor <;> rfl

theorem bumpVmtf_data (s : Watch.WS) (vars : List Nat) : SameData (Watch.bumpVmtf s vars) s := by
  unfold Watch.bumpVmtf
  dsimp only
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := fun t => SameData t s)
  · exact SameData.refl s
  · intro t ht pair hp
    split
    · exact ht
    · exact (moveToFront_data t _).trans ht

theorem getNext_go_data (s : Watch.WS) (cur fuel : Nat) (onlyBranch : Bool) :
    SameData (Watch.getNext.go s cur fuel onlyBranch).1 s := by
  fun_induction Watch.getNext.go s cur fuel onlyBranch
  all_goals first | assumption | constructor <;> rfl

theorem getNext_data (s : Watch.WS) : SameData (Watch.getNext s).1 s := by
  unfold Watch.getNext
  split
  · rename_i t he
    have hh := getNext_go_data s s.vsearch (s.nvars + 1) true
    rw [he] at hh
    exact (getNext_go_data t t.vsearch (t.nvars + 1) false).trans hh
  · exact getNext_go_data s s.vsearch (s.nvars + 1) true

/-- Every original clause is a consequence of the current database.
    This does not assert that either database is satisfiable. -/
def CoversInput (cnf : CNF) (s : Watch.WS) : Prop :=
  ∀ ρ, DatabaseHolds ρ s → ∀ cl ∈ cnf, ClauseHolds ρ cl

def QueueCurrent (s : Watch.WS) : Prop :=
  s.qhead ≤ s.trail.size ∧ ∀ i, s.qhead ≤ i → i < s.trail.size → s.tlevel[i]! = s.clevel

structure RawInv (cnf : CNF) (s : Watch.WS) : Prop where
  shape : StateShape s s.clevel
  metadata : TrailMetadata s
  reason : ReasonInv s
  valid : DatabaseValid s
  nodup : DatabaseNodup s
  table : WatchTable s
  queue : QueueCurrent s
  nonempty : ∀ c, c < s.clauses.size → 0 < s.clauses[c]!.lits.size

  input : CoversInput cnf s
  nvars : numVars cnf = s.nvars

structure BasicInv (cnf : CNF) (s : Watch.WS) extends RawInv cnf s : Prop where
  units : ∀ c, c < s.clauses.size → s.clauses[c]!.lits.size = 1 →
    Watch.litSat s s.clauses[c]!.lits[0]! = true ∧ Watch.levelOf s s.clauses[c]!.lits[0]!.natAbs = 0

end Lynth.Sat.Proof
