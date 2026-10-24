module

import all Lynth.Sat.Proof.WatchProgressBase
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: WatchDynamics. -/

namespace Lynth.Sat.Proof

theorem swap_left (a : Array Int) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (Watch.swapLits a i j)[i]! = a[j]! := by
  rw [getElem!_pos _ i (by simpa [Watch.swapLits] using hi)]
  change (a.swapIfInBounds i j)[i]'(by simpa using hi) = a[j]!
  rw [Array.getElem_swapIfInBounds_left hj]
  exact (getElem!_pos a j hj).symm

theorem swap_right (a : Array Int) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (Watch.swapLits a i j)[j]! = a[i]! := by
  rw [getElem!_pos _ j (by simpa [Watch.swapLits] using hj)]
  change (a.swapIfInBounds i j)[j]'(by simpa using hj) = a[i]!
  rw [Array.getElem_swapIfInBounds_right hi]
  exact (getElem!_pos a i hi).symm

theorem swap_other (a : Array Int) (i j k : Nat) (hk : k < a.size) (hki : k ≠ i) (hkj : k ≠ j) :
    (Watch.swapLits a i j)[k]! = a[k]! := by
  rw [getElem!_pos _ k (by simpa [Watch.swapLits] using hk)]
  change (a.swapIfInBounds i j)[k]'(by simpa using hk) = a[k]!
  rw [Array.getElem_swapIfInBounds_of_ne_of_ne hki hkj]
  exact (getElem!_pos a k hk).symm

theorem moveWatch_heads (s : Watch.WS) (cref : Nat) (p : Int) (k : Nat)
    (hc : cref < s.clauses.size) (hk2 : 2 ≤ k) (hk : k < s.clauses[cref]!.lits.size) :
    let c := s.clauses[cref]!
    let t := Watch.visitWatch.moveWatch s cref p k
    t.clauses[cref]!.lits[0]! = c.lits[k]! ∧
      t.clauses[cref]!.lits[1]! =
        (if c.lits[0]!.natAbs == p.natAbs then c.lits[1]! else c.lits[0]!) := by
  dsimp only
  unfold Watch.visitWatch.moveWatch
  dsimp only
  rw [getElem!_modify _ _ _ _ hc]
  simp only [↓reduceIte]
  split
  · rw [swap_right _ k 0 hk (by omega), swap_other _ k 0 1 (by omega) (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [swap_right _ 1 0 (by simpa [Watch.swapLits] using (show 1 < s.clauses[cref]!.lits.size by omega))
          (by simpa [Watch.swapLits] using (show 0 < s.clauses[cref]!.lits.size by omega)),
      swap_left _ 1 0 (by simpa [Watch.swapLits] using (show 1 < s.clauses[cref]!.lits.size by omega))
          (by simpa [Watch.swapLits] using (show 0 < s.clauses[cref]!.lits.size by omega)),
      swap_right _ k 1 hk (by omega), swap_other _ k 1 0 (by omega) (by omega) (by omega)]
    exact ⟨rfl, rfl⟩

theorem scanGo_some (s : Watch.WS) (c : Watch.WClause) (lo hi : Nat) {k : Nat}
    (h : Watch.scanGo s c lo hi = some k) : lo ≤ k ∧ k < hi ∧ k < c.lits.size ∧
      Watch.litUnsat s c.lits[k]! ≠ true := by
  fun_induction Watch.scanGo s c lo hi
  · rename_i i hn
    rw [Watch.scanGo.eq_def, if_pos hn] at h
    contradiction
  · rename_i i hn hb
    rw [Watch.scanGo.eq_def, if_neg hn, if_pos hb] at h
    have he : i = k := Option.some.inj h
    subst k
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
    exact ⟨Nat.le_refl _, by omega, hb.1, Bool.eq_false_iff.mp hb.2⟩
  · rename_i i hn hb ih
    rw [Watch.scanGo.eq_def, if_neg hn, if_neg hb] at h
    have hh := ih h
    exact ⟨by omega, hh.2⟩

theorem findNewWatch_some {s t : Watch.WS} {cref k : Nat} {p : Int}
    (h : Watch.visitWatch.findNewWatch s cref p = (t, some k)) :
    t = Watch.visitWatch.moveWatch s cref p k ∧ 2 ≤ k ∧ k < s.clauses[cref]!.lits.size ∧
      Watch.litUnsat s s.clauses[cref]!.lits[k]! ≠ true := by
  unfold Watch.visitWatch.findNewWatch at h
  dsimp only at h
  split at h
  · rename_i i hi
    obtain ⟨he, hk⟩ := Prod.mk.inj h
    have hik : i = k := Option.some.inj hk
    subst k
    obtain ⟨hlo, _, hsize, hnonfalse⟩ := scanGo_some _ _ _ _ hi
    have h2 : 2 ≤ Nat.max (Nat.min s.clauses[cref]!.search s.clauses[cref]!.lits.size) 2 := Nat.le_max_right _ _
    exact ⟨he.symm, by omega, hsize, hnonfalse⟩
  · split at h
    · rename_i i hi
      obtain ⟨he, hk⟩ := Prod.mk.inj h
      have hik : i = k := Option.some.inj hk
      subst k
      obtain ⟨hlo, _, hsize, hnonfalse⟩ := scanGo_some _ _ _ _ hi
      exact ⟨he.symm, hlo, hsize, hnonfalse⟩
    · simp at h

def PairCount (c : Watch.WClause) (key : Nat) : Nat :=
  if 2 ≤ c.lits.size then
    (if key = Watch.widx (-c.lits[0]!) then 1 else 0) +
    (if key = Watch.widx (-c.lits[1]!) then 1 else 0)
  else 0

def ExpectedCount (clauses : Array Watch.WClause) (key cref : Nat) : Nat :=
  if cref < clauses.size then PairCount clauses[cref]! key else 0

structure WatchTable (s : Watch.WS) : Prop where
  size : s.watches.size = 2 * s.nvars
  refs : WatchRefs s
  counts : ∀ key, key < s.watches.size → ∀ cref,
    watchCount s.watches key cref = ExpectedCount s.clauses key cref
  blockers : ∀ key, key < s.watches.size → ∀ w ∈ s.watches[key]!,
    w.blocker ∈ s.clauses[w.cref]!.lits.toList

def WatchSafe (s : Watch.WS) : Prop :=
  ∀ key, key < s.watches.size → ∀ w ∈ s.watches[key]!, ∀ l,
    key = Watch.widx (-l) → Watch.litUnsat s l = true → s.tpos[l.natAbs - 1]! < s.qhead →
      ∃ t ∈ s.clauses[w.cref]!.lits.toList, Watch.litSat s t = true ∧
        Watch.levelOf s t.natAbs ≤ Watch.levelOf s l.natAbs

def WatchSafeAt (s : Watch.WS) (p : Int) (j : Nat) : Prop :=
  ∀ key, key < s.watches.size → ∀ i, i < s.watches[key]!.size →
    (key ≠ Watch.widx p ∨ i < j) → ∀ l,
    key = Watch.widx (-l) → Watch.litUnsat s l = true → s.tpos[l.natAbs - 1]! < s.qhead →
      ∃ t ∈ s.clauses[s.watches[key]![i]!.cref]!.lits.toList, Watch.litSat s t = true ∧
        Watch.levelOf s t.natAbs ≤ Watch.levelOf s l.natAbs

end Lynth.Sat.Proof
