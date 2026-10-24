module

import all Lynth.Sat.Proof.AnalysisProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: FiniteProgress. -/

namespace Lynth.Sat.Proof

def literalUniverse (n : Nat) : Finset Int :=
  (Finset.range (n+1)).image Int.ofNat ∪ (Finset.range (n+1)).image (fun v => -(Int.ofNat v))

theorem mem_literalUniverse {l : Int} {n : Nat} (h : l.natAbs ≤ n) : l ∈ literalUniverse n := by
  cases l with
  | ofNat k =>
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le h), rfl⟩
  | negSucc k =>
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k+1, Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le h), rfl⟩

def clauseUniverse (n : Nat) : Finset (Finset Int) := (literalUniverse n).powerset

def knownClauses (cs : Array Watch.WClause) : Finset (Finset Int) :=
  (cs.toList.map fun c => c.lits.toList.toFinset).toFinset

theorem mem_knownClauses {cs : Array Watch.WClause} {cl : Finset Int} :
    cl ∈ knownClauses cs ↔ ∃ i, i < cs.size ∧ cl = cs[i]!.lits.toList.toFinset := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨i, hi, hec⟩ := Array.mem_iff_getElem.mp (show c ∈ cs from by simpa using hc)
    exact ⟨i, hi, by rw [getElem!_pos cs i hi, hec]; exact he.symm⟩
  · rintro ⟨i, hi, rfl⟩
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨cs[i]!, by simpa using getElem!_mem cs i hi, rfl⟩

theorem knownClauses_subset {s : Watch.WS} (hv : DatabaseValid s) :
    knownClauses s.clauses ⊆ clauseUniverse s.nvars := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := mem_knownClauses.mp hc
  apply Finset.mem_powerset.mpr
  intro l hl
  exact mem_literalUniverse (hv i hi l (List.mem_toFinset.mp hl)).2

theorem ClausesEquiv.knownClauses {a b : Array Watch.WClause} (h : ClausesEquiv a b) :
    knownClauses a = knownClauses b := by
  have he : ∀ i, i < a.size → a[i]!.lits.toList.toFinset = b[i]!.lits.toList.toFinset := by
    intro i hi
    apply Finset.ext
    intro l
    simpa only [List.mem_toFinset] using (h.2 i hi).1 l
  apply Finset.ext
  intro c
  simp only [mem_knownClauses]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [← h.1]; exact hi, he i hi⟩
  · rintro ⟨i, hi, hc⟩
    have hi' : i < a.size := by rw [h.1]; exact hi
    exact ⟨i, hi', hc.trans (he i hi').symm⟩

theorem knownClauses_push (cs : Array Watch.WClause) (c : Watch.WClause) :
    knownClauses (cs.push c) = insert c.lits.toList.toFinset (knownClauses cs) := by
  simp [knownClauses, Finset.union_singleton]

def remainingClauses (s : Watch.WS) : Nat :=
  (clauseUniverse s.nvars \ knownClauses s.clauses).card

theorem fresh_clause_decreases {s : Watch.WS} {c : Watch.WClause}
    (hv : ∀ l ∈ c.lits.toList, l.natAbs ≤ s.nvars)
    (hn : c.lits.toList.toFinset ∉ knownClauses s.clauses) :
    remainingClauses {s with clauses := s.clauses.push c} + 1 = remainingClauses s := by
  have hu : c.lits.toList.toFinset ∈ clauseUniverse s.nvars := by
    apply Finset.mem_powerset.mpr
    intro l hl
    exact mem_literalUniverse (hv l (List.mem_toFinset.mp hl))
  have hm : c.lits.toList.toFinset ∈ clauseUniverse s.nvars \ knownClauses s.clauses :=
    Finset.mem_sdiff.mpr ⟨hu, hn⟩
  unfold remainingClauses
  dsimp only
  rw [knownClauses_push, Finset.sdiff_insert]
  exact Finset.card_erase_add_one hm


theorem BasicInv.learnt_fresh {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hlow : WatchLow s) {cl : Clause} (hf : ∀ l ∈ cl, Watch.litUnsat s l = true)
    (hc : (cl.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length = 1) :
    cl.toFinset ∉ knownClauses s.clauses := by
  intro hm
  obtain ⟨i, hi, he⟩ := mem_knownClauses.mp hm
  apply h.unique_fresh hlow hf hc i hi
  intro l
  simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun c : Finset Int => l ∈ c) he)

theorem doubling_reaches (fuel threshold : Nat) : threshold ≤ Nat.max fuel 1 * 2^threshold := by
  have hp : ∀ n : Nat, n ≤ 2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ]
      have hpos : 0 < 2^n := Nat.pow_pos (by decide)
      omega
  apply Nat.le_trans (hp threshold)
  have hbase : 1 ≤ Nat.max fuel 1 := Nat.le_max_right _ _
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^threshold) hbase

def searchRank (s : Watch.WS) (sinceR : Nat) : Nat :=
  (remainingClauses s * 2 + if sinceR = 0 then 0 else 1) * (s.nvars + 1) + (s.nvars - s.trail.size)

theorem searchRank_propagation {s t : Watch.WS} (sinceR : Nat)
    (hr : remainingClauses t = remainingClauses s) (hn : t.nvars = s.nvars)
    (ht : s.trail.size ≤ t.trail.size) : searchRank t sinceR ≤ searchRank s sinceR := by
  unfold searchRank
  rw [hr, hn]
  omega

theorem searchRank_decision {s t : Watch.WS} (sinceR : Nat)
    (hr : remainingClauses t = remainingClauses s) (hn : t.nvars = s.nvars)
    (ht : s.trail.size < t.trail.size) (hb : t.trail.size ≤ t.nvars) :
    searchRank t sinceR < searchRank s sinceR := by
  unfold searchRank
  rw [hr, hn]
  omega

theorem searchRank_restart {s t : Watch.WS} {sinceR : Nat} (hpos : 0 < sinceR)
    (hr : remainingClauses t = remainingClauses s) (hn : t.nvars = s.nvars) :
    searchRank t 0 < searchRank s sinceR := by
  simp only [searchRank, hr, hn, ↓reduceIte, Nat.add_zero, show sinceR ≠ 0 by omega]
  rw [Nat.add_mul]
  simp only [Nat.one_mul]
  omega

theorem searchRank_learning {s t : Watch.WS} (sinceR : Nat)
    (hr : remainingClauses t + 1 = remainingClauses s) (hn : t.nvars = s.nvars) :
    searchRank t (sinceR+1) < searchRank s sinceR := by
  unfold searchRank
  rw [← hr, hn]
  simp only [Nat.add_eq_zero, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_mul, Nat.one_mul]
  split <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.add_mul] <;> omega

end Lynth.Sat.Proof
