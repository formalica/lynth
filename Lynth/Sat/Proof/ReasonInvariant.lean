module

import all Lynth.Sat.Proof.TrailMetadata
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: ReasonInvariant. -/

namespace Lynth.Sat.Proof

/-- Reasons refer strictly backwards on the trail. Decisions are first
    at a positive level. This property does not assume satisfiability. -/
def ReasonInv (s : Watch.WS) : Prop :=
  ∀ j, j < s.trail.size →
    match s.reason[s.trail[j]!.natAbs - 1]! with
    | none => 0 < s.tlevel[j]! ∧ ∀ i, i < j → s.tlevel[i]! < s.tlevel[j]!
    | some c => c < s.clauses.size ∧ s.trail[j]! ∈ s.clauses[c]!.lits.toList ∧
        ∀ l ∈ s.clauses[c]!.lits.toList, l ≠ s.trail[j]! →
          ∃ i, i < j ∧ s.trail[i]! = -l

def EnqReason (s : Watch.WS) (l : Lit) (reason : Option Nat) (level : Nat) : Prop :=
  match reason with
  | none => 0 < level ∧ ∀ i, i < s.trail.size → s.tlevel[i]! < level
  | some c => c < s.clauses.size ∧ l ∈ s.clauses[c]!.lits.toList ∧
      ∀ m ∈ s.clauses[c]!.lits.toList, m ≠ l → Watch.litUnsat s m = true

theorem ReasonInv.enq {s t : Watch.WS} {cap level : Nat}
    (h : ReasonInv s) (hm : TrailMetadata s) (hs : StateShape s cap)
    {l : Lit} {reason : Option Nat} (hr : EnqReason s l reason level)
    (he : Watch.enqLit s l reason level = (t, true)) : ReasonInv t := by
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hvalid
    split at he
    · have ht : s = t := by injection he
      exact ht ▸ h
    · rename_i hunset
      have hv := hvalid
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hv
      have hb : l.natAbs - 1 < s.reason.size := by rw [hm.reasonSize, ← hs.assignSize]; omega
      have ht := congrArg Prod.fst he
      dsimp only at ht
      rw [← ht]
      intro j hj
      change j < (s.trail.push l).size at hj
      simp only [Array.size_push] at hj
      by_cases hjold : j < s.trail.size
      · have hjmem : s.trail[j]! ∈ s.trail.toList := by simpa using getElem!_mem s.trail j hjold
        have hjv := hs.valid _ hjmem
        have hne : l.natAbs - 1 ≠ s.trail[j]!.natAbs - 1 := by
          intro heq
          have hva : l.natAbs = s.trail[j]!.natAbs := by omega
          apply hunset
          simpa only [hva] using litSat_implies_isSet (hs.trail_sat hjmem)
        change match (s.reason.setIfInBounds (l.natAbs - 1) reason)[(s.trail.push l)[j]!.natAbs - 1]! with
          | none => 0 < (s.tlevel.push level)[j]! ∧ ∀ i, i < j → (s.tlevel.push level)[i]! < (s.tlevel.push level)[j]!
          | some c => c < s.clauses.size ∧ (s.trail.push l)[j]! ∈ s.clauses[c]!.lits.toList ∧
              ∀ m ∈ s.clauses[c]!.lits.toList, m ≠ (s.trail.push l)[j]! →
                ∃ i, i < j ∧ (s.trail.push l)[i]! = -m
        rw [getElem!_push_old _ _ _ hjold,
          getElem!_setIfInBounds _ _ _ _ (by rw [hm.reasonSize]; omega), ite_eq_right hne]
        have hh := h j hjold
        cases hro : s.reason[s.trail[j]!.natAbs - 1]! with
        | none =>
          simp only [hro] at hh
          dsimp only
          rw [getElem!_push_old _ _ _ (by rw [hs.levelSize]; exact hjold)]
          refine ⟨hh.1, ?_⟩
          intro i hi
          rw [getElem!_push_old _ _ _ (by rw [hs.levelSize]; omega)]
          exact hh.2 i hi
        | some c =>
          simp only [hro] at hh
          dsimp only
          refine ⟨hh.1, hh.2.1, ?_⟩
          intro m hmem hne'
          obtain ⟨i, hi, ht⟩ := hh.2.2 m hmem hne'
          exact ⟨i, hi, by rw [getElem!_push_old _ _ _ (by omega)]; exact ht⟩
      · have hjlast : j = s.trail.size := by omega
        subst j
        change match (s.reason.setIfInBounds (l.natAbs - 1) reason)[(s.trail.push l)[s.trail.size]!.natAbs - 1]! with
          | none => 0 < (s.tlevel.push level)[s.trail.size]! ∧
              ∀ i, i < s.trail.size → (s.tlevel.push level)[i]! < (s.tlevel.push level)[s.trail.size]!
          | some c => c < s.clauses.size ∧ (s.trail.push l)[s.trail.size]! ∈ s.clauses[c]!.lits.toList ∧
              ∀ m ∈ s.clauses[c]!.lits.toList, m ≠ (s.trail.push l)[s.trail.size]! →
                ∃ i, i < s.trail.size ∧ (s.trail.push l)[i]! = -m
        rw [getElem!_push_last, getElem!_setIfInBounds _ _ _ _ hb, ite_eq_left rfl]
        cases reason with
        | none =>
          change 0 < (s.tlevel.push level)[s.trail.size]! ∧
            ∀ i, i < s.trail.size → (s.tlevel.push level)[i]! < (s.tlevel.push level)[s.trail.size]!
          rw [← hs.levelSize, getElem!_push_last, hs.levelSize]
          refine ⟨hr.1, ?_⟩
          intro i hi
          rw [getElem!_push_old _ _ _ (by rw [hs.levelSize]; exact hi)]
          exact hr.2 i hi
        | some c =>
          refine ⟨hr.1, hr.2.1, ?_⟩
          intro m hmem hne'
          have hfalse := hr.2.2 m hmem hne'
          rw [litUnsat_eq_neg_sat] at hfalse
          have hin := hs.sat_in_trail hfalse
          have hin' : -m ∈ s.trail := by simpa using hin
          obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hin'
          refine ⟨i, hi, ?_⟩
          rw [getElem!_push_old _ _ _ hi, getElem!_pos s.trail i hi]
          exact heq

theorem ReasonInv.pop {s : Watch.WS} {cap : Nat} (h : ReasonInv s)
    (hs : StateShape s cap) : ReasonInv (Watch.popTrail s).1 := by
  unfold Watch.popTrail
  dsimp only
  split
  · exact h
  · intro j hj
    change j < s.trail.pop.size at hj
    have hjold : j < s.trail.size - 1 := by simpa using hj
    have hh := h j (by omega)
    change match s.reason[s.trail.pop[j]!.natAbs - 1]! with
      | none => 0 < s.tlevel.pop[j]! ∧ ∀ i, i < j → s.tlevel.pop[i]! < s.tlevel.pop[j]!
      | some c => c < s.clauses.size ∧ s.trail.pop[j]! ∈ s.clauses[c]!.lits.toList ∧
          ∀ l ∈ s.clauses[c]!.lits.toList, l ≠ s.trail.pop[j]! →
            ∃ i, i < j ∧ s.trail.pop[i]! = -l
    rw [getElem!_pop_old _ _ hjold]
    cases hro : s.reason[s.trail[j]!.natAbs - 1]! with
    | none =>
      simp only [hro] at hh
      dsimp only
      rw [getElem!_pop_old _ _ (by rw [hs.levelSize]; exact hjold)]
      refine ⟨hh.1, ?_⟩
      intro i hi
      rw [getElem!_pop_old _ _ (by rw [hs.levelSize]; omega)]
      exact hh.2 i hi
    | some c =>
      simp only [hro] at hh
      dsimp only
      refine ⟨hh.1, hh.2.1, ?_⟩
      intro l hl hne
      obtain ⟨i, hi, he⟩ := hh.2.2 l hl hne
      exact ⟨i, hi, by rw [getElem!_pop_old _ _ (by omega)]; exact he⟩

theorem backjump_go_reason (blvl fuel : Nat) : ∀ (s : Watch.WS) (best cap : Nat),
    ReasonInv s → StateShape s cap → ReasonInv (Watch.backjump.go blvl s fuel best) := by
  induction fuel with
  | zero => intro s best cap h hs; exact h
  | succ fuel ih =>
    intro s best cap h hs
    simp only [Watch.backjump.go]
    split
    · exact h
    · split
      · exact h
      · exact ih _ _ cap (h.pop hs) (popTrail_shape hs)

theorem backjump_reason {s : Watch.WS} {cap : Nat} (h : ReasonInv s)
    (hs : StateShape s cap) (blvl : Nat) : ReasonInv (Watch.backjump s blvl) :=
  backjump_go_reason blvl s.nvars s s.nvars cap h hs

theorem ReasonInv.cases {s : Watch.WS} {cap : Nat} (h : ReasonInv s)
    (hm : TrailMetadata s) (hs : StateShape s cap) {l : Lit}
    (hl : Watch.litSat s l = true) :
    (Watch.reasonOf s l.natAbs = none ∧ 0 < Watch.levelOf s l.natAbs ∧
      ∀ m, Watch.litSat s m = true → s.tpos[m.natAbs - 1]! < s.tpos[l.natAbs - 1]! →
        Watch.levelOf s m.natAbs < Watch.levelOf s l.natAbs) ∨
    (∃ r, Watch.reasonOf s l.natAbs = some r ∧ l ∈ r ∧
      ∀ m ∈ r, m ≠ l → Watch.litUnsat s m = true ∧
        s.tpos[m.natAbs - 1]! < s.tpos[l.natAbs - 1]!) := by
  obtain ⟨j, hj, he, hp, hlev⟩ := hm.position hs hl
  have hh := h j hj
  rw [he] at hh
  have hset := litSat_implies_isSet hl
  cases hr : s.reason[l.natAbs - 1]! with
  | none =>
    simp only [hr] at hh
    left
    refine ⟨by simp [Watch.reasonOf, hset, hr], ?_, ?_⟩
    · rw [hlev]; exact hh.1
    · intro m hmt hmpos
      obtain ⟨i, hi, hei, hpi, hli⟩ := hm.position hs hmt
      rw [hp, hpi] at hmpos
      rw [hlev, hli]
      exact hh.2 i hmpos
  | some c =>
    simp only [hr] at hh
    right
    refine ⟨s.clauses[c]!.lits.toList, by simp [Watch.reasonOf, hset, hr, hh.1], hh.2.1, ?_⟩
    intro m hmem hne
    obtain ⟨i, hi, hei⟩ := hh.2.2 m hmem hne
    have hmt : Watch.litSat s (-m) = true := by
      apply hs.trail_sat
      rw [← hei]
      simpa using getElem!_mem s.trail i (by omega)
    have hmpos := (hm.entry i (by omega)).1
    rw [hei, Int.natAbs_neg] at hmpos
    exact ⟨by rw [litUnsat_eq_neg_sat]; exact hmt, by rw [hp, hmpos]; exact hi⟩

end Lynth.Sat.Proof
