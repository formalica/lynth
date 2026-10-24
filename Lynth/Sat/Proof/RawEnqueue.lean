module

import all Lynth.Sat.Proof.RawFrame
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: RawEnqueue. -/

namespace Lynth.Sat.Proof

theorem enqLit_success_sat {s t : Watch.WS} {l : Lit} {r : Option Nat} {level : Nat}
    (he : Watch.enqLit s l r level = (t, true)) : Watch.litSat t l = true := by
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hv
    have hv' := hv
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hv'
    split at he
    · rename_i hset
      have ht : s = t := by injection he
      subst t
      have hbit := congrArg Prod.snd he
      dsimp only at hbit
      have hset' := hset
      simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hset'
      obtain hb | hb := (byte_lt_two _).mp hset'.2
      · rw [getElem!_pos s.assign (l.natAbs-1) (by omega)] at hb
        by_cases hp : 0 < l <;>
          simp [Watch.savedPhase, hv, hb, hp, Watch.litSat, hv'.1,
            show l.natAbs - 1 < s.assign.size by omega] at hbit ⊢
      · rw [getElem!_pos s.assign (l.natAbs-1) (by omega)] at hb
        by_cases hp : 0 < l <;>
          simp [Watch.savedPhase, hv, hb, hp, Watch.litSat, hv'.1,
            show l.natAbs - 1 < s.assign.size by omega] at hbit ⊢
    · have ht := congrArg Prod.fst he
      dsimp only at ht
      rw [← ht]
      apply (litSat_iff _ l).mpr
      refine ⟨by omega, by simpa using (show l.natAbs ≤ s.assign.size by omega), ?_⟩
      change (s.assign.set! (l.natAbs-1) (phase l))[l.natAbs-1]! = phase l
      exact ByteArray.getElem!_set!_self s.assign (l.natAbs-1) (phase l) (by omega)

theorem enq_queue {s t : Watch.WS} {level : Nat} (hs : StateShape s s.clevel)
    (hq : QueueCurrent s) (hpending : level = s.clevel ∨ s.qhead = s.trail.size)
    {l : Lit} {r : Option Nat} (he : Watch.enqLit s l r level = (t, true)) :
    QueueCurrent {t with clevel := level} := by
  unfold Watch.enqLit at he
  dsimp only at he
  split at he
  · simp at he
  · split at he
    · have ht : s = t := by injection he
      subst t
      refine ⟨hq.1, ?_⟩
      intro i hqi hi
      change s.qhead ≤ i at hqi
      change i < s.trail.size at hi
      change s.tlevel[i]! = level
      rcases hpending with hlev | heq
      · rw [hlev]; exact hq.2 i hqi hi
      · omega
    · have ht := congrArg Prod.fst he
      dsimp only at ht
      rw [← ht]
      change s.qhead ≤ (s.trail.push l).size ∧ ∀ i,
        s.qhead ≤ i → i < (s.trail.push l).size → (s.tlevel.push level)[i]! = level
      refine ⟨by simpa using Nat.le_trans hq.1 (Nat.le_succ _), ?_⟩
      intro i hqi hi
      by_cases hio : i < s.trail.size
      · rw [getElem!_push_old _ _ _ (by rw [hs.levelSize]; exact hio)]
        rcases hpending with hlev | heq
        · rw [hlev]; exact hq.2 i hqi hio
        · omega
      · have hi' : i = s.tlevel.size := by simp only [Array.size_push] at hi; rw [hs.levelSize]; omega
        rw [hi', getElem!_push_last]

theorem RawInv.enq_at {cnf : CNF} {s t : Watch.WS} (h : RawInv cnf s)
    {level : Nat} (hl : s.clevel ≤ level) (hpending : level = s.clevel ∨ s.qhead = s.trail.size)
    {l : Lit} {r : Option Nat} (hr : EnqReason s l r level)
    (he : Watch.enqLit s l r level = (t, true)) : RawInv cnf {t with clevel := level} := by
  have hf := enqLit_frame s l r level
  rw [he] at hf
  dsimp only at hf
  refine {
    shape := enqLit_shape (s' := t) h.shape hl he
    metadata := (h.metadata.enq (t := t) h.shape he).frame rfl
    reason := h.reason.enq (t := t) h.metadata h.shape hr he
    valid := by simpa only [DatabaseValid, hf.1, hf.2.1] using h.valid
    nodup := by simpa only [DatabaseNodup, hf.1] using h.nodup
    table := h.table.frame hf.1 hf.2.2.2 hf.2.1
    queue := enq_queue h.shape h.queue hpending he
    nonempty := by simpa only [hf.1] using h.nonempty
    input := by simpa only [CoversInput, DatabaseHolds, hf.1] using h.input
    nvars := h.nvars.trans hf.2.1.symm
  }

theorem BasicInv.enq_at {cnf : CNF} {s t : Watch.WS} (h : BasicInv cnf s)
    {level : Nat} (hl : s.clevel ≤ level) (hpending : level = s.clevel ∨ s.qhead = s.trail.size)
    {l : Lit} {r : Option Nat} (hr : EnqReason s l r level)
    (he : Watch.enqLit s l r level = (t, true)) : BasicInv cnf {t with clevel := level} := by
  refine ⟨h.toRawInv.enq_at hl hpending hr he, ?_⟩
  have hf := enqLit_frame s l r level
  rw [he] at hf
  dsimp only at hf
  intro c hct hsz
  have hcs : c < s.clauses.size := by simpa only [hf.1] using hct
  have hsz' : s.clauses[c]!.lits.size = 1 := by simpa only [hf.1] using hsz
  have hhead := congrArg (fun cs : Array Watch.WClause => cs[c]!.lits[0]!) hf.1
  change Watch.litSat t t.clauses[c]!.lits[0]! = true ∧ Watch.levelOf t t.clauses[c]!.lits[0]!.natAbs = 0
  rw [hhead]
  have hunit := h.units c hcs hsz'
  have hu := enqLit_old_sat h.shape h.metadata he hunit.1
  exact ⟨hu.1, hu.2.trans hunit.2⟩

theorem RawInv.enq_same {cnf : CNF} {s t : Watch.WS} (h : RawInv cnf s)
    {l : Lit} {r : Option Nat} (hr : EnqReason s l r s.clevel)
    (he : Watch.enqLit s l r s.clevel = (t, true)) : RawInv cnf t := by
  have hn := h.enq_at (Nat.le_refl _) (Or.inl rfl) hr he
  have hf := enqLit_frame s l r s.clevel
  rw [he] at hf
  dsimp only at hf
  rw [← hf.2.2.1] at hn
  exact hn


theorem BasicInv.enq_same {cnf : CNF} {s t : Watch.WS} (h : BasicInv cnf s)
    {l : Lit} {r : Option Nat} (hr : EnqReason s l r s.clevel)
    (he : Watch.enqLit s l r s.clevel = (t, true)) : BasicInv cnf t := by
  have hn := h.enq_at (Nat.le_refl _) (Or.inl rfl) hr he
  have hf := enqLit_frame s l r s.clevel
  rw [he] at hf
  dsimp only at hf
  rw [← hf.2.2.1] at hn
  exact hn

end Lynth.Sat.Proof
