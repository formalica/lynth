module

import all Lynth.Sat.Proof.DriverProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: RawInitialize. -/

namespace Lynth.Sat.Proof

private theorem fold_initial_clauses (xs : List (Array Int)) (init : Array Watch.WClause) :
    xs.foldl (fun acc cl => acc.push {lits := cl, search := 2}) init =
      init ++ (xs.map fun cl => (⟨cl, 2⟩ : Watch.WClause)).toArray := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih]

def rawClauses (cnf : CNF) : Array Watch.WClause :=
  (cnf.map fun cl => (⟨(cl.filter (· != 0)).toArray, 2⟩ : Watch.WClause)).toArray

theorem rawClauses_fold (cnf : CNF) :
    ((cnf.map fun cl => (cl.filter (· != 0)).toArray).toArray.foldl
      (fun (acc : Array Watch.WClause) cl => acc.push {lits := cl, search := 2}) #[]) = rawClauses cnf := by
  rw [← Array.foldl_toList, fold_initial_clauses]
  simp [rawClauses, List.map_map]

theorem enqUnits_frame (refs : List Nat) (s t : Watch.WS)
    (he : Watch.mkWS.enqUnits s refs = some t) :
    t.clauses = s.clauses ∧ t.qhead = s.qhead ∧ t.clevel = s.clevel := by
  induction refs generalizing s with
  | nil => simp only [Watch.mkWS.enqUnits, Option.some.injEq] at he; subst t; exact ⟨rfl, rfl, rfl⟩
  | cons c refs ih =>
    simp only [Watch.mkWS.enqUnits] at he
    split at he
    · exact ih _ he
    · split at he
      · rename_i u hu
        have hrec := ih _ he
        have hf := enqLit_frame s s.clauses[c]!.lits[0]! (some c) 0
        have hq : u.qhead = s.qhead := by
          have hfst := congrArg Prod.fst hu
          unfold Watch.enqLit at hfst
          dsimp only at hfst
          split at hfst
          · have hh := congrArg Watch.WS.qhead hfst.symm; exact hh
          · split at hfst <;> (have hh := congrArg Watch.WS.qhead hfst.symm; exact hh)
        rw [hu] at hf
        dsimp only at hf
        exact ⟨hrec.1.trans hf.1, hrec.2.1.trans hq, hrec.2.2.trans hf.2.2.1⟩
      · simp at he

theorem enqUnits_raw {cnf : CNF} (refs : List Nat) :
    ∀ (s t : Watch.WS), RawInv cnf s → s.clevel = 0 →
    (∀ c ∈ refs, c < s.clauses.size) → Watch.mkWS.enqUnits s refs = some t →
    RawInv cnf t ∧ (∀ x, Watch.litSat s x = true → Watch.litSat t x = true) ∧
      ∀ c ∈ refs, s.clauses[c]!.lits.size = 1 → Watch.litSat t s.clauses[c]!.lits[0]! = true := by
  induction refs with
  | nil =>
    intro s t hs hlev href he
    simp only [Watch.mkWS.enqUnits, Option.some.injEq] at he
    subst t
    exact ⟨hs, fun _ hx => hx, by simp⟩
  | cons c refs ih =>
    intro s t hs hlev href he
    simp only [Watch.mkWS.enqUnits] at he
    split at he
    · rename_i hsz
      obtain ⟨ht, hp, hu⟩ := ih s t hs hlev (fun i hi => href i (by simp [hi])) he
      refine ⟨ht, hp, ?_⟩
      intro i hi hunit
      rcases List.mem_cons.mp hi with rfl | hi
      · have hh : s.clauses[i]!.lits.size ≠ 1 := by simpa using hsz
        exact False.elim (hh hunit)
      · exact hu i hi hunit
    · rename_i hsz
      have hsize : s.clauses[c]!.lits.size = 1 := by simpa using hsz
      have hc := href c (by simp)
      split at he
      · rename_i u hu
        have hre : EnqReason s s.clauses[c]!.lits[0]! (some c) s.clevel := by
          refine ⟨hc, by simpa using getElem!_mem s.clauses[c]!.lits 0 (by omega), ?_⟩
          intro m hm hne
          exact False.elim (hne (singleton_array_mem hsize hm))
        have hu' : Watch.enqLit s s.clauses[c]!.lits[0]! (some c) s.clevel = (u, true) := by rwa [hlev]
        have hraw := hs.enq_same hre hu'
        have hf := enqLit_frame s s.clauses[c]!.lits[0]! (some c) 0
        rw [hu] at hf
        dsimp only at hf
        obtain ⟨ht, hp, hunit⟩ := ih u t hraw (hf.2.2.1.trans hlev)
          (fun i hi => by rw [hf.1]; exact href i (by simp [hi])) he
        refine ⟨ht, ?_, ?_⟩
        · intro x hx
          exact hp x (enqLit_old_sat hs.shape hs.metadata hu hx).1
        · intro i hi hsz'
          rcases List.mem_cons.mp hi with rfl | hi
          · exact hp _ (enqLit_success_sat hu)
          · have hh := hunit i hi (by simpa only [hf.1] using hsz')
            simpa only [hf.1] using hh
      · simp at he

private theorem rawInit_ite_pure_yield {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (pure (ForInStep.yield a) : Option _) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if p then a else b)) := by split <;> rfl

theorem initial_watch_table_of_eq (s : Watch.WS)
    (he : s.watches = initialWatches s.clauses s.nvars s.clauses.size) : WatchTable s :=
  (initial_watch_table s).frame rfl he rfl

theorem mkWS_basic {cnf : CNF} (hn : ∀ cl ∈ cnf, cl.Nodup) (branch : Std.HashSet Nat)
    {s : Watch.WS} (he : Watch.mkWS cnf branch = some s) : BasicInv cnf s ∧ WatchSafe s := by
  have hvalid : ∀ c ∈ rawClauses cnf, ∀ l ∈ c.lits.toList,
      0 < l.natAbs ∧ l.natAbs ≤ numVars cnf := by
    intro c hc l hl
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp (by simpa only [rawClauses, List.mem_toArray] using hc)
    have hmem := List.mem_filter.mp hl
    have hz : l ≠ 0 := by simpa using hmem.2
    refine ⟨?_, varOf_le_numVars hcl hmem.1⟩
    have hh : l.natAbs ≠ 0 := fun he => hz (Int.natAbs_eq_zero.mp he)
    omega
  have hnodup : ∀ c ∈ rawClauses cnf, c.lits.toList.Nodup := by
    intro c hc
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp (by simpa only [rawClauses, List.mem_toArray] using hc)
    exact List.filter_sublist.nodup (hn cl hcl)
  have hinput : ∀ ρ, (∀ i, i < (rawClauses cnf).size → ClauseHolds ρ (rawClauses cnf)[i]!.lits.toList) →
      ∀ cl ∈ cnf, ClauseHolds ρ cl := by
    intro ρ hρ cl hcl
    have hc : (⟨(cl.filter (· != 0)).toArray, 2⟩ : Watch.WClause) ∈ rawClauses cnf := by
      apply List.mem_toArray.mpr
      exact List.mem_map.mpr ⟨cl, hcl, rfl⟩
    obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp hc
    have hh := hρ i hi
    rw [getElem!_pos (rawClauses cnf) i hi, hei] at hh
    obtain ⟨l, hl, hv⟩ := hh
    exact ⟨l, (List.mem_filter.mp hl).1, hv⟩
  unfold Watch.mkWS at he
  dsimp only at he
  split at he
  · simp at he
  · rename_i hnotempty
    have hnonempty : ∀ c ∈ rawClauses cnf, 0 < c.lits.size := by
      intro c hc
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp (by simpa only [rawClauses, List.mem_toArray] using hc)
      have hclmem : (cl.filter (· != 0)).toArray ∈ (cnf.map fun cl => (cl.filter (· != 0)).toArray).toArray := by
        exact List.mem_toArray.mpr (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
      obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp hclmem
      by_cases hempty : (cl.filter (· != 0)).toArray.isEmpty = true
      · exact False.elim (hnotempty (Array.any_eq_true.mpr ⟨i, hi, by rw [hei]; exact hempty⟩))
      · have hp : 0 < (cl.filter (· != 0)).toArray.size := by simpa [Array.isEmpty] using hempty
        exact hp
    simp only [Array.forIn_pure_yield_eq_foldl, pure_bind, rawInit_ite_pure_yield,
      List.forIn_pure_yield_eq_foldl, rawClauses_fold] at he
    split at he
    · simp at he
    · rename_i t ht
      have hs := Option.some.inj he
      subst s
      obtain ⟨hout, _, hunits⟩ := enqUnits_raw (cnf := cnf) _ _ t
        (by exact {
        shape := initial_shape (numVars cnf)
        metadata := initial_metadata _ rfl (by simp) (by simp) (by simp)
        reason := by intro j hj; simp at hj
        valid := fun i hi => hvalid _ (getElem!_mem _ _ hi)
        nodup := fun i hi => hnodup _ (getElem!_mem _ _ hi)
        table := initial_watch_table_of_eq _ rfl
        queue := ⟨by simp, by intro i hqi hi; simp at hi⟩
        nonempty := fun i hi => hnonempty _ (getElem!_mem _ _ hi)
        input := hinput
        nvars := rfl
      })
        rfl (fun i hi => List.mem_range.mp hi) ht
      have hframe := enqUnits_frame _ _ _ ht
      refine ⟨⟨hout, ?_⟩, ?_⟩
      · intro c hc hsz
        have hc' : c < (rawClauses cnf).size := by simpa only [hframe.1] using hc
        have hsz' : (rawClauses cnf)[c]!.lits.size = 1 := by simpa only [hframe.1] using hsz
        have hu := hunits c (List.mem_range.mpr hc') hsz'
        have hsat : Watch.litSat t t.clauses[c]!.lits[0]! = true := by simpa only [hframe.1] using hu
        refine ⟨hsat, ?_⟩
        have hbound := hout.metadata.sat_level_bound hout.shape hsat
        have hzero : t.clevel = 0 := hframe.2.2
        omega
      · intro key hk w hw l hl hf hp
        have hz : t.qhead = 0 := hframe.2.1
        omega

end Lynth.Sat.Proof
