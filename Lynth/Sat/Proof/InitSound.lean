module

import all Lynth.Sat.Proof.NormalizeSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: InitSound. -/

namespace Lynth.Sat.Proof

def DatabaseValid (s : Watch.WS) : Prop :=
  ∀ i, i < s.clauses.size → ∀ l ∈ s.clauses[i]!.lits.toList,
    0 < l.natAbs ∧ l.natAbs ≤ s.nvars

theorem singleton_array_mem {xs : Array Int} (hs : xs.size = 1)
    {l : Int} (hl : l ∈ xs.toList) : l = xs[0]! := by
  have ha : l ∈ xs := by simpa using hl
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp ha
  have hieq : i = 0 := by omega
  subst i
  simpa only [getElem!_pos xs 0 (by omega)] using he.symm

theorem enqUnits_ne_none (refs : List Nat) :
    ∀ s : Watch.WS, StateTrailInv ρ s 0 → DatabaseHolds ρ s → DatabaseValid s →
    (∀ i ∈ refs, i < s.clauses.size) → Watch.mkWS.enqUnits s refs ≠ none := by
  induction refs with
  | nil => intros; simp [Watch.mkWS.enqUnits]
  | cons cref refs ih =>
    intro s hi hdb hv hrefs
    simp only [Watch.mkWS.enqUnits]
    split
    · exact ih s hi hdb hv (fun i hh => hrefs i (by simp [hh]))
    · rename_i hsz
      have hsz' : s.clauses[cref]!.lits.size = 1 := by simpa using hsz
      have hb := hrefs cref (by simp)
      obtain ⟨l, hl, ht⟩ := hdb cref hb
      have heq := singleton_array_mem hsz' hl
      subst l
      have hlvalid := hv cref hb _ hl
      have hok := enqLit_true_at_root hi hlvalid.1 hlvalid.2 ht (some cref)
      let s' := (Watch.enqLit s s.clauses[cref]!.lits[0]! (some cref) 0).1
      have he : Watch.enqLit s s.clauses[cref]!.lits[0]! (some cref) 0 = (s', true) :=
        Prod.ext rfl hok
      rw [he]
      have hframe := enqLit_frame s s.clauses[cref]!.lits[0]! (some cref) 0
      have hcl : s'.clauses = s.clauses := hframe.1
      have hn : s'.nvars = s.nvars := hframe.2.1
      apply ih s' (enqLit_trail_inv hi (Nat.le_refl _) (fun _ => ht) he)
      · simpa only [DatabaseHolds, hcl] using hdb
      · simpa only [DatabaseValid, hcl, hn] using hv
      · intro i hh
        rw [hcl]
        exact hrefs i (by simp [hh])

private theorem sanitized_clauses (ρ : Valuation) (cnf : CNF)
    (h : ∀ cl ∈ cnf, ClauseHolds ρ cl) :
    ∀ cl ∈ (cnf.map fun cl => (cl.filter (· != 0)).toArray).toArray.toList,
      ClauseHolds ρ cl.toList ∧
        ∀ l ∈ cl.toList, 0 < l.natAbs ∧ l.natAbs ≤ numVars cnf := by
  intro cl hc
  simp only [List.mem_map] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  refine ⟨sanitize_holds (h c hc), ?_⟩
  intro l hl
  have hh := List.mem_filter.mp hl
  have hz : l ≠ 0 := by simpa using hh.2
  have hpos : 0 < l.natAbs := by
    have he : l.natAbs ≠ 0 := by intro he; exact hz (Int.natAbs_eq_zero.mp he)
    omega
  exact ⟨hpos, varOf_le_numVars hc hh.1⟩

private theorem fold_push_wclauses (xs : List (Array Int)) (init : Array Watch.WClause) :
    xs.foldl (fun acc cl => acc.push { lits := cl, search := 2 }) init =
      init ++ (xs.map fun cl => (⟨cl, 2⟩ : Watch.WClause)).toArray := by
  induction xs generalizing init with
  | nil => simp
  | cons cl xs ih =>
    simp only [List.foldl_cons, ih, List.map_cons]
    simp

theorem initial_clauses (ρ : Valuation) (cnf : CNF)
    (h : ∀ cl ∈ cnf, ClauseHolds ρ cl) :
    ∀ cl ∈ ((cnf.map fun cl => (cl.filter (· != 0)).toArray).toArray.foldl
        (fun (acc : Array Watch.WClause) cl => acc.push { lits := cl, search := 2 }) #[]),
      ClauseHolds ρ cl.lits.toList ∧
        ∀ l ∈ cl.lits.toList, 0 < l.natAbs ∧ l.natAbs ≤ numVars cnf := by
  rw [← Array.foldl_toList, fold_push_wclauses]
  simp only [Array.empty_append, List.mem_toArray, List.mem_map]
  intro cl hc
  obtain ⟨c, hc, rfl⟩ := hc
  exact sanitized_clauses ρ cnf h c (by simpa only [List.toList_toArray, List.mem_map] using hc)

end Lynth.Sat.Proof


namespace Lynth.Sat.Proof

private theorem ite_pure_yield {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (pure (ForInStep.yield a) : Option _) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if p then a else b)) := by split <;> rfl

private theorem option_rebuild {α : Type} (x : Option α) :
    (match x with | none => none | some a => some a) = x := by cases x <;> rfl

theorem mkWS_ne_none {ρ : Valuation} {cnf : CNF}
    (h : ∀ cl ∈ cnf, ClauseHolds ρ cl) (branch : Std.HashSet Nat) :
    Watch.mkWS cnf branch ≠ none := by
  unfold Watch.mkWS
  dsimp only
  split
  · rename_i hempty
    obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hempty
    have hh := sanitized_clauses ρ cnf h
      ((cnf.map fun cl => (cl.filter (· != 0)).toArray).toArray[i])
      (by simpa using (Array.mem_iff_getElem.mpr ⟨i, hi, rfl⟩))
    rw [Array.isEmpty_iff.mp he] at hh
    simpa [ClauseHolds] using hh.1
  · simp only [Array.forIn_pure_yield_eq_foldl, pure_bind, ite_pure_yield,
      List.forIn_pure_yield_eq_foldl]
    split
    · rename_i he
      apply False.elim
      apply enqUnits_ne_none (ρ := ρ) _ _ ?_ ?_ ?_ ?_ he
      · exact initial_trail_inv ρ _
      · intro i hi
        exact (initial_clauses ρ cnf h _
          (Array.mem_iff_getElem.mpr ⟨i, hi, (getElem!_pos _ i hi).symm⟩)).1
      · intro i hi l hl
        exact (initial_clauses ρ cnf h _
          (Array.mem_iff_getElem.mpr ⟨i, hi, (getElem!_pos _ i hi).symm⟩)).2 l hl
      · intro i hi
        exact List.mem_range.mp hi
    · simp

/-- Initialization can report UNSAT only when the original CNF has
    no satisfying assignment. This covers both empty sanitized clauses
    and opposing initial unit clauses. -/
theorem mkWS_none_unsat {cnf : CNF} {branch : Std.HashSet Nat}
    (h : Watch.mkWS cnf branch = none) (a : Assignment) : checkSat cnf a = false := by
  cases hc : checkSat cnf a with
  | false => rfl
  | true => exact False.elim (mkWS_ne_none (checkSat_models hc) branch h)

end Lynth.Sat.Proof


namespace Lynth.Sat.Proof

theorem reasonOf_valid {s : Watch.WS} (hdb : DatabaseValid s) {v : Nat} {r : Clause}
    (h : Watch.reasonOf s v = some r) :
    ∀ l ∈ r, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars := by
  unfold Watch.reasonOf at h
  split at h
  · split at h
    · simp at h
    · rename_i c hc
      split at h
      · rename_i hb
        simp only [Option.some.injEq] at h
        exact h ▸ hdb c hb
      · simp at h
  · simp at h

theorem wresolve_valid {s : Watch.WS} {c r : Clause} (pivot : Lit)
    (hc : ∀ l ∈ c, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars)
    (hr : ∀ l ∈ r, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars) :
    ∀ l ∈ Watch.wresolve c r pivot, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars := by
  intro l hl
  rcases (wresolve_mem c r pivot l).mp hl with hh | hh
  · exact hc l hh.1
  · exact hr l hh.1

theorem analyzeW_go_valid {s : Watch.WS} (hdb : DatabaseValid s) (level fuel : Nat) :
    ∀ (c : Clause) (tr : List (Clause × Lit)),
      (∀ l ∈ c, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars) →
      ∀ l ∈ (Watch.analyzeW.go s level c tr fuel).1,
        0 < l.natAbs ∧ l.natAbs ≤ s.nvars := by
  induction fuel with
  | zero => intro c tr hc; exact hc
  | succ fuel ih =>
    intro c tr hc
    simp only [Watch.analyzeW.go]
    split
    · exact hc
    · split
      · exact hc
      · split
        · exact hc
        · split
          · exact hc
          · rename_i r hr
            exact ih _ _ (wresolve_valid _ hc (reasonOf_valid hdb hr))

theorem analyzeW_valid {s : Watch.WS} (hdb : DatabaseValid s) {c : Clause}
    (hc : ∀ l ∈ c, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars) (level fuel : Nat) :
    ∀ l ∈ (Watch.analyzeW s c level fuel).1, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars :=
  analyzeW_go_valid hdb level fuel c [] hc

end Lynth.Sat.Proof
