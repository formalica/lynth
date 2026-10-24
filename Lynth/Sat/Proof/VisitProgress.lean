module

import all Lynth.Sat.Proof.WatchSafety
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: VisitProgress. -/

namespace Lynth.Sat.Proof

structure VisitProgress (cnf : CNF) (s : Watch.WS) (p : Int) (j : Nat)
    (o : Watch.WS × Watch.VisitRes) : Prop where
  inv : BasicInv cnf o.1
  frame : OpFrame s o.1
  queue : o.1.qhead = s.qhead
  progress : match o.2 with
    | .adv => o.1.watches[Watch.widx p]!.size = s.watches[Watch.widx p]!.size ∧ WatchSafeAt o.1 p (j+1)
    | .stay => o.1.watches[Watch.widx p]!.size + 1 = s.watches[Watch.widx p]!.size ∧ WatchSafeAt o.1 p j
    | .conflict c => c < o.1.clauses.size ∧ (∀ l ∈ o.1.clauses[c]!.lits.toList, Watch.litUnsat o.1 l = true) ∧ WatchSafeAt o.1 p j

theorem VisitProgress.precompose {cnf : CNF} {s u : Watch.WS} {p : Int} {j : Nat}
    {o : Watch.WS × Watch.VisitRes} (h : VisitProgress cnf u p j o) (hf : OpFrame s u)
    (hq : u.qhead = s.qhead) (hw : u.watches = s.watches) : VisitProgress cnf s p j o := by
  refine ⟨h.inv, hf.trans h.frame, h.queue.trans hq, ?_⟩
  have hp := h.progress
  cases he : o.2 with
  | adv => simp only [he] at hp; exact ⟨hp.1.trans (congrArg (fun ws : Array (Array Watch.Watcher) => ws[Watch.widx p]!.size) hw), hp.2⟩
  | stay => simp only [he] at hp; exact ⟨hp.1.trans (congrArg (fun ws : Array (Array Watch.Watcher) => ws[Watch.widx p]!.size) hw), hp.2⟩
  | conflict c => simp only [he] at hp; exact hp

theorem visit_same_adv {cnf : CNF} {s : Watch.WS} (hb : BasicInv cnf s)
    (hs : WatchSafeAt s p j) (hp : Watch.litSat s p = true) (hl : Watch.levelOf s p.natAbs = s.clevel)
    (hw : ∃ x ∈ s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.toList,
      Watch.litSat s x = true ∧ Watch.levelOf s x.natAbs ≤ s.clevel) : VisitProgress cnf s p j (s, .adv) :=
  ⟨hb, OpFrame.refl _, rfl, rfl, hs.advance hp hl hw⟩

theorem visit_enq_adv {cnf : CNF} {s t : Watch.WS} (hb : BasicInv cnf s)
    (hs : WatchSafeAt s p j) (hp : Watch.litSat s p = true) (hl : Watch.levelOf s p.natAbs = s.clevel)
    {l : Lit} (hr : EnqReason s l (some s.watches[Watch.widx p]![j]!.cref) s.clevel)
    (he : Watch.enqLit s l (some s.watches[Watch.widx p]![j]!.cref) s.clevel = (t, true)) :
    VisitProgress cnf s p j (t, .adv) := by
  have ht := hb.enq_same hr he
  have hframe := OpFrame.enq hb.shape hb.metadata he
  have hp' := hframe.oldSat p hp
  have hs' := hs.enq hb.shape hb.metadata hb.queue.1 he
  have hst := enqLit_static hb.shape l (some s.watches[Watch.widx p]![j]!.cref) s.clevel
  have hf := enqLit_frame s l (some s.watches[Watch.widx p]![j]!.cref) s.clevel
  rw [he] at hf hst
  dsimp only at hf hst
  refine ⟨ht, hframe, hst.1, by rw [hf.2.2.2], ?_⟩
  apply hs'.advance hp'.1 (hp'.2.trans (hl.trans hframe.clevel.symm))
  refine ⟨l, ?_, enqLit_success_sat he, ht.metadata.sat_level_bound ht.shape (enqLit_success_sat he)⟩
  simpa only [hf.1, hf.2.2.2] using hr.2.1

theorem litUnsat_not_unset {s : Watch.WS} {l : Lit} (hf : Watch.litUnsat s l = true) : Watch.litUnset s l = false := by
  rw [litUnsat_eq_neg_sat] at hf
  have hset := litSat_implies_isSet hf
  simp only [Int.natAbs_neg] at hset
  rw [litUnset_eq_not_isSet, hset]
  rfl

theorem watched_head_false {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hp : Watch.litSat s p = true) (ho : Watch.widx p < s.watches.size)
    (hj : j < s.watches[Watch.widx p]!.size) :
    Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[0]! = true ∨
      Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[1]! = true := by
  have hw := getElem!_mem s.watches[Watch.widx p]! j hj
  have href := h.table.refs _ (getElem!_mem _ _ ho) _ hw
  have hpz : p ≠ 0 := by intro he; have hh := (litSat_iff s p).mp hp; simp [he] at hh
  have hhead : ∀ i, i < 2 → Watch.widx p = Watch.widx (-s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[i]!) →
      Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[i]! = true := by
    intro i hi he
    have hv := h.valid.atIndex href.1 (show i < s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.size by omega)
    have hz : -s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[i]! ≠ 0 := by
      intro he
      have hab := congrArg Int.natAbs he
      simp only [Int.natAbs_neg, Int.natAbs_zero] at hab
      omega
    have hlit := widx_injective hpz hz he
    rw [litUnsat_eq_neg_sat, ← hlit]
    exact hp
  rcases h.table.heads ho hw with h0 | h1
  · exact Or.inl (hhead 0 (by decide) h0)
  · exact Or.inr (hhead 1 (by decide) h1)

theorem clause_unit_reason {s : Watch.WS} {cref idx level : Nat}
    (hc : cref < s.clauses.size) (hi : idx < s.clauses[cref]!.lits.size)
    (hf : ∀ i, i < s.clauses[cref]!.lits.size → i ≠ idx → Watch.litUnsat s s.clauses[cref]!.lits[i]! = true) :
    EnqReason s s.clauses[cref]!.lits[idx]! (some cref) level := by
  refine ⟨hc, by simpa using getElem!_mem _ _ hi, ?_⟩
  intro m hm hne
  obtain ⟨i, hib, hei⟩ := Array.mem_iff_getElem.mp (show m ∈ s.clauses[cref]!.lits from by simpa using hm)
  have hi' : i ≠ idx := by
    intro he
    subst i
    exact hne ((getElem!_pos s.clauses[cref]!.lits idx hi).trans hei).symm
  have hh := hf i hib hi'
  rw [getElem!_pos s.clauses[cref]!.lits i hib, hei] at hh
  exact hh

theorem clause_false_heads {s : Watch.WS} {cref : Nat}
    (h0 : Watch.litUnsat s s.clauses[cref]!.lits[0]! = true)
    (h1 : Watch.litUnsat s s.clauses[cref]!.lits[1]! = true)
    (ht : ∀ i, 2 ≤ i → i < s.clauses[cref]!.lits.size → Watch.litUnsat s s.clauses[cref]!.lits[i]! = true) :
    ∀ l ∈ s.clauses[cref]!.lits.toList, Watch.litUnsat s l = true := by
  intro l hl
  obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp (show l ∈ s.clauses[cref]!.lits from by simpa using hl)
  have hf : Watch.litUnsat s s.clauses[cref]!.lits[i]! = true := by
    by_cases he : i = 0
    · subst i; exact h0
    · by_cases he' : i = 1
      · subst i; exact h1
      · exact ht i (by omega) hi
  rwa [getElem!_pos s.clauses[cref]!.lits i hi, hei] at hf

theorem relocated_watch_size {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hp : Watch.litSat s p = true) (ho : Watch.widx p < s.watches.size)
    (hj : j < s.watches[Watch.widx p]!.size) (k : Nat) (hk2 : 2 ≤ k)
    (hk : k < s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.size)
    (hnew : Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[k]! ≠ true) :
    (relocated s p j k).watches[Watch.widx p]!.size + 1 = s.watches[Watch.widx p]!.size := by
  let w := s.watches[Watch.widx p]![j]!
  have href := h.table.refs _ (getElem!_mem _ _ ho) w (getElem!_mem _ _ hj)
  have hv := h.valid.atIndex href.1 hk
  have hnz : s.clauses[w.cref]!.lits[k]! ≠ 0 := by intro he; simp [he] at hv
  have hne := widx_not_false hp hnz hnew
  rw [relocated_eq s p j k href.1 hk2 hk]
  dsimp only
  rw [getElem!_modify _ _ _ _ (by simpa using ho), ite_eq_right (Ne.symm hne), getElem!_modify _ _ _ _ ho]
  simp only [↓reduceIte, Array.size_pop, Array.size_setIfInBounds]
  omega

theorem visitWatch_progress {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hsafe : WatchSafeAt s p j) (hp : Watch.litSat s p = true) (hlev : Watch.levelOf s p.natAbs = s.clevel)
    (ho : Watch.widx p < s.watches.size) (hj : j < s.watches[Watch.widx p]!.size) :
    VisitProgress cnf s p j (Watch.visitWatch s p j) := by
  let w := s.watches[Watch.widx p]![j]!
  let c := s.clauses[w.cref]!
  have hw := getElem!_mem s.watches[Watch.widx p]! j hj
  have href := h.table.refs _ (getElem!_mem _ _ ho) w hw
  have hc : w.cref < s.clauses.size := href.1
  have h2 : 2 ≤ c.lits.size := href.2
  have hv0 : 0 < c.lits[0]!.natAbs ∧ c.lits[0]!.natAbs ≤ s.nvars := h.valid.atIndex hc (show 0 < c.lits.size by omega)
  have hv1 : 0 < c.lits[1]!.natAbs ∧ c.lits[1]!.natAbs ≤ s.nvars := h.valid.atIndex hc (show 1 < c.lits.size by omega)
  have hheadFalse := watched_head_false h hp ho hj
  unfold Watch.visitWatch
  dsimp only
  split
  · rename_i hblock
    apply visit_same_adv h hsafe hp hlev
    exact ⟨w.blocker, h.table.blockers _ ho w hw, hblock, h.metadata.sat_level_bound h.shape hblock⟩
  · split
    · rename_i hs0
      apply visit_same_adv h hsafe hp hlev
      exact ⟨c.lits[0]!, by simpa using getElem!_mem c.lits 0 (by omega), hs0, h.metadata.sat_level_bound h.shape hs0⟩
    · rename_i hs0
      split
      · rename_i hs1
        apply visit_same_adv h hsafe hp hlev
        exact ⟨c.lits[1]!, by simpa using getElem!_mem c.lits 1 (by omega), hs1, h.metadata.sat_level_bound h.shape hs1⟩
      · rename_i hs1
        have hsf0 := Bool.eq_false_iff.mpr hs0
        have hsf1 := Bool.eq_false_iff.mpr hs1
        split
        · rename_i u k hfind
          obtain ⟨heq, hk2, hk, hnew⟩ := findNewWatch_some hfind
          subst u
          change VisitProgress cnf s p j (relocated s p j k, .stay)
          exact ⟨h.relocated hp ho j k hj hk2 hk hs0 hnew, OpFrame.relocated s p j k, rfl,
            relocated_watch_size h hp ho hj k hk2 hk hnew, hsafe.relocate h hp ho hj k hk2 hk hnew⟩
        · rename_i u hfind
          obtain ⟨hu, htail⟩ := findNewWatch_none hfind
          subst u
          split
          · rename_i hu0
            split
            · rename_i hu1
              rcases hheadFalse with hf0 | hf1
              · have hh := litUnsat_not_unset hf0; simp [hu0] at hh
              · have hh := litUnsat_not_unset hf1; simp [hu1] at hh
            · rename_i hu1
              have hf1 := litUnsat_of_not_sat_not_unset hsf1 (Bool.eq_false_iff.mpr hu1)
              have hr := clause_unit_reason (level := s.clevel) hc (show 0 < c.lits.size by omega) (by
                intro i hi hne
                by_cases he : i = 1
                · subst i; exact hf1
                · exact htail i (by omega) hi)
              have hok := enqLit_true_of_unset hv0.1 (by rw [h.shape.assignSize]; omega) hu0 (some w.cref) s.clevel
              let t := (Watch.enqLit s c.lits[0]! (some w.cref) s.clevel).1
              have he : Watch.enqLit s c.lits[0]! (some w.cref) s.clevel = (t, true) := Prod.ext rfl hok
              rw [he]
              exact visit_enq_adv h hsafe hp hlev hr he
          · rename_i hu0
            split
            · rename_i hu1
              have hf0 := litUnsat_of_not_sat_not_unset hsf0 (Bool.eq_false_iff.mpr hu0)
              have hr := clause_unit_reason (level := s.clevel) hc (show 1 < c.lits.size by omega) (by
                intro i hi hne
                by_cases he : i = 0
                · subst i; exact hf0
                · exact htail i (by omega) hi)
              let swapped := {s with clauses := s.clauses.modify w.cref fun c => {c with lits := Watch.swapLits c.lits 0 1}}
              have hswap : BasicInv cnf swapped := h.swap w.cref
              have hsafeSwap : WatchSafeAt swapped p j := hsafe.clauses h.table.refs _ (swap_clause_equiv s w.cref)
              have hdb := swap_clause_equiv s w.cref
              have hcn : w.cref < swapped.clauses.size := by rw [hdb.1]; exact hc
              have hr' : EnqReason swapped c.lits[1]! (some w.cref) swapped.clevel := by
                refine ⟨hcn, ((hdb.2 _ hcn).1 _).mpr hr.2.1, ?_⟩
                intro m hm hne
                exact hr.2.2 m (((hdb.2 _ hcn).1 _).mp hm) hne
              have hok := enqLit_true_of_unset (s := swapped) hv1.1
                (by change c.lits[1]!.natAbs - 1 < s.assign.size; rw [h.shape.assignSize]; omega) hu1 (some w.cref) s.clevel
              let t := (Watch.enqLit swapped c.lits[1]! (some w.cref) s.clevel).1
              have he : Watch.enqLit swapped c.lits[1]! (some w.cref) s.clevel = (t, true) := Prod.ext rfl hok
              rw [he]
              exact (visit_enq_adv hswap hsafeSwap hp hlev hr' he).precompose (OpFrame.swap s w.cref) rfl rfl
            · rename_i hu1
              have hf0 := litUnsat_of_not_sat_not_unset hsf0 (Bool.eq_false_iff.mpr hu0)
              have hf1 := litUnsat_of_not_sat_not_unset hsf1 (Bool.eq_false_iff.mpr hu1)
              exact ⟨h, OpFrame.refl _, rfl, hc, clause_false_heads hf0 hf1 htail, hsafe⟩

end Lynth.Sat.Proof
