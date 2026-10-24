module

import all Lynth.Sat.Proof.DecisionAndModel
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: AnalysisProgress. -/

namespace Lynth.Sat.Proof

theorem unsat_same_var {s : Watch.WS} {l m : Lit} (he : l.natAbs = m.natAbs)
    (hl : Watch.litUnsat s l = true) (hm : Watch.litUnsat s m = true) : l = m := by
  rw [litUnsat_eq_neg_sat] at hl hm
  have he' : (-l).natAbs = (-m).natAbs := by simpa using he
  have hh := sat_same_var he' hl hm
  exact Int.neg_inj.mp hh

theorem var_nodup_of_false {s : Watch.WS} {c : Clause} (hn : c.Nodup)
    (hf : ∀ l ∈ c, Watch.litUnsat s l = true) : (c.map varOf).Nodup := by
  induction c with
  | nil => simp
  | cons l c ih =>
    obtain ⟨hnmem, hnrest⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnrest (fun m hm => hf m (by simp [hm]))⟩
    intro hm
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hm
    have heq : m = l := unsat_same_var he (hf m (by simp [hm])) (hf l (by simp))
    exact hnmem (heq ▸ hm)

theorem sat_eq_of_pos_eq {s : Watch.WS} {cap : Nat} (hs : StateShape s cap)
    (hm : TrailMetadata s) {l m : Lit}
    (hl : Watch.litSat s l = true) (hm' : Watch.litSat s m = true)
    (he : s.tpos[l.natAbs - 1]! = s.tpos[m.natAbs - 1]!) : l = m := by
  obtain ⟨i, hi, heli, hpi, _⟩ := hm.position hs hl
  obtain ⟨j, hj, hemj, hpj, _⟩ := hm.position hs hm'
  rw [hpi, hpj] at he
  subst j
  exact heli.symm.trans hemj

theorem unsat_eq_of_pos_eq {s : Watch.WS} {cap : Nat} (hs : StateShape s cap)
    (hm : TrailMetadata s) {l m : Lit}
    (hl : Watch.litUnsat s l = true) (hm' : Watch.litUnsat s m = true)
    (he : s.tpos[l.natAbs - 1]! = s.tpos[m.natAbs - 1]!) : l = m := by
  rw [litUnsat_eq_neg_sat] at hl hm'
  have hh := sat_eq_of_pos_eq hs hm hl hm' (by simpa using he)
  exact Int.neg_inj.mp hh

private def lastStep (s : Watch.WS) (best : Option Nat) (v : Nat) : Option Nat :=
  if !Watch.isSet s v then best
  else match best with
  | none => some v
  | some b => if s.tpos[b - 1]! < s.tpos[v - 1]! then some v else best

private def LastPost (s : Watch.WS) (xs : List Nat) (o : Option Nat) : Prop :=
  match o with
  | none => ∀ v ∈ xs, Watch.isSet s v = false
  | some v => v ∈ xs ∧ Watch.isSet s v = true ∧
      ∀ u ∈ xs, Watch.isSet s u = true → s.tpos[u - 1]! ≤ s.tpos[v - 1]!

private theorem LastPost.step (s : Watch.WS) (xs : List Nat) (o : Option Nat)
    (h : LastPost s xs o) (v : Nat) : LastPost s (xs ++ [v]) (lastStep s o v) := by
  unfold lastStep
  split
  · rename_i hs
    have hv : Watch.isSet s v = false := by simpa using hs
    cases o <;> simp only [LastPost, List.mem_append, List.mem_singleton] at h ⊢ <;> grind
  · rename_i hs
    have hv : Watch.isSet s v = true := by simpa using hs
    cases o with
    | none => simp only [LastPost, List.mem_append, List.mem_singleton] at h ⊢; grind
    | some b =>
      split <;> simp only [LastPost, List.mem_append, List.mem_singleton] at h ⊢ <;> grind

private theorem last_fold_post (s : Watch.WS) (xs : List Nat) :
    ∀ (processed : List Nat) (o : Option Nat), LastPost s processed o →
      LastPost s (processed ++ xs) (xs.foldl (lastStep s) o) := by
  induction xs with
  | nil => intro processed o h; simpa using h
  | cons v xs ih =>
    intro processed o h
    have hh := ih (processed ++ [v]) (lastStep s o v) (LastPost.step s processed o h v)
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using hh

theorem lastAssignedW_post (s : Watch.WS) (xs : List Nat) :
    match Watch.lastAssignedW s xs with
    | none => ∀ v ∈ xs, Watch.isSet s v = false
    | some v => v ∈ xs ∧ Watch.isSet s v = true ∧
        ∀ u ∈ xs, Watch.isSet s u = true → s.tpos[u - 1]! ≤ s.tpos[v - 1]! := by
  exact last_fold_post s xs [] none (by simp [LastPost])

private def positionRank (s : Watch.WS) (c : Clause) : Nat :=
  c.foldl (fun n l => max n (s.tpos[l.natAbs - 1]! + 1)) 0

private theorem positionRank_bounds (s : Watch.WS) (c : Clause) (n : Nat) :
    positionRank s c ≤ n ↔ ∀ l ∈ c, s.tpos[l.natAbs - 1]! + 1 ≤ n := by
  have hfold : ∀ (xs : Clause) (acc : Nat),
      xs.foldl (fun m l => max m (s.tpos[l.natAbs - 1]! + 1)) acc ≤ n ↔
        acc ≤ n ∧ ∀ l ∈ xs, s.tpos[l.natAbs - 1]! + 1 ≤ n := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => intro acc; simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]; grind
  simpa only [positionRank, Nat.zero_le, true_and] using hfold c 0

theorem reasonOf_nodup {s : Watch.WS}
    (hdb : ∀ i, i < s.clauses.size → s.clauses[i]!.lits.toList.Nodup)
    {v : Nat} {r : Clause} (h : Watch.reasonOf s v = some r) : r.Nodup := by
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

private theorem analyze_step {s : Watch.WS} (hs : StateShape s s.clevel)
    (hm : TrailMetadata s) (hr : ReasonInv s)
    (hdb : ∀ i, i < s.clauses.size → s.clauses[i]!.lits.toList.Nodup)
    (c : Clause) (hn : c.Nodup) (hf : ∀ l ∈ c, Watch.litUnsat s l = true)
    (hlen : 1 < ((c.filter fun l => Watch.levelOf s (varOf l) == s.clevel).map varOf).length) :
    ∃ v p r,
      Watch.lastAssignedW s ((c.filter fun l => Watch.levelOf s (varOf l) == s.clevel).map varOf) = some v ∧
      c.find? (fun l => varOf l == v) = some p ∧ Watch.reasonOf s v = some r ∧
      (Watch.wresolve c r p).Nodup ∧
      (∀ l ∈ Watch.wresolve c r p, Watch.litUnsat s l = true) ∧
      (∃ l ∈ Watch.wresolve c r p, Watch.levelOf s (varOf l) = s.clevel) ∧
      positionRank s (Watch.wresolve c r p) < positionRank s c := by
  let vars := (c.filter fun l => Watch.levelOf s (varOf l) == s.clevel).map varOf
  have hset : ∀ v ∈ vars, Watch.isSet s v = true := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hsat := hf l (List.mem_filter.mp hl).1
    rw [litUnsat_eq_neg_sat] at hsat
    simpa only [varOf, Int.natAbs_neg] using litSat_implies_isSet hsat
  have hvnodup : vars.Nodup := var_nodup_of_false (List.filter_sublist.nodup hn)
    (fun l hl => hf l (List.mem_filter.mp hl).1)
  have hlast := lastAssignedW_post s vars
  cases heLast : Watch.lastAssignedW s vars with
  | none =>
    simp only [heLast] at hlast
    have hne : vars ≠ [] := by intro he; change 1 < vars.length at hlen; rw [he] at hlen; simp at hlen
    have hm' := List.getLast_mem hne
    have hf' := hlast _ hm'
    have ht' := hset _ hm'
    simp [ht'] at hf'
  | some v =>
    simp only [heLast] at hlast
    obtain ⟨p0, hp0, hv0⟩ := List.mem_map.mp hlast.1
    obtain ⟨hp0mem, hp0lev⟩ := List.mem_filter.mp hp0
    have hp0level : Watch.levelOf s (varOf p0) = s.clevel := by simpa using hp0lev
    cases heFind : c.find? (fun l => varOf l == v) with
    | none =>
      have hh := List.find?_eq_none.mp heFind p0 hp0mem
      simp [hv0] at hh
    | some p =>
      have hpvar : varOf p = v := by simpa using List.find?_some heFind
      have hpmem : p ∈ c := by
        obtain ⟨as, bs, he, _⟩ := (List.find?_eq_some_iff_append.mp heFind).2
        simp [he]
      have hplevel : Watch.levelOf s (varOf p) = s.clevel := by simpa only [hv0, hpvar] using hp0level
      have hpfalse := hf p hpmem
      have hpsat : Watch.litSat s (-p) = true := by rw [← litUnsat_eq_neg_sat]; exact hpfalse
      have hother : ∃ u ∈ vars, u ≠ v := by
        by_cases hex : ∃ u ∈ vars, u ≠ v
        · exact hex
        · have hsub : vars ⊆ [v] := by
            intro u hu
            have he : u = v := by
              by_cases huv : u = v
              · exact huv
              · exact False.elim (hex ⟨u, hu, huv⟩)
            simp [he]
          have hh := hvnodup.length_le_of_subset hsub
          change 1 < vars.length at hlen
          simp only [List.length_singleton] at hh
          omega
      obtain ⟨u, hu, huv⟩ := hother
      obtain ⟨q, hq, hqu⟩ := List.mem_map.mp hu
      obtain ⟨hqmem, hqlev⟩ := List.mem_filter.mp hq
      have hqlevel : Watch.levelOf s (varOf q) = s.clevel := by simpa using hqlev
      have hqfalse := hf q hqmem
      have hqsat : Watch.litSat s (-q) = true := by rw [← litUnsat_eq_neg_sat]; exact hqfalse
      have hqp : q ≠ p := by intro he; subst q; exact huv (hpvar ▸ hqu.symm)
      have hqbound := hlast.2.2 u hu (hset u hu)
      have hqpos : s.tpos[q.natAbs - 1]! < s.tpos[p.natAbs - 1]! := by
        have hbound : s.tpos[q.natAbs - 1]! ≤ s.tpos[p.natAbs - 1]! := by
          simpa only [varOf] using (show s.tpos[varOf q - 1]! ≤ s.tpos[varOf p - 1]! by rw [hqu, hpvar]; exact hqbound)
        have hne : s.tpos[q.natAbs - 1]! ≠ s.tpos[p.natAbs - 1]! := by
          intro he
          exact hqp (unsat_eq_of_pos_eq hs hm hqfalse hpfalse he)
        omega
      have hrcases := hr.cases hm hs hpsat
      rcases hrcases with hnone | ⟨r, hreason, hrmem, hrback⟩
      · have hh := hnone.2.2 (-q) hqsat (by simpa using hqpos)
        simp only [Int.natAbs_neg] at hh
        change Watch.levelOf s (varOf q) < Watch.levelOf s (varOf p) at hh
        rw [hqlevel, hplevel] at hh
        exact False.elim (Nat.lt_irrefl _ hh)
      · have hreason' : Watch.reasonOf s v = some r := by
          have hpv : p.natAbs = v := hpvar
          simpa only [Int.natAbs_neg, hpv] using hreason
        have hrback' : ∀ l ∈ r, l ≠ -p → Watch.litUnsat s l = true ∧
            s.tpos[l.natAbs - 1]! < s.tpos[p.natAbs - 1]! := by
          intro l hl hne
          simpa only [Int.natAbs_neg] using hrback l hl hne
        have hcback : ∀ l ∈ c, l ≠ p → s.tpos[l.natAbs - 1]! < s.tpos[p.natAbs - 1]! := by
          intro l hl hne
          have hlfalse := hf l hl
          by_cases hlevel : Watch.levelOf s (varOf l) = s.clevel
          · have hlvar : varOf l ∈ vars := List.mem_map.mpr ⟨l,
              List.mem_filter.mpr ⟨hl, by simpa using hlevel⟩, rfl⟩
            have hbound := hlast.2.2 (varOf l) hlvar (hset _ hlvar)
            have hbound' : s.tpos[l.natAbs - 1]! ≤ s.tpos[p.natAbs - 1]! := by
              simpa only [varOf] using (show s.tpos[varOf l - 1]! ≤ s.tpos[varOf p - 1]! by rw [hpvar]; exact hbound)
            have hne' : s.tpos[l.natAbs - 1]! ≠ s.tpos[p.natAbs - 1]! := by
              intro he
              exact hne (unsat_eq_of_pos_eq hs hm hlfalse hpfalse he)
            omega
          · have hlsat : Watch.litSat s (-l) = true := by rw [← litUnsat_eq_neg_sat]; exact hlfalse
            obtain ⟨i, hi, _, hpi, hli⟩ := hm.position hs hlsat
            obtain ⟨j, hj, _, hpj, hlj⟩ := hm.position hs hpsat
            simp only [Int.natAbs_neg] at hpi hli hpj hlj
            have hb := hs.bound i hi
            have hcap : Watch.levelOf s l.natAbs < s.clevel := by
              change Watch.levelOf s l.natAbs ≠ s.clevel at hlevel
              omega
            by_cases hij : i < j
            · rw [hpi, hpj]; exact hij
            · have ho := hs.ordered j i (by omega) hi
              change Watch.levelOf s p.natAbs = s.clevel at hplevel
              omega
        have hnewfalse : ∀ l ∈ Watch.wresolve c r p, Watch.litUnsat s l = true := by
          intro l hl
          rcases (wresolve_mem c r p l).mp hl with hh | hh
          · exact hf l hh.1
          · exact (hrback' l hh.1 hh.2).1
        have hnewrank : positionRank s (Watch.wresolve c r p) < positionRank s c := by
          have hnle : positionRank s (Watch.wresolve c r p) ≤ s.tpos[p.natAbs - 1]! := by
            apply (positionRank_bounds s _ _).mpr
            intro l hl
            have hlt : s.tpos[l.natAbs - 1]! < s.tpos[p.natAbs - 1]! := by
              rcases (wresolve_mem c r p l).mp hl with hh | hh
              · exact hcback l hh.1 hh.2
              · exact (hrback' l hh.1 hh.2).2
            omega
          have hple := (positionRank_bounds s c (positionRank s c)).mp (Nat.le_refl _) p hpmem
          omega
        refine ⟨v, p, r, rfl, heFind, hreason', wresolve_nodup hn (reasonOf_nodup hdb hreason') p,
          hnewfalse, ⟨q, (wresolve_mem c r p q).mpr (Or.inl ⟨hqmem, hqp⟩), hqlevel⟩, hnewrank⟩

/-- With valid backwards reasons, sufficient analysis fuel produces a
    stable asserting clause. No model of the database is assumed. -/
theorem analyze_go_eventual {s : Watch.WS} (hs : StateShape s s.clevel)
    (hm : TrailMetadata s) (hr : ReasonInv s)
    (hdb : ∀ i, i < s.clauses.size → s.clauses[i]!.lits.toList.Nodup)
    (c : Clause) (tr : List (Clause × Lit)) (hn : c.Nodup)
    (hf : ∀ l ∈ c, Watch.litUnsat s l = true)
    (hcur : ∃ l ∈ c, Watch.levelOf s (varOf l) = s.clevel) :
    ∃ out steps threshold, out.Nodup ∧ (∀ l ∈ out, Watch.litUnsat s l = true) ∧
      (out.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length = 1 ∧
      ∀ f, threshold ≤ f → Watch.analyzeW.go s s.clevel c tr f = (out, steps) := by
  by_cases hsmall : ((c.filter fun l => Watch.levelOf s (varOf l) == s.clevel).map varOf).length ≤ 1
  · refine ⟨c, tr.reverse, 1, hn, hf, ?_, ?_⟩
    · obtain ⟨l, hl, hlev⟩ := hcur
      have hin : l ∈ c.filter (fun l => Watch.levelOf s (varOf l) == s.clevel) :=
        List.mem_filter.mpr ⟨hl, by simpa using hlev⟩
      have hpos : 0 < (c.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length := by
        apply List.length_pos_iff.mpr
        intro he
        simp [he] at hin
      simp only [List.length_map] at hsmall
      omega
    · intro f hf'
      cases f with
      | zero => omega
      | succ f => simpa only [Watch.analyzeW.go, ite_eq_left hsmall]
  · have hlarge : 1 < ((c.filter fun l => Watch.levelOf s (varOf l) == s.clevel).map varOf).length := by omega
    obtain ⟨v, p, r, heLast, heFind, heReason, hnewN, hnewF, hnewC, hnewRank⟩ :=
      analyze_step hs hm hr hdb c hn hf hlarge
    obtain ⟨out, steps, threshold, hoN, hoF, hoC, hoEq⟩ :=
      analyze_go_eventual hs hm hr hdb (Watch.wresolve c r p) ((r, p) :: tr) hnewN hnewF hnewC
    refine ⟨out, steps, threshold + 1, hoN, hoF, hoC, ?_⟩
    intro f hf'
    cases f with
    | zero => omega
    | succ f =>
      simp only [Watch.analyzeW.go, ite_eq_right hsmall, heLast, heFind, heReason]
      exact hoEq f (by omega)
termination_by positionRank s c
  decreasing_by exact hnewRank

theorem analyzeW_eventual {s : Watch.WS} (hs : StateShape s s.clevel)
    (hm : TrailMetadata s) (hr : ReasonInv s)
    (hdb : ∀ i, i < s.clauses.size → s.clauses[i]!.lits.toList.Nodup)
    (c : Clause) (hn : c.Nodup) (hf : ∀ l ∈ c, Watch.litUnsat s l = true)
    (hcur : ∃ l ∈ c, Watch.levelOf s (varOf l) = s.clevel) :
    ∃ out steps threshold, out.Nodup ∧ (∀ l ∈ out, Watch.litUnsat s l = true) ∧
      (out.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length = 1 ∧
      ∀ f, threshold ≤ f → Watch.analyzeW s c s.clevel f = (out, steps) :=
  analyze_go_eventual hs hm hr hdb c [] hn hf hcur

end Lynth.Sat.Proof
