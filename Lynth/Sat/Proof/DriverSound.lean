module

import all Lynth.Sat.Proof.FuelProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: DriverSound. -/

namespace Lynth.Sat.Proof

theorem wcdcl_ne_unsat (fuel : Nat) :
    ∀ (s : Watch.WS) (learnt confTotal rIdx sinceR rBase : Nat)
      (acc : List (Clause × List (Clause × Lit) × Clause)), SoundInv ρ s s.clevel →
      (Watch.wcdcl s fuel learnt confTotal rIdx sinceR rBase acc).result ≠ some .unsat := by
  induction fuel with
  | zero => intros; simp [Watch.wcdcl]
  | succ fuel ih =>
    intro s learnt confTotal rIdx sinceR rBase acc h
    simp only [Watch.wcdcl]
    split
    · apply ih
      rw [backjump_clevel]
      exact h.backjump 0
    · have hp := propLoop_sound fuel s h
      split
      · simp
      · rename_i s' cref f' heprop
        rw [heprop] at hp
        have hlevel : s'.clevel = s.clevel := hp.2.1
        have hinv : SoundInv ρ s' s'.clevel := by rw [hlevel]; exact hp.1
        have hcref : cref < s'.clauses.size := hp.2.2.2 cref rfl
        split
        · rename_i hroot
          have hz' : s'.clevel = 0 := by simpa using hroot
          have hz : s.clevel = 0 := hlevel ▸ hz'
          exact False.elim (hp.2.2.1 hz cref rfl)
        · have hmodel := analyzeW_holds hinv.db (hinv.db cref hcref) s'.clevel fuel
          have hvalid := analyzeW_valid hinv.valid (hinv.valid cref hcref) s'.clevel fuel
          split
          · rename_i hempty
            have he := List.isEmpty_iff.mp hempty
            have hm := hmodel
            rw [he] at hm
            simp [ClauseHolds] at hm
          · split
            · simp
            · rename_i prepared blvl heprep
              have hpm := prepareLearnt_holds heprep hmodel
              have hpv : ∀ l ∈ prepared, 0 < l.natAbs ∧ l.natAbs ≤ s'.nvars := by
                intro l hl
                exact hvalid l ((prepareLearnt_mem heprep l).mp hl)
              let arr := prepared.toArray
              let nc := s'.clauses.size
              let newClause : Watch.WClause := {lits := arr, search := 2}
              let pushed := {s' with clauses := s'.clauses.push newClause}
              let bumped := Watch.bumpVmtf pushed (prepared.map varOf)
              let watched := learntWatched bumped arr nc
              let back := Watch.backjump watched blvl
              have hpush : SoundInv ρ pushed s'.clevel :=
                hinv.pushClause newClause (by simpa [newClause, arr] using hpm)
                  (by simpa [newClause, arr] using hpv)
              have hbcore : Core bumped = Core pushed := bumpVmtf_core pushed _
              have hbInv : SoundInv ρ bumped s'.clevel := hpush.frame hbcore
              have hbcl : bumped.clauses = s'.clauses.push newClause := Core.clauses_eq hbcore
              have hwat : SoundInv ρ watched s'.clevel := by
                apply learntWatched_inv hbInv arr nc
                · rw [hbcl, Array.size_push]; exact Nat.lt_succ_self _
                · rw [hbcl]
                  exact congrArg (fun c : Watch.WClause => c.lits.size)
                    (getElem!_push_last s'.clauses newClause)
              have hback : SoundInv ρ back back.clevel := by
                rw [show back.clevel = blvl from backjump_clevel watched blvl]
                exact hwat.backjump blvl
              let e := Watch.enqLit back arr[0]! (some nc) back.clevel
              change (if !(Watch.litUnset back arr[0]!) ||
                  !(prepared.tail.all (Watch.litUnsat back)) then
                  {result := none, learnt := learnt, restarts := rIdx, traces := acc}
                else if !e.2 then
                  {result := none, learnt := learnt, restarts := rIdx, traces := acc}
                else Watch.wcdcl e.1 fuel (learnt + 1) (confTotal + 1) rIdx (sinceR + 1) rBase
                  ((s'.clauses[cref]!.lits.toList,
                    (Watch.analyzeW s' s'.clauses[cref]!.lits.toList s'.clevel fuel).2, prepared) :: acc)
                ).result ≠ some .unsat
              split
              · simp
              · rename_i hguard
                have hg : prepared.tail.all (Watch.litUnsat back) = true := by
                  have hh := Bool.eq_false_iff.mpr hguard
                  cases hb : prepared.tail.all (Watch.litUnsat back) <;> simp_all
                have hroot : back.clevel = 0 → LitHolds ρ arr[0]! := by
                  intro hz
                  exact root_head_holds (by simpa only [hz] using hback.trail) hpm hg
                split
                · simp
                · rename_i heok
                  have hok : e.2 = true := by simpa using heok
                  have heq : Watch.enqLit back arr[0]! (some nc) back.clevel = (e.1, true) :=
                    Prod.ext rfl hok
                  have h3 := hback.enq (Nat.le_refl _) hroot heq
                  have hf : e.1.clevel = back.clevel :=
                    (enqLit_frame back arr[0]! (some nc) back.clevel).2.2.1
                  apply ih
                  rw [hf]
                  exact h3
      · rename_i s' f' heprop
        rw [heprop] at hp
        have hlevel : s'.clevel = s.clevel := hp.2.1
        have hinv : SoundInv ρ s' s'.clevel := by rw [hlevel]; exact hp.1
        have hn := getNext_core s'
        split
        · simp
        · rename_i s'' v henext
          rw [henext] at hn
          have hlevel' : s''.clevel = s'.clevel := Core.clevel_eq hn
          have hnext : SoundInv ρ s'' s''.clevel := by
            rw [hlevel']; exact hinv.frame hn
          let lit := if Watch.savedPhase s'' (v + 1) then Int.ofNat (v + 1) else -Int.ofNat (v + 1)
          let e := Watch.enqLit s'' lit none (s''.clevel + 1)
          change (if !e.2 then {result := none, learnt := learnt, restarts := rIdx, traces := acc}
            else Watch.wcdcl {e.1 with clevel := e.1.clevel + 1}
              fuel learnt confTotal rIdx sinceR rBase acc).result ≠ some .unsat
          split
          · simp
          · rename_i heok
            have hok : e.2 = true := by simpa using heok
            have heq : Watch.enqLit s'' lit none (s''.clevel + 1) = (e.1, true) := Prod.ext rfl hok
            have h3 := hnext.enq (Nat.le_succ _) (fun hz => False.elim (by omega)) heq
            have hf : e.1.clevel = s''.clevel := (enqLit_frame s'' lit none (s''.clevel + 1)).2.2.1
            apply ih
            have hh := h3.setClevel (e.1.clevel + 1)
            simpa only [hf] using hh

end Lynth.Sat.Proof
