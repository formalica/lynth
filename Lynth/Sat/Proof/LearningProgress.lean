module

import all Lynth.Sat.Proof.ClauseAddition
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: LearningProgress. -/

namespace Lynth.Sat.Proof

def learntState (s : Watch.WS) (cl : Clause) : Watch.WS :=
  learntWatched (Watch.bumpVmtf {s with clauses := s.clauses.push ⟨cl.toArray, 2⟩} (cl.map varOf))
    cl.toArray s.clauses.size

def assertedState (s : Watch.WS) (cl : Clause) (back : Nat) : Watch.WS :=
  let b := Watch.backjump (learntState s cl) back
  (Watch.enqLit b cl.toArray[0]! (some s.clauses.size) b.clevel).1

theorem learntState_data (s : Watch.WS) (cl : Clause) : SameData (learntState s cl) (added s cl.toArray) := by
  have hh := (bumpVmtf_data {s with clauses := s.clauses.push ⟨cl.toArray, 2⟩} (cl.map varOf)).learntWatched cl.toArray s.clauses.size
  rw [learntWatched_push] at hh
  exact hh

theorem list_mem_tail_of_ne_head {cl : Clause} {l : Lit} (hne : cl ≠ []) (hl : l ∈ cl)
    (hh : l ≠ cl.toArray[0]!) : l ∈ cl.tail := by
  cases cl with
  | nil => contradiction
  | cons a rest =>
    simp only [List.tail_cons]
    apply (List.mem_cons.mp hl).resolve_left
    simpa using hh

theorem list_array_second (cl : Clause) : cl.toArray[1]! = cl.tail.toArray[0]! := by
  cases cl with
  | nil => rfl
  | cons a rest => cases rest <;> simp

theorem PreparedInfo.unique {s : Watch.WS} {cl : Clause} {back : Nat} (h : PreparedInfo s cl back) :
    (cl.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length = 1 := by
  cases cl with
  | nil => exact False.elim (h.nonempty rfl)
  | cons a rest =>
    have hhead : Watch.levelOf s (varOf a) = s.clevel := by simpa using h.headLevel
    have hrest : rest.filter (fun l => Watch.levelOf s (varOf l) == s.clevel) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl he
      have hb := h.tailLevel l hl
      have heq : Watch.levelOf s (varOf l) = s.clevel := by simpa using he
      have hback := h.backBound
      omega
    simp [List.filter_cons, hhead, hrest]

structure AssertPost (cnf : CNF) (s : Watch.WS) (cl : Clause) (back : Nat) : Prop where
  unset : Watch.litUnset (Watch.backjump (learntState s cl) back) cl.toArray[0]! = true
  tail : cl.tail.all (Watch.litUnsat (Watch.backjump (learntState s cl) back)) = true
  enqueued : (Watch.enqLit (Watch.backjump (learntState s cl) back) cl.toArray[0]!
    (some s.clauses.size) (Watch.backjump (learntState s cl) back).clevel).2 = true
  inv : BasicInv cnf (assertedState s cl back)
  safe : WatchSafe (assertedState s cl back)
  clauses : (assertedState s cl back).clauses = s.clauses.push ⟨cl.toArray, 2⟩
  nvars : (assertedState s cl back).nvars = s.nvars

theorem asserting_progress {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s) (hlow : WatchLow s)
    (cl : Clause) (back : Nat) (hn : cl.Nodup) (hf : ∀ l ∈ cl, Watch.litUnsat s l = true)
    (hv : ∀ l ∈ cl, 0 < l.natAbs ∧ l.natAbs ≤ s.nvars) (hi : PreparedInfo s cl back) : AssertPost cnf s cl back := by
  let arr := cl.toArray
  let a := arr[0]!
  let w := learntState s cl
  let b := Watch.backjump w back
  let e := Watch.enqLit b a (some s.clauses.size) b.clevel
  have hlen : 0 < arr.size := by
    simpa [arr] using List.length_pos_iff.mpr hi.nonempty
  have hmem : a ∈ cl := by simpa [a, arr] using getElem!_mem arr 0 hlen
  have hadd : RawInv cnf (added s arr) := h.toRawInv.added arr (by simpa [arr] using hv) (by simpa [arr] using hn) hlen
  have hd : SameData w (added s arr) := learntState_data s cl
  have hw : RawInv cnf w := hadd.frame hd
  have halow : LowUpTo w s.clauses.size := (hlow.added arr).frame hd
  have hwa : w.assign = s.assign := hd.assign
  have hwl : w.alevel = s.alevel := hd.alevel
  have hwc : w.clevel = s.clevel := hd.clevel
  have hwn : w.nvars = s.nvars := hd.nvars
  have hwcs : w.clauses = s.clauses.push ⟨arr, 2⟩ := hd.clauses
  have hback : back < w.clevel := by rw [hwc]; exact hi.backBound
  have hb : RawInv cnf b := hw.backjump back hback
  have hbcur : b.clevel = back := backjump_clevel w back
  have hbstat := backjump_go_static back w.nvars w w.nvars
  change b.clauses = w.clauses ∧ b.watches = w.watches ∧ b.nvars = w.nvars at hbstat
  have hbcs : b.clauses = s.clauses.push ⟨arr, 2⟩ := hbstat.1.trans hwcs
  have hbvars : b.nvars = s.nvars := hbstat.2.2.trans hwn
  have hkeep : ∀ x, Watch.litSat s x = true → Watch.levelOf s x.natAbs ≤ back →
      Watch.litSat b x = true ∧ Watch.levelOf b x.natAbs = Watch.levelOf s x.natAbs := by
    intro x hxs hxl
    have hxw : Watch.litSat w x = true := (litSat_assign_eq hwa x).trans hxs
    have hlev := levelOf_data_eq hwa hwl x.natAbs
    have hxb := backjump_low hw.shape hw.metadata back hxw (by rw [hlev]; exact hxl)
    exact ⟨hxb, (levelOf_eq_of_alevel (backjump_alevel w back) (litSat_implies_isSet hxw) (litSat_implies_isSet hxb)).trans hlev⟩
  have htail : ∀ l ∈ cl.tail, Watch.litUnsat b l = true ∧ Watch.levelOf b l.natAbs = Watch.levelOf s l.natAbs := by
    intro l hl
    have hls : Watch.litSat s (-l) = true := by rw [← litUnsat_eq_neg_sat]; exact hf l (List.mem_of_mem_tail hl)
    have hh := hkeep (-l) hls (by simpa only [varOf, Int.natAbs_neg] using hi.tailLevel l hl)
    simpa only [← litUnsat_eq_neg_sat, Int.natAbs_neg] using hh
  have hunset : Watch.litUnset b a = true := by
    have haf : Watch.litSat w (-a) = true := by
      rw [litSat_assign_eq hwa, ← litUnsat_eq_neg_sat]
      exact hf a hmem
    have hhead : Watch.levelOf w (-a).natAbs = s.clevel := by
      simpa only [Int.natAbs_neg, varOf, levelOf_data_eq hwa hwl] using hi.headLevel
    have hh := backjump_high_unset hw.shape hw.metadata back haf (by rw [hhead]; exact hi.backBound)
    simpa only [Watch.litUnset, Int.natAbs_neg] using hh
  have hok : e.2 = true := by
    apply enqLit_true_of_unset (hv a hmem).1
    · rw [hb.shape.assignSize, hbvars]
      have hh := hv a hmem
      omega
    · exact hunset
  have he : Watch.enqLit b a (some s.clauses.size) b.clevel = (e.1, true) := Prod.ext rfl hok
  have href : s.clauses.size < b.clauses.size := by rw [hbcs, Array.size_push]; omega
  have hbcnew : b.clauses[s.clauses.size]!.lits = arr := by rw [hbcs, getElem!_push_last]
  have hre : EnqReason b a (some s.clauses.size) b.clevel := by
    refine ⟨href, by rw [hbcnew]; simpa [arr] using hmem, ?_⟩
    intro l hl hne
    rw [hbcnew] at hl
    have hlt : l ∈ cl.tail := list_mem_tail_of_ne_head hi.nonempty (by simpa [arr] using hl) hne
    exact (htail l hlt).1
  have heinv : RawInv cnf e.1 := hb.enq_same hre he
  have hestat := enqLit_frame b a (some s.clauses.size) b.clevel
  rw [he] at hestat
  dsimp only at hestat
  have hecs : e.1.clauses = s.clauses.push ⟨arr, 2⟩ := hestat.1.trans hbcs
  have henvars : e.1.nvars = s.nvars := hestat.2.1.trans hbvars
  have hecur : e.1.clevel = back := hestat.2.2.1.trans hbcur
  have hesat : Watch.litSat e.1 a = true := enqLit_success_sat he
  have henew : e.1.clauses[s.clauses.size]!.lits = arr := by rw [hecs, getElem!_push_last]
  have hekeep : ∀ x, Watch.litSat s x = true → Watch.levelOf s x.natAbs ≤ back →
      Watch.litSat e.1 x = true ∧ Watch.levelOf e.1 x.natAbs = Watch.levelOf s x.natAbs := by
    intro x hxs hxl
    have hh := hkeep x hxs hxl
    have hh' := enqLit_old_sat hb.shape hb.metadata he hh.1
    exact ⟨hh'.1, hh'.2.trans hh.2⟩
  have hebasic : BasicInv cnf e.1 := by
    refine ⟨heinv, ?_⟩
    intro c hc hsz
    by_cases hco : c < s.clauses.size
    · have hcold : e.1.clauses[c]!.lits = s.clauses[c]!.lits := by rw [hecs, getElem!_push_old _ _ _ hco]
      have hold := h.units c hco (by rw [← hcold]; exact hsz)
      have hh := hekeep _ hold.1 (by rw [hold.2]; exact Nat.zero_le _)
      have hhead := congrArg (fun lits : Array Int => lits[0]!) hcold
      rw [hhead]
      exact ⟨hh.1, hh.2.trans hold.2⟩
    · have hcn : c = s.clauses.size := by rw [hecs, Array.size_push] at hc; omega
      subst c
      rw [henew] at hsz ⊢
      have htne : cl.tail = [] := by
        have hh : cl.length = 1 := by simpa [arr] using hsz
        cases cl with
        | nil => rfl
        | cons l rest => simpa using hh
      have hzero := hi.emptyBack htne
      refine ⟨hesat, ?_⟩
      have hbound := heinv.metadata.sat_level_bound heinv.shape hesat
      rw [hecur, hzero] at hbound
      change Watch.levelOf e.1 a.natAbs = 0
      omega
  have heSafeOld : SafeUpTo e.1 s.clauses.size := (halow.backjump_safe hw back hback).enq hb he
  have hesafe : WatchSafe e.1 := by
    intro key hk ww hww l hekey hfalse hpos
    have hwref := hebasic.table.refs _ (getElem!_mem _ _ hk) ww (by simpa using hww)
    by_cases hnewref : ww.cref = s.clauses.size
    · obtain ⟨i, hi2, hiArr, hli⟩ := hebasic.table.watched_literal hebasic.valid hk hww hfalse hekey
      have hclmem : a ∈ e.1.clauses[ww.cref]!.lits.toList := by rw [hnewref, henew]; simpa [arr] using hmem
      rw [hnewref, henew] at hli
      have h2 : 2 ≤ arr.size := by rw [hnewref, henew] at hwref; exact hwref.2
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · have hfalsea : Watch.litUnsat e.1 a = true := by rw [hli] at hfalse; exact hfalse
        exact False.elim (sat_false_absurd hesat hfalsea)
      · have htailne : cl.tail ≠ [] := by
          intro hh
          have hlenTail : cl.tail.length = cl.length-1 := List.length_tail
          rw [hh] at hlenTail
          change 2 ≤ cl.length at h2
          simp only [List.length_nil] at hlenTail
          omega
        have hlev1 : Watch.levelOf s arr[1]!.natAbs = back := by
          rw [show arr[1]! = cl.tail.toArray[0]! from list_array_second cl]
          exact hi.secondLevel htailne
        have hf1 : Watch.litSat s (-arr[1]!) = true := by
          rw [← litUnsat_eq_neg_sat]
          exact hf _ (by simpa [arr] using getElem!_mem arr 1 (by omega))
        have hret := hekeep (-arr[1]!) hf1 (by simpa only [Int.natAbs_neg] using Nat.le_of_eq hlev1)
        have hlevNew : Watch.levelOf e.1 arr[1]!.natAbs = back := by
          have heq : Watch.levelOf e.1 arr[1]!.natAbs = Watch.levelOf s arr[1]!.natAbs := by
            simpa only [Int.natAbs_neg] using hret.2
          exact heq.trans hlev1
        refine ⟨a, hclmem, hesat, ?_⟩
        rw [hli, hlevNew]
        have hbound := heinv.metadata.sat_level_bound heinv.shape hesat
        rwa [hecur] at hbound
    · have hwold : ww.cref < s.clauses.size := by rw [hecs, Array.size_push] at hwref; omega
      exact heSafeOld key hk ww hww hwold l hekey hfalse hpos
  exact ⟨hunset, List.all_eq_true.mpr (fun l hl => (htail l hl).1), hok, hebasic, hesafe, hecs, henvars⟩

end Lynth.Sat.Proof
