module

import all Lynth.Sat.Proof.RawTrail
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: PropagationSound. -/

namespace Lynth.Sat.Proof

theorem litUnsat_of_not_sat_not_unset {s : Watch.WS} {l : Lit}
    (hs : Watch.litSat s l = false) (hu : Watch.litUnset s l = false) :
    Watch.litUnsat s l = true := by
  have hh : Watch.litUnset s l ≠ true := by rw [hu]; decide
  simp only [Watch.litUnset, ne_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    not_or] at hh
  obtain ⟨⟨hz, hb⟩, hbyte⟩ := hh
  have hlt : s.assign[l.natAbs - 1]! < 2 := by
    change ¬ (2 : UInt8).toNat ≤ (s.assign[l.natAbs - 1]!).toNat at hbyte
    change (s.assign[l.natAbs - 1]!).toNat < (2 : UInt8).toNat
    omega
  rcases (byte_lt_two _).mp hlt with he | he <;>
    by_cases hp : 0 < l <;>
    simp [Watch.litSat, Watch.litUnsat, hz, hb, hp, he] at hs ⊢ <;> omega

theorem enqLit_true_of_unset {s : Watch.WS} {l : Lit}
    (hz : 0 < l.natAbs) (hb : l.natAbs - 1 < s.assign.size)
    (hu : Watch.litUnset s l = true) (reason : Option Nat) (level : Nat) :
    (Watch.enqLit s l reason level).2 = true := by
  have hinvalid : ¬(l.natAbs == 0 || s.assign.size ≤ l.natAbs - 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    omega
  have hnset : Watch.isSet s l.natAbs = false := by
    apply Bool.eq_false_iff.mpr
    intro hset
    simp only [Watch.isSet, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hset
    simp only [Watch.litUnset, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
    have hge : (2 : UInt8) ≤ s.assign[l.natAbs - 1]! := by grind
    have hlt := hset.2
    change (s.assign[l.natAbs - 1]!).toNat < (2 : UInt8).toNat at hlt
    change (2 : UInt8).toNat ≤ (s.assign[l.natAbs - 1]!).toNat at hge
    omega
  simp [Watch.enqLit, hinvalid, hnset]

theorem scanGo_none (s : Watch.WS) (c : Watch.WClause) (k upto : Nat) :
    Watch.scanGo s c k upto = none →
      ∀ i, k ≤ i → i < upto → i < c.lits.size → Watch.litUnsat s c.lits[i]! = true := by
  fun_induction Watch.scanGo s c k upto
  · intro hn i hki hiu hic
    omega
  · rename_i k hku hkn
    intro hn
    rw [Watch.scanGo.eq_def, if_neg hku, if_pos hkn] at hn
    contradiction
  · rename_i k hku hkn ih
    intro hn i hki hiu hic
    rw [Watch.scanGo.eq_def, if_neg hku, if_neg hkn] at hn
    by_cases he : i = k
    · subst i
      simp_all
    · exact ih hn i (by omega) hiu hic

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem findNewWatch_inv {ρ : Valuation} {s : Watch.WS} {cap : Nat}
    (h : SoundInv ρ s cap) (cref : Nat) (p : Int) :
    SoundInv ρ (Watch.visitWatch.findNewWatch s cref p).1 cap := by
  unfold Watch.visitWatch.findNewWatch
  dsimp only
  split
  · exact moveWatch_sound_inv h _ _ _
  · split
    · exact moveWatch_sound_inv h _ _ _
    · exact h

theorem findNewWatch_clevel (s : Watch.WS) (cref : Nat) (p : Int) :
    (Watch.visitWatch.findNewWatch s cref p).1.clevel = s.clevel := by
  unfold Watch.visitWatch.findNewWatch
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem findNewWatch_none {s s' : Watch.WS} {cref : Nat} {p : Int}
    (h : Watch.visitWatch.findNewWatch s cref p = (s', none)) :
    s' = s ∧ ∀ i, 2 ≤ i → i < s.clauses[cref]!.lits.size →
      Watch.litUnsat s s.clauses[cref]!.lits[i]! = true := by
  unfold Watch.visitWatch.findNewWatch at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hfirst
    split at h
    · simp at h
    · rename_i hsecond
      have he : s = s' := by injection h
      refine ⟨he.symm, ?_⟩
      intro i hi2 hi
      by_cases hcur : i < Nat.max (Nat.min s.clauses[cref]!.search s.clauses[cref]!.lits.size) 2
      · exact scanGo_none _ _ _ _ hsecond i hi2 hcur hi
      · exact scanGo_none _ _ _ _ hfirst i (by omega) hi hi

theorem root_not_falsified_clause {ρ : Valuation} {s : Watch.WS}
    (hi : StateTrailInv ρ s 0) {c : Array Int} (hc : ClauseHolds ρ c.toList)
    (hf : ∀ i, i < c.size → Watch.litUnsat s c[i]! = true) : False := by
  obtain ⟨l, hl, ht⟩ := hc
  have hl' : l ∈ c := by simpa using hl
  obtain ⟨i, hi', he⟩ := Array.mem_iff_getElem.mp hl'
  have hh := hf i hi'
  rw [getElem!_pos c i hi', he] at hh
  exact litUnsat_false_at_root hi hh ht

theorem root_unit_holds {ρ : Valuation} {s : Watch.WS}
    (hi : StateTrailInv ρ s 0) {c : Array Int} (hc : ClauseHolds ρ c.toList)
    (idx : Nat) (hf : ∀ i, i < c.size → i ≠ idx → Watch.litUnsat s c[i]! = true) :
    LitHolds ρ c[idx]! := by
  obtain ⟨l, hl, ht⟩ := hc
  have hl' : l ∈ c := by simpa using hl
  obtain ⟨i, hi', he⟩ := Array.mem_iff_getElem.mp hl'
  by_cases hh : i = idx
  · subst i
    simpa only [getElem!_pos c idx hi', he] using ht
  · have hfalse := hf i hi' hh
    rw [getElem!_pos c i hi', he] at hfalse
    exact False.elim (litUnsat_false_at_root hi hfalse ht)

theorem DatabaseValid.atIndex {s : Watch.WS} (h : DatabaseValid s)
    {cref i : Nat} (hc : cref < s.clauses.size) (hi : i < s.clauses[cref]!.lits.size) :
    0 < s.clauses[cref]!.lits[i]!.natAbs ∧ s.clauses[cref]!.lits[i]!.natAbs ≤ s.nvars := by
  apply h cref hc
  have hh : s.clauses[cref]!.lits[i]! ∈ s.clauses[cref]!.lits :=
    Array.mem_iff_getElem.mpr ⟨i, hi,
      (getElem!_pos s.clauses[cref]!.lits i hi).symm⟩
  simpa using hh

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem findNewWatch_watches (s : Watch.WS) (cref : Nat) (p : Int) :
    (Watch.visitWatch.findNewWatch s cref p).1.watches = s.watches := by
  unfold Watch.visitWatch.findNewWatch
  dsimp only
  split
  · rfl
  · split <;> rfl

def VisitPost (ρ : Valuation) (cap : Nat) (o : Watch.WS × Watch.VisitRes) : Prop :=
  SoundInv ρ o.1 cap ∧ o.1.clevel = cap ∧
    (cap = 0 → ∀ c, o.2 = .conflict c → False) ∧
    (∀ c, o.2 = .conflict c → c < o.1.clauses.size)

theorem visitWatch_sound {ρ : Valuation} {s : Watch.WS}
    (h : SoundInv ρ s s.clevel) (p : Int) (j : Nat)
    (hwi : Watch.widx p < s.watches.size)
    (hj : j < s.watches[Watch.widx p]!.size) :
    VisitPost ρ s.clevel (Watch.visitWatch s p j) := by
  let wi := Watch.widx p
  let w := s.watches[wi]![j]!
  let c := s.clauses[w.cref]!
  have hwli : s.watches[wi]! ∈ s.watches := getElem!_mem _ _ hwi
  have hwj : w ∈ s.watches[wi]! := getElem!_mem _ _ hj
  obtain ⟨hcidx, hsize⟩ := h.refs _ hwli _ hwj
  change 2 ≤ c.lits.size at hsize
  have hc : ClauseHolds ρ c.lits.toList := h.db w.cref hcidx
  have hv0 : 0 < c.lits[0]!.natAbs ∧ c.lits[0]!.natAbs ≤ s.nvars :=
    h.valid.atIndex hcidx (show 0 < c.lits.size by omega)
  have hv1 : 0 < c.lits[1]!.natAbs ∧ c.lits[1]!.natAbs ≤ s.nvars :=
    h.valid.atIndex hcidx (show 1 < c.lits.size by omega)
  unfold Watch.visitWatch
  dsimp only
  split
  · exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩
  · split
    · exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩
    · rename_i hs0
      split
      · exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩
      · rename_i hs1
        have hsf0 : Watch.litSat s c.lits[0]! = false := Bool.eq_false_iff.mpr hs0
        have hsf1 : Watch.litSat s c.lits[1]! = false := Bool.eq_false_iff.mpr hs1
        split
        · rename_i s' k hefind
          have hinv := findNewWatch_inv h w.cref p
          have hlev := findNewWatch_clevel s w.cref p
          have hwat := findNewWatch_watches s w.cref p
          rw [hefind] at hinv hlev hwat
          dsimp only at hinv hlev hwat
          have href' := hinv.refs s.watches[wi]! (by rw [hwat]; exact hwli) w hwj
          have hrem := hinv.removeWatch wi j
          have hadd := hrem.addWatch (Watch.widx (-s'.clauses[w.cref]!.lits[0]!)) w href'
          exact ⟨hadd, hlev, (by intro hz c he; cases he), (by intro c he; cases he)⟩
        · rename_i s' hefind
          obtain ⟨hss, htail⟩ := findNewWatch_none hefind
          subst s'
          split
          · rename_i hu0
            split
            · exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩
            · rename_i hu1
              have hf1 := litUnsat_of_not_sat_not_unset hsf1 (Bool.eq_false_iff.mpr hu1)
              have hunit : s.clevel = 0 → LitHolds ρ c.lits[0]! := by
                intro hz
                apply root_unit_holds (by simpa only [hz] using h.trail) hc 0
                intro i hi hne
                by_cases he : i = 1
                · subst i; exact hf1
                · exact htail i (by omega) hi
              have hok := enqLit_true_of_unset hv0.1
                (by rw [h.trail.assignSize]; omega) hu0 (some w.cref) s.clevel
              let s'' := (Watch.enqLit s c.lits[0]! (some w.cref) s.clevel).1
              have he : Watch.enqLit s c.lits[0]! (some w.cref) s.clevel = (s'', true) :=
                Prod.ext rfl hok
              rw [he]
              refine ⟨h.enq (Nat.le_refl _) hunit he, ?_, (by intro hz c he; cases he), (by intro c he; cases he)⟩
              have hframe := enqLit_frame s c.lits[0]! (some w.cref) s.clevel
              rw [he] at hframe
              exact hframe.2.2.1
          · rename_i hu0
            split
            · rename_i hu1
              have hf0 := litUnsat_of_not_sat_not_unset hsf0 (Bool.eq_false_iff.mpr hu0)
              have hunit : s.clevel = 0 → LitHolds ρ c.lits[1]! := by
                intro hz
                apply root_unit_holds (by simpa only [hz] using h.trail) hc 1
                intro i hi hne
                by_cases he : i = 0
                · subst i; exact hf0
                · exact htail i (by omega) hi
              let swapped := {s with clauses := s.clauses.modify w.cref (fun cl => {cl with lits := Watch.swapLits cl.lits 0 1})}
              have hswap : SoundInv ρ swapped s.clevel := by
                apply h.modifyClauses
                · intro cl; simp [Watch.swapLits]
                · intro cl l; exact mem_swapLits cl.lits 0 1 l
              have hok := enqLit_true_of_unset (s := swapped) hv1.1
                (by change c.lits[1]!.natAbs - 1 < s.assign.size; rw [h.trail.assignSize]; omega)
                hu1 (some w.cref) s.clevel
              let s'' := (Watch.enqLit swapped c.lits[1]! (some w.cref) s.clevel).1
              have he : Watch.enqLit swapped c.lits[1]! (some w.cref) s.clevel = (s'', true) :=
                Prod.ext rfl hok
              rw [he]
              refine ⟨hswap.enq (Nat.le_refl _) hunit he, ?_, (by intro hz c he; cases he), (by intro c he; cases he)⟩
              have hframe := enqLit_frame swapped c.lits[1]! (some w.cref) s.clevel
              rw [he] at hframe
              exact hframe.2.2.1
            · rename_i hu1
              have hf0 := litUnsat_of_not_sat_not_unset hsf0 (Bool.eq_false_iff.mpr hu0)
              have hf1 := litUnsat_of_not_sat_not_unset hsf1 (Bool.eq_false_iff.mpr hu1)
              refine ⟨h, rfl, ?_, ?_⟩
              · intro hz cref he
                apply root_not_falsified_clause (by simpa only [hz] using h.trail) hc
                intro i hi
                by_cases he : i = 0
                · subst i; exact hf0
                · by_cases he' : i = 1
                  · subst i; exact hf1
                  · exact htail i (by omega) hi
              · intro cref he
                cases he
                exact hcidx

end Lynth.Sat.Proof


namespace Lynth.Sat.Proof

def PropPost (ρ : Valuation) (cap : Nat) (o : Watch.WS × Watch.POut × Nat) : Prop :=
  SoundInv ρ o.1 cap ∧ o.1.clevel = cap ∧
    (cap = 0 → ∀ c, o.2.1 = .conflict c → False) ∧
    (∀ c, o.2.1 = .conflict c → c < o.1.clauses.size)

theorem propLit_sound (fuel : Nat) : ∀ (s : Watch.WS) (p : Int) (j : Nat),
    SoundInv ρ s s.clevel → PropPost ρ s.clevel (Watch.propLit s p j fuel) := by
  induction fuel with
  | zero => intro s p j h; exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩
  | succ fuel ih =>
    intro s p j h
    simp only [Watch.propLit]
    split
    · rename_i hj
      change j < s.watches[Watch.widx p]!.size at hj
      have hwi : Watch.widx p < s.watches.size := by
        by_cases hb : Watch.widx p < s.watches.size
        · exact hb
        · rw [getElem!_neg s.watches (Watch.widx p) hb] at hj
          change j < 0 at hj
          omega
      have hv := visitWatch_sound h p j hwi hj
      split
      · rename_i s' he
        rw [he] at hv
        have hs : s'.clevel = s.clevel := hv.2.1
        rw [← hs]
        apply ih
        rw [hs]
        exact hv.1
      · rename_i s' he
        rw [he] at hv
        have hs : s'.clevel = s.clevel := hv.2.1
        rw [← hs]
        apply ih
        rw [hs]
        exact hv.1
      · rename_i s' c he
        rw [he] at hv
        exact ⟨hv.1, hv.2.1, (fun hz _ _ => hv.2.2.1 hz c rfl),
          fun c' hc => by cases hc; exact hv.2.2.2 c rfl⟩
    · exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩

theorem propLoop_sound (fuel : Nat) : ∀ s : Watch.WS,
    SoundInv ρ s s.clevel → PropPost ρ s.clevel (Watch.propLoop s fuel) := by
  induction fuel with
  | zero => intro s h; exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩
  | succ fuel ih =>
    intro s h
    simp only [Watch.propLoop]
    split
    · have hq : SoundInv ρ {s with qhead := s.qhead + 1} s.clevel := h.frame rfl
      have hp := propLit_sound fuel _ s.trail[s.qhead]! 0 hq
      split
      · rename_i s' f' he
        rw [he] at hp
        have hs : s'.clevel = s.clevel := hp.2.1
        rw [← hs]
        apply ih
        rw [hs]
        exact hp.1
      · rename_i s' c f' he
        rw [he] at hp
        exact ⟨hp.1, hp.2.1, (fun hz _ _ => hp.2.2.1 hz c rfl),
          fun c' hc => by cases hc; exact hp.2.2.2 c rfl⟩
      · rename_i s' f' he
        rw [he] at hp
        exact ⟨hp.1, hp.2.1, (by intro hz c he; cases he), (by intro c he; cases he)⟩
    · exact ⟨h, rfl, (by intro hz c he; cases he), (by intro c he; cases he)⟩

end Lynth.Sat.Proof


namespace Lynth.Sat.Proof

theorem root_head_holds {ρ : Valuation} {s : Watch.WS}
    (hi : StateTrailInv ρ s 0) {cl : Clause} (hc : ClauseHolds ρ cl)
    (htail : cl.tail.all (Watch.litUnsat s) = true) : LitHolds ρ cl.toArray[0]! := by
  cases cl with
  | nil => simp [ClauseHolds] at hc
  | cons l ls =>
    have he : (l :: ls).toArray[0]! = l := by simp
    rw [he]
    obtain ⟨m, hm, ht⟩ := hc
    rcases List.mem_cons.mp hm with he | hm
    · simpa only [he] using ht
    · have hh := List.all_eq_true.mp htail m hm
      exact False.elim (litUnsat_false_at_root hi hh ht)

end Lynth.Sat.Proof
