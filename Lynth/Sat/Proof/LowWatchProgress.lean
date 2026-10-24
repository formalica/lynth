module

import all Lynth.Sat.Proof.OperationalFrame
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: LowWatchProgress. -/

namespace Lynth.Sat.Proof

theorem sat_false_absurd {s : Watch.WS} {l : Lit}
    (ht : Watch.litSat s l = true) (hf : Watch.litUnsat s l = true) : False := by
  rw [litUnsat_eq_neg_sat, litSat_neg_exclusive ht] at hf
  cases hf

def WatchLow (s : Watch.WS) : Prop :=
  ∀ cref, cref < s.clauses.size → 2 ≤ s.clauses[cref]!.lits.size → ∀ i, i < 2 → i < s.clauses[cref]!.lits.size →
    Watch.litUnsat s s.clauses[cref]!.lits[i]! = true →
    Watch.levelOf s s.clauses[cref]!.lits[i]!.natAbs < s.clevel →
      ∃ x ∈ s.clauses[cref]!.lits.toList, Watch.litSat s x = true ∧
        Watch.levelOf s x.natAbs ≤ Watch.levelOf s s.clauses[cref]!.lits[i]!.natAbs

theorem below_current_processed {s : Watch.WS} (hs : StateShape s s.clevel)
    (hm : TrailMetadata s) (hq : QueueCurrent s) {l : Lit}
    (hf : Watch.litUnsat s l = true) (hl : Watch.levelOf s l.natAbs < s.clevel) :
    s.tpos[l.natAbs - 1]! < s.qhead := by
  have hsat : Watch.litSat s (-l) = true := by rwa [← litUnsat_eq_neg_sat]
  obtain ⟨i, hi, _, hp, hv⟩ := hm.position hs hsat
  simp only [Int.natAbs_neg] at hp hv
  rw [hp]
  by_cases hic : i < s.qhead
  · exact hic
  · have hh := hq.2 i (by omega) hi
    rw [hv, hh] at hl
    omega

theorem WatchSafe.toAt {s : Watch.WS} (h : WatchSafe s) (p : Int) (j : Nat) : WatchSafeAt s p j := by
  intro key hk i hi _ l he hf hp
  exact h key hk _ (getElem!_mem _ _ hi) l he hf hp

theorem WatchSafeAt.toSafe {s : Watch.WS} {p : Int} {j : Nat} (h : WatchSafeAt s p j)
    (hj : s.watches[Watch.widx p]!.size ≤ j) : WatchSafe s := by
  intro key hk w hw l he hf hp
  obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp hw
  have hr : key ≠ Watch.widx p ∨ i < j := by
    by_cases hh : key = Watch.widx p
    · right; rw [hh] at hi; omega
    · exact Or.inl hh
  have hh := h key hk i hi hr l he hf hp
  rw [getElem!_pos s.watches[key]! i hi, hei] at hh
  exact hh

theorem WatchSafeAt.low {s : Watch.WS} (h : WatchSafeAt s p j)
    (hs : StateShape s s.clevel) (hm : TrailMetadata s) (hq : QueueCurrent s)
    (ht : WatchTable s) (hv : DatabaseValid s)
    (hp : Watch.litSat s p = true) (hpLevel : Watch.levelOf s p.natAbs = s.clevel) : WatchLow s := by
  intro cref hc h2 i hi2 hi hf hl
  let l := s.clauses[cref]!.lits[i]!
  let key := Watch.widx (-l)
  have hvl := hv.atIndex hc hi
  have hk : key < s.watches.size := by
    rw [ht.size]
    exact widx_lt (by simpa using hvl.1) (by simpa using hvl.2)
  obtain ⟨w, hw, hwc⟩ := ht.cover hc h2 i hi2 hk
  obtain ⟨q, hq', hqw⟩ := Array.mem_iff_getElem.mp hw
  have hpos := below_current_processed hs hm hq hf hl
  have hne : key ≠ Watch.widx p := by
    intro he
    have hlz : -l ≠ 0 := by
      intro he
      have h0 : l.natAbs = 0 := by rw [← Int.natAbs_neg l, he]; rfl
      have hp0 : 0 < l.natAbs := hvl.1
      omega
    have hpz : p ≠ 0 := by
      intro he; have hh := (litSat_iff s p).mp hp; simp [he] at hh
    have hlp := widx_injective hlz hpz he
    have habs : l.natAbs = p.natAbs := by simpa using congrArg Int.natAbs hlp
    change Watch.levelOf s l.natAbs < s.clevel at hl
    rw [habs, hpLevel] at hl
    omega
  have hh := h key hk q hq' (Or.inl hne) l rfl hf hpos
  rw [getElem!_pos s.watches[key]! q hq', hqw, hwc] at hh
  exact hh

theorem WatchSafeAt.enq {s t : Watch.WS} {cap level : Nat}
    (h : WatchSafeAt s p j) (hs : StateShape s cap) (hm : TrailMetadata s)
    (hq : s.qhead ≤ s.trail.size) {l : Lit} {r : Option Nat}
    (he : Watch.enqLit s l r level = (t, true)) : WatchSafeAt t p j := by
  have hf := enqLit_frame s l r level
  rw [he] at hf
  dsimp only at hf
  intro key hk i hi hprefix x hx hfalse hpos
  have hk' : key < s.watches.size := by simpa only [hf.2.2.2] using hk
  have hi' : i < s.watches[key]!.size := by simpa only [hf.2.2.2] using hi
  have hpre := enqLit_processed_false hs hm hq he hfalse hpos
  obtain ⟨y, hy, hys, hyl⟩ := h key hk' i hi' hprefix x hx hpre.1 hpre.2.1
  have hys' := enqLit_old_sat hs hm he hys
  refine ⟨y, ?_, hys'.1, ?_⟩
  · simpa only [hf.1, hf.2.2.2] using hy
  · rw [hys'.2, hpre.2.2]; exact hyl

theorem BasicInv.false_heads_current {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hlow : WatchLow s) {cref : Nat} (hc : cref < s.clauses.size)
    (hf : ∀ l ∈ s.clauses[cref]!.lits.toList, Watch.litUnsat s l = true) :
    2 ≤ s.clauses[cref]!.lits.size ∧ ∀ i, i < 2 →
      Watch.levelOf s s.clauses[cref]!.lits[i]!.natAbs = s.clevel := by
  have h2 : 2 ≤ s.clauses[cref]!.lits.size := by
    have hn := h.nonempty cref hc
    by_cases he : s.clauses[cref]!.lits.size = 1
    · have hu := (h.units cref hc he).1
      have hf0 := hf _ (by simpa using getElem!_mem s.clauses[cref]!.lits 0 (by omega))
      exact False.elim (sat_false_absurd hu hf0)
    · omega
  refine ⟨h2, ?_⟩
  intro i hi
  have hib : i < s.clauses[cref]!.lits.size := by omega
  have hfi := hf _ (by simpa using getElem!_mem s.clauses[cref]!.lits i hib)
  have hub := h.metadata.false_level_bound h.shape hfi
  by_cases hlt : Watch.levelOf s s.clauses[cref]!.lits[i]!.natAbs < s.clevel
  · obtain ⟨x, hx, hxs, _⟩ := hlow cref hc h2 i hi hib hfi hlt
    exact False.elim (sat_false_absurd hxs (hf x hx))
  · omega

theorem BasicInv.unique_fresh {cnf : CNF} {s : Watch.WS} (h : BasicInv cnf s)
    (hlow : WatchLow s) {cl : Clause} (hf : ∀ l ∈ cl, Watch.litUnsat s l = true)
    (hc : (cl.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length = 1)
    (i : Nat) (hi : i < s.clauses.size) :
    ¬ (∀ l, l ∈ cl ↔ l ∈ s.clauses[i]!.lits.toList) := by
  intro he
  have hfdb : ∀ l ∈ s.clauses[i]!.lits.toList, Watch.litUnsat s l = true := by
    intro l hl; exact hf l ((he l).mpr hl)
  obtain ⟨hlen, hlev⟩ := h.false_heads_current hlow hi hfdb
  let a := s.clauses[i]!.lits
  have ha2 : 2 ≤ a.size := hlen
  have h0 : a[0]! ∈ cl.filter (fun l => Watch.levelOf s (varOf l) == s.clevel) := by
    apply List.mem_filter.mpr
    exact ⟨(he _).mpr (by simpa using getElem!_mem a 0 (by omega)), by simpa [varOf] using hlev 0 (by decide)⟩
  have h1 : a[1]! ∈ cl.filter (fun l => Watch.levelOf s (varOf l) == s.clevel) := by
    apply List.mem_filter.mpr
    exact ⟨(he _).mpr (by simpa using getElem!_mem a 1 (by omega)), by simpa [varOf] using hlev 1 (by decide)⟩
  have hab : a[0]! = a[1]! :=
    (singleton_array_mem (xs := (cl.filter fun l => Watch.levelOf s (varOf l) == s.clevel).toArray) (by simpa using hc) (by simpa using h0)).trans
      (singleton_array_mem (xs := (cl.filter fun l => Watch.levelOf s (varOf l) == s.clevel).toArray) (by simpa using hc) (by simpa using h1)).symm
  have heidx : (0 : Nat) = 1 := (List.Nodup.getElem_inj (h.nodup i hi)).mp (by
    change a.toList[0]'(by simpa using (show 0 < a.size by omega)) = a.toList[1]'(by simpa using (show 1 < a.size by omega))
    rw [Array.getElem_toList, Array.getElem_toList]
    simpa only [getElem!_pos a 0 (by omega), getElem!_pos a 1 (by omega)] using hab)
  omega

end Lynth.Sat.Proof
