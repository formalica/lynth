module

import all Lynth.Sat.Proof.WatchTableOperations
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: WatchRelocate. -/

namespace Lynth.Sat.Proof

def relocated (s : Watch.WS) (p : Int) (j k : Nat) : Watch.WS :=
  let key := Watch.widx p
  let w := s.watches[key]![j]!
  let t := Watch.visitWatch.moveWatch s w.cref p k
  let ws := t.watches.modify key (fun wl => (wl.setIfInBounds j wl.back!).pop)
  {t with watches := ws.modify (Watch.widx (-t.clauses[w.cref]!.lits[0]!)) (·.push w)}

private theorem forall_set {α : Type} {a : Array α} {P : α → Prop} (ha : ∀ x ∈ a, P x)
    (i : Nat) (x : α) (hx : P x) : ∀ y ∈ a.setIfInBounds i x, P y := by
  intro y hy
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp hy
  have hj' : j < a.size := by simpa using hj
  rw [Array.getElem_setIfInBounds hj'] at he
  split at he
  · exact he ▸ hx
  · exact ha _ (Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, he⟩)

private theorem forall_setBack_pop {P : Watch.Watcher → Prop} {a : Array Watch.Watcher}
    (ha : ∀ x ∈ a, P x) (j : Nat) :
    ∀ x ∈ (a.setIfInBounds j a.back!).pop, P x := by
  by_cases he : a = #[]
  · simp [he]
  · have hp : 0 < a.size := by
      have hn : a.size ≠ 0 := fun hz => he (Array.size_eq_zero_iff.mp hz)
      omega
    apply array_forall_pop
    apply forall_set ha
    exact ha a.back! (getElem!_mem a (a.size - 1) (by omega))

private theorem relocate_all (ws : Array (Array Watch.Watcher)) (oldKey newKey j : Nat)
    (ho : oldKey < ws.size) (hj : j < ws[oldKey]!.size)
    {P : Watch.Watcher → Prop} (h : ∀ wl ∈ ws, ∀ w ∈ wl, P w) :
    ∀ wl ∈ (ws.modify oldKey (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify newKey
      (·.push ws[oldKey]![j]!), ∀ w ∈ wl, P w := by
  apply array_forall_modify
  · apply array_forall_modify h
    intro wl hwl
    exact forall_setBack_pop (h wl hwl) j
  · intro wl hwl w hw
    rcases Array.mem_push.mp hw with hw | rfl
    · apply array_forall_modify h _ _ ?_ wl hwl w hw
      intro wl hwl; exact forall_setBack_pop (h wl hwl) j
    · exact h _ (getElem!_mem ws oldKey ho) _ (getElem!_mem ws[oldKey]! j hj)

theorem relocated_table {s : Watch.WS} (ht : WatchTable s) (hv : DatabaseValid s)
    {p : Int} (hp : Watch.litSat s p = true) (ho : Watch.widx p < s.watches.size)
    (j k : Nat) (hj : j < s.watches[Watch.widx p]!.size)
    (hk2 : 2 ≤ k)
    (hk : k < s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits.size)
    (hno0 : Watch.litSat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[0]! ≠ true)
    (hnew : Watch.litUnsat s s.clauses[s.watches[Watch.widx p]![j]!.cref]!.lits[k]! ≠ true) :
    WatchTable (relocated s p j k) := by
  let key := Watch.widx p
  let w := s.watches[key]![j]!
  let c := s.clauses[w.cref]!
  let m := Watch.visitWatch.moveWatch s w.cref p k
  have hw : w ∈ s.watches[key]! := getElem!_mem _ _ hj
  have href := ht.refs _ (getElem!_mem s.watches key ho) w hw
  have hc : w.cref < s.clauses.size := href.1
  have h2 : 2 ≤ c.lits.size := href.2
  have hdb := moveWatch_clause_equiv s w.cref p k
  have hmc : w.cref < m.clauses.size := by rw [hdb.1]; exact hc
  have hm2 : 2 ≤ m.clauses[w.cref]!.lits.size := by rw [(hdb.2 w.cref hmc).2]; exact h2
  have hheads := moveWatch_heads s w.cref p k hc hk2 hk
  change m.clauses[w.cref]!.lits[0]! = c.lits[k]! ∧
    m.clauses[w.cref]!.lits[1]! = (if c.lits[0]!.natAbs == p.natAbs then c.lits[1]! else c.lits[0]!) at hheads
  have hpz : p ≠ 0 := by
    intro he; have h := (litSat_iff s p).mp hp; simp [he] at h
  have hv0 := hv.atIndex hc (show 0 < c.lits.size by omega)
  have hv1 := hv.atIndex hc (show 1 < c.lits.size by omega)
  have hvk := hv.atIndex hc hk
  have hn0 : c.lits[0]! ≠ 0 := by
    intro he
    have hp0 : 0 < c.lits[0]!.natAbs := hv0.1
    simpa [he] using hp0
  have hn1 : c.lits[1]! ≠ 0 := by
    intro he
    have hp0 : 0 < c.lits[1]!.natAbs := hv1.1
    simpa [he] using hp0
  have hnk : c.lits[k]! ≠ 0 := by
    intro he
    have hp0 : 0 < c.lits[k]!.natAbs := hvk.1
    simpa [he] using hp0
  have hchoose :
      if c.lits[0]!.natAbs == p.natAbs then key = Watch.widx (-c.lits[0]!)
      else key = Watch.widx (-c.lits[1]!) := by
    split
    · rename_i ha
      have hab : c.lits[0]!.natAbs = p.natAbs := by simpa using ha
      rcases Int.natAbs_eq_natAbs_iff.mp hab with he | he
      · exact False.elim (hno0 (by change Watch.litSat s c.lits[0]! = true; rw [he]; exact hp))
      · simp only [he, Int.neg_neg]; rfl
    · rename_i ha
      rcases ht.heads ho hw with hh | hh
      · have he : p = -c.lits[0]! := widx_injective hpz (by simpa using hn0) hh
        have hab : c.lits[0]!.natAbs = p.natAbs := by rw [he, Int.natAbs_neg]
        exact False.elim (ha (by simpa using hab))
      · exact hh
  let newKey := Watch.widx (-c.lits[k]!)
  have hreloc : relocated s p j k =
      {m with watches := (s.watches.modify key (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify newKey (·.push w)} := by
    change {m with watches := (s.watches.modify key (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify (Watch.widx (-m.clauses[w.cref]!.lits[0]!)) (·.push w)} = _
    rw [hheads.1]
  have hn : newKey < s.watches.size := by
    rw [ht.size]
    exact widx_lt (by simpa using hvk.1) (by simpa using hvk.2)
  have hne : key ≠ newKey := by
    intro he
    have hlit : p = -c.lits[k]! := widx_injective hpz (by simpa using hnk) he
    have hf : Watch.litUnsat s c.lits[k]! = true := by
      rw [litUnsat_eq_neg_sat, ← hlit]; exact hp
    exact hnew hf
  have hpair : ∀ q, PairCount m.clauses[w.cref]! q + (if q = key then 1 else 0) =
      PairCount c q + (if q = newKey then 1 else 0) := by
    intro q
    unfold PairCount
    simp only [hm2, h2, ↓reduceIte, hheads.1, hheads.2]
    split at hchoose
    · rename_i ha
      rw [ite_eq_left ha]
      rw [hchoose]
      change ((if q = newKey then 1 else 0) + (if q = Watch.widx (-c.lits[1]!) then 1 else 0)) +
        (if q = Watch.widx (-c.lits[0]!) then 1 else 0) = _
      omega
    · rename_i ha
      rw [ite_eq_right ha]
      rw [hchoose]
      change ((if q = newKey then 1 else 0) + (if q = Watch.widx (-c.lits[0]!) then 1 else 0)) +
        (if q = Watch.widx (-c.lits[1]!) then 1 else 0) = _
      omega
  have hexp : ∀ q r, ExpectedCount m.clauses q r + (if q = key ∧ w.cref = r then 1 else 0) =
      ExpectedCount s.clauses q r + (if q = newKey ∧ w.cref = r then 1 else 0) := by
    intro q r
    by_cases he : w.cref = r
    · subst r
      simpa only [ExpectedCount, hmc, hc, ↓reduceIte, and_true] using hpair q
    · have hcl : r < m.clauses.size ↔ r < s.clauses.size := by rw [hdb.1]
      by_cases hr : r < s.clauses.size
      · have hr' := hcl.mpr hr
        simp only [ExpectedCount, hr, hr', ↓reduceIte, he, and_false, Nat.add_zero]
        change PairCount (s.clauses.modify w.cref _)[r]! q = PairCount s.clauses[r]! q
        rw [getElem!_modify _ _ _ _ hr, ite_eq_right he]
      · simp only [ExpectedCount, hr, show ¬ r < m.clauses.size from fun hh => hr (hcl.mp hh),
          ↓reduceIte, he, and_false, Nat.add_zero]
  have hall : ∀ wl ∈ (relocated s p j k).watches, ∀ x ∈ wl,
      x.cref < m.clauses.size ∧ 2 ≤ m.clauses[x.cref]!.lits.size ∧
        x.blocker ∈ m.clauses[x.cref]!.lits.toList := by
    rw [hreloc]
    change ∀ wl ∈ (s.watches.modify key (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify
      newKey (·.push w), ∀ x ∈ wl, _
    apply relocate_all s.watches key newKey j ho hj (P := fun x =>
      x.cref < m.clauses.size ∧ 2 ≤ m.clauses[x.cref]!.lits.size ∧ x.blocker ∈ m.clauses[x.cref]!.lits.toList)
    intro wl hwl x hx
    have hr := ht.refs wl hwl x hx
    have hr' : x.cref < m.clauses.size := by rw [hdb.1]; exact hr.1
    refine ⟨hr', by rw [(hdb.2 x.cref hr').2]; exact hr.2, ?_⟩
    apply ((hdb.2 x.cref hr').1 _).mpr
    obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp hwl
    have hblock := ht.blockers i hi x (by rw [getElem!_pos s.watches i hi]; simpa only [hei] using hx)
    exact hblock
  rw [hreloc]
  rw [hreloc] at hall
  refine ⟨by simp only [Array.size_modify]; exact ht.size, ?_, ?_, ?_⟩
  · intro wl hwl x hx
    have hh := hall wl hwl x hx
    exact ⟨hh.1, hh.2.1⟩
  · intro q hq r
    have hq' : q < s.watches.size := by simpa [relocated, Watch.visitWatch.moveWatch] using hq
    have hwc := watchCount_relocate s.watches key newKey j ho hn hne hj r q hq'
    have hec := hexp q r
    rw [ht.counts q hq' r] at hwc
    change watchCount ((s.watches.modify key (fun wl => (wl.setIfInBounds j wl.back!).pop)).modify newKey (·.push w)) q r =
      ExpectedCount m.clauses q r
    dsimp only [w] at hec ⊢
    omega
  · intro q hq x hx
    exact (hall _ (getElem!_mem _ _ hq) x (by simpa using hx)).2.2

end Lynth.Sat.Proof
