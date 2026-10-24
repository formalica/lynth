module

import all Lynth.Sat.Proof.BackjumpProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: WatchProgressBase. -/

namespace Lynth.Sat.Proof

theorem widx_lt {l : Lit} {n : Nat} (hp : 0 < l.natAbs) (hb : l.natAbs ≤ n) : Watch.widx l < 2*n := by
  unfold Watch.widx
  split <;> omega

private theorem widx_neg_ne {l : Lit} (h : l ≠ 0) : Watch.widx (-l) ≠ Watch.widx l := by
  have hsign : @LT.lt Int _ 0 l ∨ @LT.lt Int _ l 0 := by
    change @Ne Int l 0 at h
    omega
  rcases hsign with hp | hn
  · have hnn : ¬ @LT.lt Int _ l 0 := by omega
    simp only [Watch.widx, Int.natAbs_neg, Int.neg_pos, ite_eq_left hp, ite_eq_right hnn]
    omega
  · have hnn : ¬ @LT.lt Int _ 0 l := by omega
    simp only [Watch.widx, Int.natAbs_neg, Int.neg_pos, ite_eq_left hn, ite_eq_right hnn]
    omega

theorem widx_injective {l m : Lit} (hl : l ≠ 0) (hm : m ≠ 0)
    (he : Watch.widx l = Watch.widx m) : l = m := by
  have hlp : 0 < l.natAbs := by
    have hh : l.natAbs ≠ 0 := fun hz => hl (Int.natAbs_eq_zero.mp hz)
    omega
  have hmp : 0 < m.natAbs := by
    have hh : m.natAbs ≠ 0 := fun hz => hm (Int.natAbs_eq_zero.mp hz)
    omega
  have heOrig := he
  unfold Watch.widx at he
  split at he <;> split at he <;>
    (first | omega | skip)
  all_goals
    have habs : l.natAbs = m.natAbs := by omega
    rcases Int.natAbs_eq_natAbs_iff.mp habs with hh | hh
    · exact hh
    · subst l
      exact False.elim (widx_neg_ne hm heOrig)

def cnt {α : Type} (p : α → Bool) (a : Array α) := a.toList.countP p

private theorem cnt_push {α : Type} (p : α → Bool) (a : Array α) (x : α) :
    cnt p (a.push x) = cnt p a + if p x then 1 else 0 := by
  simp [cnt, List.countP_append]

private theorem cnt_set {α : Type} [Inhabited α] (p : α → Bool) (a : Array α)
    (j : Nat) (x : α) (hj : j < a.size) :
    cnt p (a.setIfInBounds j x) + (if p a[j]! then 1 else 0) = cnt p a + if p x then 1 else 0 := by
  have hh := List.countP_set (p := p) (a := x) (l := a.toList) (i := j) (by simpa using hj)
  have he : a.toList[j]'(by simpa using hj) = a[j]! := by
    rw [Array.getElem_toList]
    exact (getElem!_pos a j hj).symm
  rw [he] at hh
  have hle : (if p a[j]! then 1 else 0) ≤ cnt p a := by
    split
    · rename_i hp
      exact List.one_le_countP_iff.mpr ⟨a[j]!, by simpa using getElem!_mem a j hj, hp⟩
    · omega
  simp only [cnt, Array.toList_setIfInBounds]
  change (List.countP p (a.toList.set j x)) + (if p a[j]! then 1 else 0) = List.countP p a.toList + if p x then 1 else 0
  rw [hh]
  dsimp only [cnt] at hle
  omega

private theorem cnt_pop {α : Type} [Inhabited α] (p : α → Bool) (a : Array α)
    (he : a ≠ #[]) : cnt p a.pop + (if p a.back! then 1 else 0) = cnt p a := by
  obtain ⟨b, x, rfl⟩ := Array.exists_push_of_ne_empty he
  simp only [Array.pop_push, Array.back!_push, cnt_push]

private theorem back_setBack {α : Type} [Inhabited α] (a : Array α) (j : Nat)
    (he : a ≠ #[]) : (a.setIfInBounds j a.back!).back! = a.back! := by
  have hp : 0 < a.size := by
    by_cases hz : a.size = 0
    · exact False.elim (he (Array.size_eq_zero_iff.mp hz))
    · omega
  unfold Array.back!
  rw [Array.size_setIfInBounds, getElem!_setIfInBounds _ _ _ _ (by omega)]
  split <;> rfl

private theorem cnt_setBack_pop {α : Type} [Inhabited α] (p : α → Bool) (a : Array α)
    (j : Nat) (hj : j < a.size) :
    cnt p (a.setIfInBounds j a.back!).pop + (if p a[j]! then 1 else 0) = cnt p a := by
  have he : a ≠ #[] := by intro he; simp [he] at hj
  have he' : a.setIfInBounds j a.back! ≠ #[] := by
    intro hx
    have hh := congrArg Array.size hx
    simp only [Array.size_setIfInBounds, Array.size_empty] at hh
    omega
  have hs := cnt_set p a j a.back! hj
  have hp := cnt_pop p (a.setIfInBounds j a.back!) he'
  rw [back_setBack a j he] at hp
  omega

def watchCount (watches : Array (Array Watch.Watcher)) (key cref : Nat) : Nat :=
  cnt (fun w => w.cref == cref) watches[key]!

theorem watchCount_relocate (watches : Array (Array Watch.Watcher)) (oldKey newKey j : Nat)
    (ho : oldKey < watches.size) (hn : newKey < watches.size) (hne : oldKey ≠ newKey)
    (hj : j < watches[oldKey]!.size) (cref : Nat) :
    let w := watches[oldKey]![j]!
    let ws := watches.modify oldKey (fun wl => (wl.setIfInBounds j wl.back!).pop)
    let ws := ws.modify newKey (·.push w)
    ∀ key, key < watches.size →
      watchCount ws key cref + (if key = oldKey ∧ w.cref = cref then 1 else 0) =
        watchCount watches key cref + (if key = newKey ∧ w.cref = cref then 1 else 0) := by
  dsimp only
  intro key hk
  unfold watchCount
  rw [getElem!_modify _ _ _ _ (by simpa using hk)]
  by_cases hko : key = oldKey
  · subst key
    simp only [show newKey ≠ oldKey from Ne.symm hne, ↓reduceIte,
      getElem!_modify _ _ _ _ ho, and_true, true_and]
    have hh := cnt_setBack_pop (fun w : Watch.Watcher => w.cref == cref) watches[oldKey]! j hj
    simpa only [beq_iff_eq, hne, false_and, ↓reduceIte, Nat.add_zero] using hh
  · by_cases hkn : key = newKey
    · subst key
      simp only [getElem!_modify _ _ _ _ hn, hne, ↓reduceIte, hko, false_and,
        cnt_push, true_and, beq_iff_eq, Nat.add_zero]
    · simp only [getElem!_modify _ _ _ _ hk, Ne.symm hko, Ne.symm hkn,
        ↓reduceIte, hko, hkn, false_and, Nat.add_zero]

end Lynth.Sat.Proof
