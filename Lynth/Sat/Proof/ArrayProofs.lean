module

import all Lynth.Sat.Proof.TrailSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: ArrayProofs. -/

namespace Lynth.Sat.Proof

private theorem mem_swapIfInBounds_sub {α : Type} {xs : Array α} {i j : Nat}
    {x : α} (h : x ∈ xs.swapIfInBounds i j) : x ∈ xs := by
  obtain ⟨k, hk, hx⟩ := Array.mem_iff_getElem.mp h
  rw [Array.getElem_swapIfInBounds hk] at hx
  split at hx
  · rename_i hc
    exact Array.mem_iff_getElem.mpr ⟨j, hc.2, hx⟩
  · split at hx
    · rename_i hc
      exact Array.mem_iff_getElem.mpr ⟨i, hc.2, hx⟩
    · exact Array.mem_iff_getElem.mpr ⟨k, by simpa using hk, hx⟩

private theorem swapIfInBounds_involutive {α : Type} (xs : Array α) (i j : Nat) :
    (xs.swapIfInBounds i j).swapIfInBounds i j = xs := by
  unfold Array.swapIfInBounds
  split
  · rename_i hi
    split
    · rename_i hj
      simp only [Array.size_swap, hi, hj, ↓reduceDIte]
      exact Array.swap_swap hi hj
    · simp_all
  · simp_all

theorem mem_swapLits (xs : Array Int) (i j : Nat) (l : Int) :
    l ∈ (Watch.swapLits xs i j).toList ↔ l ∈ xs.toList := by
  change l ∈ (xs.swapIfInBounds i j).toList ↔ l ∈ xs.toList
  constructor
  · intro h
    have ha : l ∈ xs.swapIfInBounds i j := by simpa using h
    have hb := mem_swapIfInBounds_sub ha
    simpa using hb
  · intro h
    have ha : l ∈ xs := by simpa using h
    have hh : l ∈ (xs.swapIfInBounds i j).swapIfInBounds i j := by
      rwa [swapIfInBounds_involutive]
    have hb := mem_swapIfInBounds_sub hh
    simpa using hb

theorem array_forall_modify {α : Type} {xs : Array α} {P : α → Prop}
    (h : ∀ x ∈ xs, P x) (i : Nat) (f : α → α)
    (hf : ∀ x ∈ xs, P (f x)) : ∀ x ∈ xs.modify i f, P x := by
  intro x hx
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp hx
  rw [Array.getElem_modify hj] at he
  have hb : j < xs.size := by simpa using hj
  split at he
  · rw [← he]
    exact hf _ (Array.mem_iff_getElem.mpr ⟨j, hb, rfl⟩)
  · rw [← he]
    exact h _ (Array.mem_iff_getElem.mpr ⟨j, hb, rfl⟩)

theorem array_forall_pop {α : Type} {xs : Array α} {P : α → Prop}
    (h : ∀ x ∈ xs, P x) : ∀ x ∈ xs.pop, P x := by
  intro x hx
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hx
  rw [Array.getElem_pop] at he
  have hb : i < xs.size := by have hs := Array.size_pop (xs := xs); omega
  exact h _ (Array.mem_iff_getElem.mpr ⟨i, hb, he⟩)

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem getElem!_modify {α : Type} [Inhabited α] (xs : Array α) (f : α → α)
    (i j : Nat) (hj : j < xs.size) :
    (xs.modify i f)[j]! = if i = j then f xs[j]! else xs[j]! := by
  simp only [getElem!_pos (xs.modify i f) j (by simpa using hj),
    Array.getElem_modify, getElem!_pos xs j hj]

end Lynth.Sat.Proof

namespace Lynth.Sat.Proof

theorem getElem!_mem {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (hi : i < xs.size) :
    xs[i]! ∈ xs := Array.mem_iff_getElem.mpr ⟨i, hi, (getElem!_pos xs i hi).symm⟩

end Lynth.Sat.Proof
