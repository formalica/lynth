module

import all Lynth.Sat.Proof.InitSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: PrepareSound. -/

namespace Lynth.Sat.Proof

private abbrev PrepState :=
  Option (Option (Clause × Nat)) × Option Int × Array Int × Nat × Nat

private def prepStep (s : Watch.WS) (l : Lit) (st : PrepState) : Id (ForInStep PrepState) :=
  let asrt := st.2.1
  let rest := st.2.2.1
  let back := st.2.2.2.1
  let second := st.2.2.2.2
  if !Watch.litUnsat s l then
    pure (.done (some none, asrt, rest, back, second))
  else
    let level := Watch.levelOf s (varOf l)
    if level == s.clevel then
      if asrt.isSome then pure (.done (some none, asrt, rest, back, second))
      else pure (.yield (none, some l, rest, back, second))
    else if s.clevel ≤ level then
      pure (.done (some none, asrt, rest, back, second))
    else if back < level then
      pure (.yield (none, asrt, rest.push l, level, rest.size))
    else pure (.yield (none, asrt, rest.push l, back, second))

private def prepFinish (st : PrepState) : Option (Clause × Nat) :=
  match st.1 with
  | some r => r
  | none => match st.2.1 with
    | none => none
    | some l => some (l :: (Watch.swapLits st.2.2.1 0 st.2.2.2.2).toList, st.2.2.2.1)

set_option backward.isDefEq.respectTransparency false in
private theorem prepareLearnt_eq (s : Watch.WS) (cl : Clause) :
    Watch.prepareLearnt s cl =
      prepFinish ((forIn cl (none, none, #[], 0, 0) (prepStep s) : Id PrepState).run) := by
  unfold Watch.prepareLearnt prepFinish prepStep
  dsimp only
  generalize (forIn cl (none, none, #[], 0, 0) _ : Id PrepState) = st
  rcases st with ⟨ret, asrt, rest, back, second⟩
  cases ret <;> cases asrt <;> rfl

private def prepPool (asrt : Option Int) (rest : Array Int) : Clause :=
  asrt.toList ++ rest.toList

private theorem prep_loop_mem (s : Watch.WS) (xs : Clause) :
    ∀ (asrt : Option Int) (rest : Array Int) (back second : Nat) (out : Clause × Nat),
      prepFinish ((forIn xs (none, asrt, rest, back, second) (prepStep s) : Id PrepState).run)
        = some out →
      ∀ l, l ∈ out.1 ↔ l ∈ prepPool asrt rest ∨ l ∈ xs := by
  induction xs with
  | nil =>
    intro asrt rest back second out ho l
    simp only [List.forIn_nil] at ho
    cases asrt with
    | none => simp [prepFinish] at ho
    | some a =>
      have he : (a :: (Watch.swapLits rest 0 second).toList, back) = out :=
        Option.some.inj ho
      rw [← he]
      simp only [List.mem_cons, mem_swapLits]
      simp [prepPool]
  | cons a xs ih =>
    intro asrt rest back second out ho l
    simp only [List.forIn_cons, prepStep] at ho
    split at ho
    · simp [prepFinish] at ho
    · split at ho
      · split at ho
        · simp [prepFinish] at ho
        · have ha : asrt = none := by
            rename_i hn
            simpa using hn
          subst asrt
          have hh := ih (some a) rest back second out ho l
          simpa [prepPool, List.mem_cons, or_assoc, or_comm, or_left_comm] using hh
      · split at ho
        · simp [prepFinish] at ho
        · split at ho
          · have hh := ih asrt (rest.push a) (Watch.levelOf s (varOf a)) rest.size out ho l
            simpa [prepPool, List.mem_cons, or_assoc, or_comm, or_left_comm] using hh
          · have hh := ih asrt (rest.push a) back second out ho l
            simpa [prepPool, List.mem_cons, or_assoc, or_comm, or_left_comm] using hh

private theorem prep_loop_length (s : Watch.WS) (xs : Clause) :
    ∀ (asrt : Option Int) (rest : Array Int) (back second : Nat) (out : Clause × Nat),
      prepFinish ((forIn xs (none, asrt, rest, back, second) (prepStep s) : Id PrepState).run)
        = some out → out.1.length = (prepPool asrt rest).length + xs.length := by
  induction xs with
  | nil =>
    intro asrt rest back second out ho
    simp only [List.forIn_nil] at ho
    cases asrt with
    | none => simp [prepFinish] at ho
    | some a =>
      have he : (a :: (Watch.swapLits rest 0 second).toList, back) = out := Option.some.inj ho
      rw [← he]
      simp [prepPool, Watch.swapLits]
  | cons a xs ih =>
    intro asrt rest back second out ho
    simp only [List.forIn_cons, prepStep] at ho
    split at ho
    · simp [prepFinish] at ho
    · split at ho
      · split at ho
        · simp [prepFinish] at ho
        · have ha : asrt = none := by
            rename_i hn
            simpa using hn
          subst asrt
          have hh := ih (some a) rest back second out ho
          simpa [prepPool, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
      · split at ho
        · simp [prepFinish] at ho
        · split at ho
          · have hh := ih asrt (rest.push a) (Watch.levelOf s (varOf a)) rest.size out ho
            simpa [prepPool, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          · have hh := ih asrt (rest.push a) back second out ho
            simpa [prepPool, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem prepareLearnt_length {s : Watch.WS} {cl out : Clause} {back : Nat}
    (h : Watch.prepareLearnt s cl = some (out, back)) : out.length = cl.length := by
  rw [prepareLearnt_eq] at h
  simpa [prepPool] using prep_loop_length s cl none #[] 0 0 (out, back) h

/-- Successful preparation only permutes the learned clause. -/
theorem prepareLearnt_mem {s : Watch.WS} {cl out : Clause} {back : Nat}
    (h : Watch.prepareLearnt s cl = some (out, back)) (l : Lit) :
    l ∈ out ↔ l ∈ cl := by
  rw [prepareLearnt_eq] at h
  simpa [prepPool] using prep_loop_mem s cl none #[] 0 0 (out, back) h l

theorem prepareLearnt_holds {ρ : Valuation} {s : Watch.WS} {cl out : Clause} {back : Nat}
    (h : Watch.prepareLearnt s cl = some (out, back)) (hc : ClauseHolds ρ cl) :
    ClauseHolds ρ out := by
  obtain ⟨l, hl, ht⟩ := hc
  exact ⟨l, (prepareLearnt_mem h l).mpr hl, ht⟩

theorem prepareLearnt_nodup {s : Watch.WS} {cl out : Clause} {back : Nat}
    (h : Watch.prepareLearnt s cl = some (out, back)) (hn : cl.Nodup) : out.Nodup :=
  nodup_of_mem_length hn (prepareLearnt_mem h) (prepareLearnt_length h)

structure PreparedInfo (s : Watch.WS) (out : Clause) (back : Nat) : Prop where
  nonempty : out ≠ []
  headLevel : Watch.levelOf s (varOf out.toArray[0]!) = s.clevel
  tailLevel : ∀ l ∈ out.tail, Watch.levelOf s (varOf l) ≤ back
  backBound : back < s.clevel
  emptyBack : out.tail = [] → back = 0
  secondLevel : out.tail ≠ [] → Watch.levelOf s (varOf out.tail.toArray[0]!) = back

private structure PrepRest (s : Watch.WS) (rest : Array Int) (back second : Nat) : Prop where
  levels : ∀ l ∈ rest.toList, Watch.levelOf s (varOf l) < s.clevel ∧ Watch.levelOf s (varOf l) ≤ back
  backBound : back < s.clevel
  empty : rest.size = 0 → back = 0 ∧ second = 0
  pick : rest.size = 0 ∨ (second < rest.size ∧ Watch.levelOf s (varOf rest[second]!) = back)

private theorem swapLits_first (a : Array Int) (j : Nat) (h0 : 0 < a.size) (hj : j < a.size) :
    (Watch.swapLits a 0 j)[0]! = a[j]! := by
  rw [getElem!_pos _ 0 (by simpa [Watch.swapLits] using h0)]
  change (a.swapIfInBounds 0 j)[0]'(by simpa using h0) = a[j]!
  rw [Array.getElem_swapIfInBounds_left hj]
  exact (getElem!_pos a j hj).symm

private theorem PrepRest.push {s : Watch.WS} {rest : Array Int} {back second : Nat}
    (h : PrepRest s rest back second) (a : Lit) (ha : Watch.levelOf s (varOf a) < s.clevel) :
    PrepRest s (rest.push a)
      (if back < Watch.levelOf s (varOf a) then Watch.levelOf s (varOf a) else back)
      (if back < Watch.levelOf s (varOf a) then rest.size else second) := by
  by_cases hb : back < Watch.levelOf s (varOf a)
  · simp only [ite_eq_left hb]
    refine ⟨?_, ha, by simp, Or.inr ⟨by simp, by rw [getElem!_push_last]⟩⟩
    intro l hl
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · have hh := h.levels l hl
      exact ⟨hh.1, by omega⟩
    · exact ⟨ha, Nat.le_refl _⟩
  · simp only [ite_eq_right hb]
    refine ⟨?_, h.backBound, by simp, Or.inr ?_⟩
    · intro l hl
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact h.levels l hl
      · exact ⟨ha, by omega⟩
    · rcases h.pick with he | ⟨hi, hl⟩
      · have hh := h.empty he
        rw [hh.2]
        refine ⟨by simp, ?_⟩
        have hasz : rest.size = 0 := he
        have hidx : 0 = rest.size := he.symm
        rw [hidx, getElem!_push_last]
        omega
      · refine ⟨by simp; omega, ?_⟩
        rw [getElem!_push_old _ _ _ hi]
        exact hl

private theorem prep_loop_total (s : Watch.WS) (xs : Clause) :
    ∀ (asrt : Option Int) (rest : Array Int) (back second : Nat),
      PrepRest s rest back second →
      (∀ l, asrt = some l → Watch.levelOf s (varOf l) = s.clevel) →
      (∀ l ∈ xs, Watch.litUnsat s l = true) →
      (∀ l ∈ xs, Watch.levelOf s (varOf l) ≤ s.clevel) →
      (xs.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length + asrt.toList.length = 1 →
      ∃ out blvl, prepFinish ((forIn xs (none, asrt, rest, back, second) (prepStep s) : Id PrepState).run)
        = some (out, blvl) ∧ PreparedInfo s out blvl := by
  induction xs with
  | nil =>
    intro asrt rest back second hg hasrt hf hl hc
    cases asrt with
    | none => simp at hc
    | some a =>
      refine ⟨a :: (Watch.swapLits rest 0 second).toList, back, rfl, ?_⟩
      refine ⟨by simp, by simpa using hasrt a rfl, ?_, hg.backBound, ?_, ?_⟩
      · intro l hl'
        exact (hg.levels l ((mem_swapLits rest 0 second l).mp hl')).2
      · intro he
        have hlen := congrArg List.length he
        have hz : rest.size = 0 := by simpa [Watch.swapLits] using hlen
        exact (hg.empty hz).1
      · intro he
        have hz : rest.size ≠ 0 := by
          intro hz
          have hempty : rest = #[] := Array.size_eq_zero_iff.mp hz
          simp [hempty, Watch.swapLits, Array.swapIfInBounds] at he
        obtain ⟨hsecond, hlev⟩ : second < rest.size ∧ Watch.levelOf s (varOf rest[second]!) = back :=
          hg.pick.resolve_left hz
        change Watch.levelOf s (varOf ((Watch.swapLits rest 0 second).toList.toArray)[0]!) = back
        simpa only [Array.toArray_toList, swapLits_first rest second (by omega) hsecond] using hlev
  | cons a xs ih =>
    intro asrt rest back second hg hasrt hf hl hc
    have ha := hf a (by simp)
    have hla := hl a (by simp)
    have hf' : ∀ l ∈ xs, Watch.litUnsat s l = true := fun l hh => hf l (by simp [hh])
    have hl' : ∀ l ∈ xs, Watch.levelOf s (varOf l) ≤ s.clevel := fun l hh => hl l (by simp [hh])
    by_cases hcur : Watch.levelOf s (varOf a) = s.clevel
    · have hcb : (Watch.levelOf s (varOf a) == s.clevel) = true := by simpa using hcur
      have hasn : asrt = none := by
        cases asrt with
        | none => rfl
        | some b => simp [hcur] at hc
      subst asrt
      have hc' : (xs.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length + (some a).toList.length = 1 := by
        simpa [hcur] using hc
      obtain ⟨out, blvl, hout, ho⟩ := ih (some a) rest back second hg
        (by intro l he; cases he; exact hcur) hf' hl' hc'
      refine ⟨out, blvl, ?_, ho⟩
      simpa only [List.forIn_cons, prepStep, ha, pure_bind, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hcb, Option.isSome_none] using hout
    · have hcb : (Watch.levelOf s (varOf a) == s.clevel) = false := by simpa using hcur
      have hab : Watch.levelOf s (varOf a) < s.clevel := by omega
      have hbad : ¬s.clevel ≤ Watch.levelOf s (varOf a) := by omega
      have hc' : (xs.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length + asrt.toList.length = 1 := by
        simpa [hcur] using hc
      by_cases hb : back < Watch.levelOf s (varOf a)
      · have hg' := hg.push a hab
        simp only [ite_eq_left hb] at hg'
        obtain ⟨out, blvl, hout, ho⟩ := ih asrt (rest.push a) (Watch.levelOf s (varOf a)) rest.size hg' hasrt hf' hl' hc'
        refine ⟨out, blvl, ?_, ho⟩
        simpa only [List.forIn_cons, prepStep, ha, pure_bind, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hcb, ite_eq_right hbad, ite_eq_left hb] using hout
      · have hg' := hg.push a hab
        simp only [ite_eq_right hb] at hg'
        obtain ⟨out, blvl, hout, ho⟩ := ih asrt (rest.push a) back second hg' hasrt hf' hl' hc'
        refine ⟨out, blvl, ?_, ho⟩
        simpa only [List.forIn_cons, prepStep, ha, pure_bind, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hcb, ite_eq_right hbad, ite_eq_right hb] using hout

/-- Complete first-UIP input is always accepted by the unchanged preparation loop. -/
theorem prepareLearnt_total {s : Watch.WS} (hpos : 0 < s.clevel) (cl : Clause)
    (hf : ∀ l ∈ cl, Watch.litUnsat s l = true)
    (hb : ∀ l ∈ cl, Watch.levelOf s (varOf l) ≤ s.clevel)
    (hc : (cl.filter fun l => Watch.levelOf s (varOf l) == s.clevel).length = 1) :
    ∃ out back, Watch.prepareLearnt s cl = some (out, back) ∧ PreparedInfo s out back := by
  have hg : PrepRest s #[] 0 0 := ⟨by simp, hpos, by simp, Or.inl rfl⟩
  obtain ⟨out, back, he, ho⟩ := prep_loop_total s cl none #[] 0 0 hg
    (by simp) hf hb (by simpa using hc)
  exact ⟨out, back, by rw [prepareLearnt_eq]; exact he, ho⟩

end Lynth.Sat.Proof
