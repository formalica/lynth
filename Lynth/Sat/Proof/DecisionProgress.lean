module

import all Lynth.Sat.Proof.BranchProgress
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: DecisionProgress. -/

namespace Lynth.Sat.Proof

/-- The driver's decision enqueue is fresh and cannot fail. -/
theorem decision_enq_progress {s t : Watch.WS} {v : Nat}
    (hsize : s.assign.size = s.nvars) (hget : Watch.getNext s = (t, some v)) :
    let lit := if Watch.savedPhase t (v + 1) then Int.ofNat (v + 1) else -Int.ofNat (v + 1)
    let enq := Watch.enqLit t lit none (t.clevel + 1)
    enq.2 = true ∧ enq.1.trail.size = t.trail.size + 1 := by
  have hv := getNext_some_valid hsize (show (Watch.getNext s).2 = some v by rw [hget])
  have hc := getNext_core s
  rw [hget] at hc
  simp only [Core, Prod.mk.injEq] at hc
  have ha : t.assign = s.assign := hc.2.2.2.1
  have hi : v < t.assign.size := by rw [ha, hsize]; exact hv.1
  have hs : Watch.isSet t (v + 1) = false := by
    simpa only [Watch.isSet, ha] using hv.2
  let lit := if Watch.savedPhase t (v + 1) then Int.ofNat (v + 1) else -Int.ofNat (v + 1)
  have habs : lit.natAbs = v + 1 := by
    dsimp only [lit]
    split
    · rfl
    · rw [Int.natAbs_neg]; rfl
  change (Watch.enqLit t lit none (t.clevel + 1)).2 = true ∧
    (Watch.enqLit t lit none (t.clevel + 1)).1.trail.size = t.trail.size + 1
  have hn : ¬t.assign.size ≤ v := by omega
  simp [Watch.enqLit, habs, hn, hs]

end Lynth.Sat.Proof
