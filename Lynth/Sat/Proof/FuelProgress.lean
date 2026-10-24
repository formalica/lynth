module

import all Lynth.Sat.Proof.RawInitialize
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: FuelProgress. -/

namespace Lynth.Sat.Proof

theorem CheckedResult.gate {cnf : CNF} {r : Option SatResult} (h : CheckedResult cnf r) :
    (match r with
      | some (.sat m) => if checkSat cnf m then some (.sat m) else none
      | q => q) ≠ none := by
  cases r with
  | none => exact False.elim h
  | some r =>
    cases r with
    | unsat => simp
    | sat m =>
      change checkSat cnf m = true at h
      simp [h]

/-- Every sufficiently large original fuel budget decides. In particular,
no partial-analysis or final-model-checking guard can remain unknown. -/
theorem cdclSolve_eventual (cnf : CNF) (restartBase : Nat) (branch : Std.HashSet Nat) :
    ∃ threshold, ∀ fuel, threshold ≤ fuel →
      (Cdcl.cdclSolve cnf fuel restartBase branch).result ≠ none := by
  let input := cnf.map Cdcl.dedupClause
  cases he : Watch.mkWS input branch with
  | none =>
    refine ⟨0, ?_⟩
    intro fuel _
    simp only [Cdcl.cdclSolve]
    change ((match Watch.mkWS input branch with
      | none => _
      | some _ => _) : Cdcl.CdclOut).result ≠ none
    rw [he]
    simp
  | some s =>
    have hnodup : ∀ cl ∈ input, cl.Nodup := by
      intro cl hcl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcl
      exact dedupClause_nodup c
    obtain ⟨hb, hs⟩ := mkWS_basic hnodup branch he
    obtain ⟨threshold, hdriver⟩ := wcdcl_eventual s hb hs 0 0 0 0 restartBase
    refine ⟨threshold, ?_⟩
    intro fuel hf
    have hg := hdriver fuel hf []
    have hgate := hg.gate
    simp only [Cdcl.cdclSolve]
    change ((match Watch.mkWS input branch with
      | none => _
      | some _ => _) : Cdcl.CdclOut).result ≠ none
    rw [he]
    exact hgate

theorem cdcl_doubling_decides (cnf : CNF) (fuel restartBase : Nat) (branch : Std.HashSet Nat) :
    ∃ caps, (Cdcl.cdclSolve cnf (Nat.max fuel 1 * 2^caps) restartBase branch).result ≠ none := by
  obtain ⟨threshold, h⟩ := cdclSolve_eventual cnf restartBase branch
  exact ⟨threshold, h _ (doubling_reaches fuel threshold)⟩

end Lynth.Sat.Proof
