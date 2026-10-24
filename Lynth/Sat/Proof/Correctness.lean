module

import all Lynth.Sat.Proof.SatSound
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch
import all Lynth.Sat.Cdcl
import Lean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Init.Data.ByteArray.Lemmas

/-! Internal CDCL proof support: Correctness. -/

namespace Lynth.Sat

/-- A reported UNSAT verdict is sound, independently of the original
    admitted correctness and eventual-decision theorems. -/
theorem cdcl_unsat_sound_verified (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat)
    (h : (Cdcl.cdclSolve cnf fuel restartBase branch).result = some .unsat)
    (a : Assignment) : checkSat cnf a = false := by
  cases hc : checkSat cnf a with
  | false => rfl
  | true =>
    have hmodels : ∀ cl ∈ cnf.map Cdcl.dedupClause, Proof.ClauseHolds (Proof.modelOf a) cl := by
      intro cl hcl
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hcl
      exact Proof.dedupClause_holds.mpr (Proof.checkSat_models hc c hc')
    unfold Cdcl.cdclSolve at h
    dsimp only at h
    split at h
    · rename_i hinit
      exact False.elim (Proof.mkWS_ne_none hmodels branch hinit)
    · rename_i s hinit
      obtain ⟨hInv, hlevel⟩ := Proof.mkWS_sound hmodels branch hinit
      have hi : Proof.SoundInv (Proof.modelOf a) s s.clevel := by rw [hlevel]; exact hInv
      have hn : (Watch.wsolve s fuel restartBase).result ≠ some .unsat :=
        Proof.wcdcl_ne_unsat fuel s 0 0 0 0 restartBase [] hi
      split at h
      · split at h <;> simp at h
      · exact False.elim (hn h)


end Lynth.Sat
