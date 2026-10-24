module

public import Init.Core
public import Init.Data.Hashable
public import Init.Data.Option.Basic
public import Init.Prelude
public import Mathlib.Data.Nat.Find
public import Std.Data.HashSet.Basic
public import Lynth.Sat.Cdcl
public import Lynth.Sat.Solver
public import Lynth.Sat.Syntax
import Lean
import all Lynth.Sat.Cdcl
import Mathlib.Data.Nat.Find
import all Lynth.Sat.Proof.Correctness

/-!
Verified SAT-solver interface: soundness and completeness.

Our CDCL engine (`Lynth.Sat.Cdcl`, a native Lean 4 port of CreuSAT's
propagation and decision machinery) is the workhorse behind finite-domain
search. Proving it correct once unlocks two things at once:

- UNSAT answers become proofs: `cdcl_complete` turns a solver-reported
  UNSAT into `∀ a, checkSat cnf a = false`, with no DRAT certificates
  needed (the DRAT reconstruction track is thereby retired).
- verified solver *functions*: meta-level synthesis (`Graph → Option
  Coloring` and friends) runs the solver inside the target function and
  discharges its correctness proof via `cdcl_sound`/`cdcl_complete`.

The internal modules under `Lynth.Sat.Proof` prove reported-answer
correctness and eventual decision for the original watched-literal solver.
They establish the propagation, learning, backjumping, branching, and restart
invariants used by the two theorems below. The public total solver derives
its guarantees from these proofs.

The intended proof obligations are:

- Soundness: `cdclSolve` gates every SAT answer through `checkSat`
  (`Lynth.Sat.Cdcl.cdclSolve`, "defense in depth"), and duplicate
  literals are stripped up front while `0` literals are dropped at
  `mkWS` time — none of which changes satisfaction (`0` is never a
  valid literal: `checkSat` evaluates it to `false`, and dropping it
  from a clause preserves (un)satisfiability; an emptied clause is
  reported UNSAT, which is correct). So a reported model genuinely
  satisfies the *original* `cnf`.
- UNSAT soundness: `mkWS` answers `none` only for an empty sanitized
  clause or opposing units. Propagation and learning must preserve
  the remaining satisfiability invariant. The driver checks that an
  analyzed clause is asserting before propagating it after a backjump.
  Branch restriction (`branch`) only *orders*
  decisions: `getNext` falls back to an unrestricted pass
  (`Lynth.Sat.Watch.getNext`, "so models stay complete"), so no
  satisfying assignment is ever cut off, whatever `branch` holds.
  Fuel/restarts only bound each search: reported-answer correctness makes
  no claim about `none` (unknown), while eventual decision supplies a
  sufficiently large fuel budget.
-/
namespace Lynth.Sat

/-- Reported-answer correctness of the original watched-literal solver. -/
theorem cdcl_correct (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) :
  (∀ m : Assignment,
    (Cdcl.cdclSolve cnf fuel restartBase branch).result = some (.sat m) →
    checkSat cnf m = true) ∧
  ((Cdcl.cdclSolve cnf fuel restartBase branch).result = some .unsat →
    ∀ a : Assignment, checkSat cnf a = false) := by
  constructor
  · exact cdcl_sat_sound_independent cnf fuel restartBase branch
  · exact cdcl_unsat_sound_verified cnf fuel restartBase branch

/-- Soundness: a reported model genuinely satisfies the input. -/
theorem cdcl_sound (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) (m : Assignment)
    (h : (Cdcl.cdclSolve cnf fuel restartBase branch).result
      = some (.sat m)) :
    checkSat cnf m = true :=
  (cdcl_correct cnf fuel restartBase branch).1 m h

/-- Completeness: a reported UNSAT means no satisfying assignment exists. -/
theorem cdcl_complete (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat)
    (h : (Cdcl.cdclSolve cnf fuel restartBase branch).result = some .unsat)
    (a : Assignment) :
    checkSat cnf a = false :=
  (cdcl_correct cnf fuel restartBase branch).2 h a

/-- Doubling schedule: one exact solver run per level, no clause
sharing between levels (geometric re-solving costs ≈2× the final
run; sharing learned clauses is a later optimization). The base fuel
is at least one: doubling zero could never decide even a unit clause.
Level `k` runs at `max fuel 1 * 2 ^ k`.
Total (structural match, no recursion). -/
@[expose] public def cdclLoop (cnf : CNF) (fuel restartBase : Nat) (branch : Std.HashSet Nat) :
    Nat → Option SatResult
  | 0 => (Cdcl.cdclSolve cnf (Nat.max fuel 1) restartBase branch).result
  | n + 1 =>
    (Cdcl.cdclSolve cnf (Nat.max fuel 1 * 2 ^ (n + 1)) restartBase branch).result

/-- Some doubling level decides every input, uniformly over all CNFs. -/
theorem cdcl_fuel_suffices (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) :
    ∃ caps, (cdclLoop cnf fuel restartBase branch caps) ≠ none := by
  obtain ⟨caps, hc⟩ := Proof.cdcl_doubling_decides cnf fuel restartBase branch
  refine ⟨caps, ?_⟩
  cases caps with
  | zero => simpa only [cdclLoop, Nat.pow_zero, Nat.mul_one] using hc
  | succ n => exact hc

/-- Return the first successful result, together with its originating
step. The search bound occurs only in proofs and is erased at runtime:
each step runs once, and the successful value is returned directly.
This supporting definition is exposed for generated solver functions. -/
@[expose, specialize] public def firstSome {α : Type} (step : Nat → Option α)
    (hex : ∃ n, step n ≠ none) : { x : α // ∃ n, step n = some x } :=
  go 0 (Nat.zero_le _)
where
  @[specialize] go (n : Nat) (hn : n ≤ Nat.find hex) : { x : α // ∃ n, step n = some x } :=
    match h : step n with
    | some x => ⟨x, n, h⟩
    | none => go (n + 1) (by
        have hne : n ≠ Nat.find hex := by
          intro heq
          exact (Nat.find_spec hex) (heq ▸ h)
        omega)
  termination_by Nat.find hex - n
  decreasing_by
    have hne : n ≠ Nat.find hex := by
      intro heq
      exact (Nat.find_spec hex) (heq ▸ h)
    omega

/-- Total solver: return the first deciding doubling level's answer.
The existence assumption is erased at runtime. Unlike finding a level
with `Nat.find` and then rerunning it, this retains the deciding result. -/
@[expose] public def solveTotal (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) : SatResult :=
  (firstSome (cdclLoop cnf fuel restartBase branch)
    (by exact cdcl_fuel_suffices cnf fuel restartBase branch)).val

/-- Loop soundness at any level (every level is one exact solver run,
so this follows from `cdcl_correct` after casing the level). -/
theorem cdclLoop_sound (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) (caps : Nat) (m : Assignment)
    (h : (cdclLoop cnf fuel restartBase branch caps)
      = some (.sat m)) :
    checkSat cnf m = true := by
  cases caps with
  | zero =>
    exact (cdcl_correct cnf (Nat.max fuel 1) restartBase branch).1 m
      (by simpa [cdclLoop] using h)
  | succ k =>
    exact (cdcl_correct cnf (Nat.max fuel 1 * 2 ^ (k + 1)) restartBase branch).1 m
      (by simpa [cdclLoop] using h)

/-- Loop completeness at any level. -/
theorem cdclLoop_complete (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) (caps : Nat)
    (h : (cdclLoop cnf fuel restartBase branch caps) = some .unsat)
    (a : Assignment) :
    checkSat cnf a = false := by
  cases caps with
  | zero =>
    exact (cdcl_correct cnf (Nat.max fuel 1) restartBase branch).2
      (by simpa [cdclLoop] using h) a
  | succ k =>
    exact (cdcl_correct cnf (Nat.max fuel 1 * 2 ^ (k + 1)) restartBase branch).2
      (by simpa [cdclLoop] using h) a

/-- The total answer was returned by an actual fueled solver run. -/
theorem solveTotal_result (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) :
    ∃ caps, cdclLoop cnf fuel restartBase branch caps =
      some (solveTotal cnf fuel restartBase branch) :=
  (firstSome (cdclLoop cnf fuel restartBase branch)
    (cdcl_fuel_suffices cnf fuel restartBase branch)).property

/-- Total-solver soundness: a reported model satisfies the input. -/
public theorem solveTotal_sound (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) (m : Assignment)
    (h : solveTotal cnf fuel restartBase branch = .sat m) :
    checkSat cnf m = true := by
  obtain ⟨caps, hR⟩ := solveTotal_result cnf fuel restartBase branch
  rw [h] at hR
  exact cdclLoop_sound cnf fuel restartBase branch caps m hR

/-- Total-solver completeness: `unsat` means unsatisfiable. -/
public theorem solveTotal_complete (cnf : CNF) (fuel restartBase : Nat)
    (branch : Std.HashSet Nat) (a : Assignment)
    (h : solveTotal cnf fuel restartBase branch = .unsat) :
    checkSat cnf a = false := by
  obtain ⟨caps, hR⟩ := solveTotal_result cnf fuel restartBase branch
  rw [h] at hR
  exact cdclLoop_complete cnf fuel restartBase branch caps hR a

end Lynth.Sat
