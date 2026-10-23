module

public import Init.Core
public import Init.Data.Hashable
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Prelude
public import Std.Data.HashSet.Basic
public import Lynth.Sat.Solver
public import Lynth.Sat.Syntax
public import Lynth.Sat.Watch
import all Lynth.Sat.Syntax
import all Lynth.Sat.Solver
import all Lynth.Sat.Watch

/-!
CDCL SAT solver: conflict-driven clause learning over `Syntax.CNF`.

Z3's core (`src/sat/sat_solver.cpp`) is CDCL: watched-literal unit
propagation, first-UIP conflict analysis, learned clauses, VSIDS
branching and restarts. Our engine (`Watch.lean`, a native Lean 4 port
of CreuSAT's propagation and decision machinery) provides MiniSat-style
two-watched-literals with blocking literals and circular search, VMTF
branching, phase saving, and backjumping; this module keeps the
reconstruction story (first-UIP resolution traces + independent
checker) and the top-level `cdclSolve` entry point with identical
semantics. The DPLL reference (`Solver.lean`) stays as the differential
oracle: any engine disagreement shows up as fuzz mismatch.
-/
namespace Lynth.Sat.Cdcl

open Lynth.Sat

/-- A resolution step: resolve `current` (∋ `pivot`) with `reason`
(∋ `¬pivot`). The resolvent is recomputed by the checker. -/
public abbrev ResStep := Clause × Lit

/-- Resolution trace: the conflict clause plus derivation steps. -/
public abbrev ResTrace := List ResStep

/-- A recorded learning event: conflict, steps, and final learnt clause. -/
public abbrev TraceEntry := Clause × ResTrace × Clause

/-- CDCL output bundle. -/
public structure CdclOut where
  result : Option SatResult
  learnt : Nat
  restarts : Nat
  traces : List TraceEntry
  deriving Repr

/-- Preserve the first occurrence of each literal. Short clauses avoid
hash-table allocation; long clauses avoid quadratic list membership. -/
@[expose] public def dedupClause (cl : Clause) : Clause := Id.run do
  if cl.length ≤ 8 then return cl.eraseDups
  let mut seen : Std.HashSet Lit := ∅
  let mut out : Clause := []
  for l in cl do
    if !seen.contains l then
      seen := seen.insert l
      out := l :: out
  return out.reverse

/-- Watches permute clause literals, and initialization removes zeros
and duplicates. Compare parents by their normalized clause contents. -/
def canonicalClause (cl : Clause) : Clause :=
  (dedupClause (cl.filter (· != 0))).mergeSort (fun a b => decide (a < b))

def clauseDatabase (db : CNF) : Std.HashSet Clause :=
  db.foldl (fun s cl => s.insert (canonicalClause cl)) ∅

def checkTraceWith (db : Std.HashSet Clause) (conflict : Clause) (steps : ResTrace)
    (learnt : Clause) : Bool :=
  if !(db.contains (canonicalClause conflict)) then false
  else match go conflict steps with
    | some final => canonicalClause final == canonicalClause learnt
    | none => false
where
  go : Clause → ResTrace → Option Clause
    | cur, [] => some cur
    | cur, (r, l) :: rest =>
      if l == 0 || !(db.contains (canonicalClause r)) then none
      else if !(cur.contains l) then none
      else if !(r.contains (-l)) then none
      else go (Watch.wresolve cur r l) rest

/-- Replay a resolution derivation against the given database.
This checks one learning event, not a complete UNSAT certificate. -/
public def checkTrace (db : CNF) (conflict : Clause) (steps : ResTrace)
    (learnt : Clause) : Bool :=
  checkTraceWith (clauseDatabase db) conflict steps learnt

/-- Check learning events chronologically. Only input clauses and earlier
validated learnt clauses may be parents; future/self references fail. -/
public def checkTraces (db : CNF) (events : List TraceEntry) : Bool :=
  go (clauseDatabase db) events
where
  go (db : Std.HashSet Clause) : List TraceEntry → Bool
    | [] => true
    | (conflict, steps, learnt) :: rest =>
      checkTraceWith db conflict steps learnt &&
        go (db.insert (canonicalClause learnt)) rest

/-- Top-level CDCL solver: result, learned-clause count, restart count,
and resolution traces for every learnt clause. Duplicate literals are
stripped up front: they defeat unit detection (e.g. `xor(v,v)` would
otherwise emit `[-o,-v,-v]` and stall learning).
SAT answers pass a final `checkSat` gate (defense in depth: a model
that fails the gate is reported as unknown, never as SAT).
`branch` (default empty = all vars) restricts branching to the
given SAT variables (the grid cells' one-hot bits); other callers
keep the default. -/
@[expose] public def cdclSolve (cnf : CNF) (fuel : Nat := 10000) (restartBase : Nat := 100)
    (branch : Std.HashSet Nat := ∅) : CdclOut :=
  let cnf := cnf.map dedupClause
  match Watch.mkWS cnf branch with
  | none =>
    { result := some .unsat, learnt := 0, restarts := 0, traces := [] }
  | some s =>
    let o := Watch.wsolve s fuel restartBase
    let result := match o.result with
      | some (.sat m) =>
        if checkSat cnf m then some (.sat m) else none
      | r => r
    { result, learnt := o.learnt, restarts := o.restarts, traces := o.traces }

end Lynth.Sat.Cdcl
