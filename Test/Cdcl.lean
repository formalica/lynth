-- CDCL checks: unit cases, learned clauses, differential vs DPLL.
module
import Lynth

open Lynth.Sat

-- These internal checks load the full facade rather than a narrow implementation module.
set_option maxHeartbeats 58 in
/-- Project a CDCL result to `Bool` (`none` = out of fuel). -/
def proj (o : Cdcl.CdclOut) : Option Bool :=
  match o.result with
  | some (.sat _) => some true
  | some .unsat => some false
  | none => none

set_option maxHeartbeats 29 in
/-- Project a DPLL result to `Bool`. -/
def projD : SatResult → Bool
  | .sat _ => true
  | .unsat => false

-- unit cases agree with DPLL
#eval (proj (Cdcl.cdclSolve [[1]] 1000), projD (solve [[1]] 1000))
-- expect (some true, true)
#eval (proj (Cdcl.cdclSolve [[1], [-1]] 1000), projD (solve [[1], [-1]] 1000))
-- expect (some false, false)
#eval (proj (Cdcl.cdclSolve [[1, 2], [-1, 2]] 1000),
  projD (solve [[1, 2], [-1, 2]] 1000))
-- expect (some true, true)
#eval (proj (Cdcl.cdclSolve [[1], [-1, 2], [-2]] 1000),
  projD (solve [[1], [-1, 2], [-2]] 1000))
-- expect (some false, false)

-- immediate (level-0) conflicts learn nothing: UNSAT is direct
#eval let o := Cdcl.cdclSolve [[1], [-1]] 1000
match o.result, o.learnt == 0 with
  | some .unsat, true => true
  | _, _ => false
-- expect true

namespace CdclRegression

/-- Low analysis fuel used to assert a non-unit resolvent at level zero
and report UNSAT for this satisfiable formula. -/
def truncatedAnalysis : CNF :=
  [[1, -2], [1, -3], [1, -4],
   [2, -5], [2, -6], [2, -7],
   [3, -8], [3, -9], [3, -10],
   [4, -11], [4, -12], [4, -13],
   [5, 6, 7, 8, 9, 10, 11, 12, 13],
   [-5, 14], [-5, -14], [1, -1]]

def witness : Assignment :=
  (List.range 14).map fun i => some (decide (i + 1 ≤ 4 ∨ i + 1 = 13))

#guard checkSat truncatedAnalysis witness
example : (Cdcl.cdclSolve truncatedAnalysis 10).result ≠ some .unsat := by
  native_decide
#guard (List.range 50).all fun fuel =>
  match (Cdcl.cdclSolve truncatedAnalysis fuel).result with
  | some .unsat => false
  | some (.sat m) => checkSat truncatedAnalysis m
  | none => true
#guard match (Cdcl.cdclSolve truncatedAnalysis 1000).result with
  | some (.sat m) => checkSat truncatedAnalysis m
  | _ => false

-- Zero restart intervals must allow progress. The total solver's fuel
-- doubling must also progress when its caller supplies zero base fuel.
#guard match (Cdcl.cdclSolve [[1, 2]] 100 0).result with
  | some (.sat m) => checkSat [[1, 2]] m
  | _ => false
#guard match solveTotal [[1]] 0 0 ∅ with
  | .sat m => checkSat [[1]] m
  | _ => false
#guard (firstSome (fun n => if n < 3 then none else some n)
  (by exact ⟨3, by decide⟩)).val == 3

-- Normalization preserves order, including on the hash-based path and
-- with literals beyond the range of machine integers.
#guard Cdcl.dedupClause [1, 2, 1, 3, 2, 4, 5, 6, 1, 4] == [1, 2, 3, 4, 5, 6]
#guard let big : Int := 2 ^ 80
  let cl := [big, -big, 1, big, 2, 1, -big, 3, 4, big]
  Cdcl.dedupClause cl == cl.eraseDups
#guard Watch.isortBy #[(2 ^ 80, 0), (1, 1)] == #[(1, 1), (2 ^ 80, 0)]
#guard match (Cdcl.cdclSolve [[0, 1, 1], [-1, 0, 2, 2]] 1000).result with
  | some (.sat m) => checkSat [[0, 1, 1], [-1, 0, 2, 2]] m
  | _ => false
#guard (Cdcl.cdclSolve [[0, 0]] 1000).result == some .unsat

-- Watch permutations are harmless; missing/future parents are not.
#guard Cdcl.checkTrace [[1, 2], [-1, 3]] [2, 1] [([-1, 3], 1)] [3, 2]
#guard !Cdcl.checkTrace [[1, 2]] [1, 2] [([-1, 3], 1)] [2, 3]
#guard !Cdcl.checkTraces [] [([1], [], [1])]
#guard Cdcl.checkTraces [[1, 2], [-1, 3]] [([2, 1], [([-1, 3], 1)], [3, 2])]
#guard let o := Cdcl.cdclSolve truncatedAnalysis 1000
  o.learnt > 0 && Cdcl.checkTraces truncatedAnalysis o.traces

-- Partial analysis must be rejected before propagation.
#guard match Watch.mkWS [[1, 2]] with
  | none => false
  | some s =>
    let s := (Watch.enqLit s (-1) none 1).1
    let s := (Watch.enqLit s (-2) none 1).1
    (Watch.prepareLearnt { s with clevel := 1 } [1, 2]).isNone

-- VMTF bumps are ordered by timestamp, not variable number.
#guard match Watch.mkWS [[1, 2, 3]] with
  | none => false
  | some s =>
    let s := Watch.moveToFront (Watch.moveToFront s 0) 1
    (Watch.bumpVmtf s [1, 3]).vstart == 0

-- An assigned variable with a newer timestamp must not override the
-- most recent variable actually popped by backjumping.
#guard match Watch.mkWS [[1, 2]] with
  | none => false
  | some s =>
    let s := Watch.moveToFront s 0
    let s := (Watch.enqLit s 1 none 0).1
    let s := (Watch.enqLit s 2 none 1).1
    (Watch.backjump { s with clevel := 1 } 0).vsearch == 1

end CdclRegression

-- deeper UNSAT learns at least one clause (pigeonhole needs search)
#eval let o := Cdcl.cdclSolve [[1, 2], [-1, 2], [1, -2], [-1, -2]] 1000
match o.result, decide (0 < o.learnt) with
  | some .unsat, true => true
  | _, _ => false
-- expect true

-- SAT models verify against the original CNF
#eval match (Cdcl.cdclSolve [[1, 2], [-1, 2], [-1, -2]] 1000).result with
  | some (.sat a) => checkSat [[1, 2], [-1, 2], [-1, -2]] a
  | _ => false
-- expect true

-- pigeonhole PHP(2,1): 3 pigeons... small unsat needing search:
-- (x1 ∨ x2) ∧ (¬x1 ∨ ¬x2) ∧ (x1) ∧ (¬x1 ∨ x2) ∧ (¬x2 ∨ x1)... use classic:
-- (a ∨ b) ∧ (¬a ∨ b) ∧ (a ∨ ¬b) ∧ (¬a ∨ ¬b) is UNSAT
#eval (proj (Cdcl.cdclSolve [[1, 2], [-1, 2], [1, -2], [-1, -2]] 1000),
  projD (solve [[1, 2], [-1, 2], [1, -2], [-1, -2]] 1000))
-- expect (some false, false)

-- restarts fire with an aggressive base yet the verdict stays UNSAT
-- (3-var cube needs several conflicts, forcing restart periods)
#eval let o := Cdcl.cdclSolve ([[1, 2, 3], [1, 2, -3], [1, -2, 3], [1, -2, -3],
     [-1, 2, 3], [-1, 2, -3], [-1, -2, 3], [-1, -2, -3]] : CNF) 1000 1
match o.result, decide (0 < o.restarts) with
  | some .unsat, true => true
  | _, _ => false
-- expect true

-- watch-scan regression: clause satisfied via the unscanned third
-- literal while units falsify the watched pair. A broken circular
-- search reports UNSAT here (the bug this guards caught exactly that).
#eval match (Cdcl.cdclSolve [[-1], [-2], [1, 2, 3], [3]] 1000).result with
  | some (.sat a) => checkSat [[-1], [-2], [1, 2, 3], [3]] a
  | _ => false
-- expect true
