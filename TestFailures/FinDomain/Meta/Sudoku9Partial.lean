-- Meta counterpart of `Test/FinDomain/Sudoku9Partial.lean`: synthesize a
-- solver for every partial Sudoku board over custom finite inductive types.
-- Expected to fail until Meta solving supports these custom domains and the
-- list-based Bool constraints used by the original test.
import Lynth

namespace FinDomain.Meta

inductive Idx | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9
deriving DecidableEq, Repr

inductive Val | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9
deriving DecidableEq, Repr

def sudoku9Partial_Board := Idx → Idx → Val

def allIdx : List Idx := [.i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9]

def triplets : List (List Idx) :=
  [[.i1, .i2, .i3], [.i4, .i5, .i6], [.i7, .i8, .i9]]

def has_no_dups (l : List Val) : Bool :=
  l.eraseDups.length == l.length

def valid_cells (b : sudoku9Partial_Board) : Bool :=
  allIdx.all fun r => allIdx.all fun c => b r c != .v0

def sudoku9Partial_valid_rows (b : sudoku9Partial_Board) : Bool :=
  allIdx.all fun r => has_no_dups (allIdx.map fun c => b r c)

def sudoku9Partial_valid_cols (b : sudoku9Partial_Board) : Bool :=
  allIdx.all fun c => has_no_dups (allIdx.map fun r => b r c)

def sudoku9Partial_valid_boxes (b : sudoku9Partial_Board) : Bool :=
  triplets.all fun rs =>
    triplets.all fun cs =>
      has_no_dups (rs.flatMap fun r => cs.map fun c => b r c)

def sudoku9Partial_matches_partial
    (p b : sudoku9Partial_Board) : Bool :=
  allIdx.all fun r =>
    allIdx.all fun c =>
      if p r c == .v0 then true else b r c == p r c

def CorrectSudokuSolver
    (solver : sudoku9Partial_Board → Option sudoku9Partial_Board) : Prop :=
  (∀ p b, solver p = some b →
    valid_cells b = true ∧
    sudoku9Partial_valid_rows b = true ∧
    sudoku9Partial_valid_cols b = true ∧
    sudoku9Partial_valid_boxes b = true ∧
    sudoku9Partial_matches_partial p b = true) ∧
  (∀ p,
    (∃ b,
      valid_cells b = true ∧
      sudoku9Partial_valid_rows b = true ∧
      sudoku9Partial_valid_cols b = true ∧
      sudoku9Partial_valid_boxes b = true ∧
      sudoku9Partial_matches_partial p b = true) →
    ∃ b, solver p = some b) ∧
  (∀ p, solver p = none ↔
    ¬∃ b,
      valid_cells b = true ∧
      sudoku9Partial_valid_rows b = true ∧
      sudoku9Partial_valid_cols b = true ∧
      sudoku9Partial_valid_boxes b = true ∧
      sudoku9Partial_matches_partial p b = true)

def sudoku9PartialSolver :
    { solver : sudoku9Partial_Board → Option sudoku9Partial_Board //
      CorrectSudokuSolver solver } := by
  lynth

def emptyPartial : sudoku9Partial_Board := fun _ _ => .v0

def contradictoryPartial (r c : Idx) : Val :=
  match r, c with
  | .i1, .i1 => .v1
  | .i1, .i2 => .v1
  | _, _ => .v0

#guard (sudoku9PartialSolver.1 emptyPartial).isSome
#guard (sudoku9PartialSolver.1 contradictoryPartial).isNone

end FinDomain.Meta
