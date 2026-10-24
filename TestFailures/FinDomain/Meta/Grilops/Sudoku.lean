/-
Self-contained high-level Meta translation of the grilops Sudoku example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/sudoku.py
Original puzzle: https://en.wikipedia.org/wiki/Sudoku

MIT License

Copyright (c) 2019 Matthew Gruskin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Lynth
import Mathlib.GroupTheory.Perm.Basic

namespace FinDomain.Meta.Grilops.Sudoku

structure Puzzle where
  boxSize : Nat
  givens : List (List Nat)
deriving Repr

def Puzzle.size (puzzle : Puzzle) : Nat := puzzle.boxSize * puzzle.boxSize
abbrev Coordinate (puzzle : Puzzle) := Fin puzzle.size × Fin puzzle.size

/-- Each row is a permutation: row uniqueness and digit bounds are intrinsic
to the result type. Printed digits are permutation values plus one. -/
abbrev Solution (puzzle : Puzzle) :=
  Fin puzzle.size → Equiv.Perm (Fin puzzle.size)

def digit (puzzle : Puzzle) (answer : Solution puzzle) (p : Coordinate puzzle) : Nat :=
  (answer p.1 p.2).val + 1

def Puzzle.givenAt (puzzle : Puzzle) (p : Coordinate puzzle) : Nat :=
  let row := (puzzle.givens[p.1.val]?).getD []
  (row[p.2.val]?).getD 0

def SameBox (puzzle : Puzzle) (a b : Coordinate puzzle) : Prop :=
  a.1.val / puzzle.boxSize = b.1.val / puzzle.boxSize ∧
  a.2.val / puzzle.boxSize = b.2.val / puzzle.boxSize

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.givens.length = puzzle.size ∧
  (∀ row ∈ puzzle.givens, row.length = puzzle.size) ∧
  (∀ col : Fin puzzle.size, Function.Bijective (fun row => answer row col)) ∧
  (∀ a b : Coordinate puzzle, SameBox puzzle a b →
    digit puzzle answer a = digit puzzle answer b → a = b) ∧
  (∀ p : Coordinate puzzle,
    puzzle.givenAt p = 0 ∨ digit puzzle answer p = puzzle.givenAt p)

def CorrectSolver (solve : (puzzle : Puzzle) → Option (Solution puzzle)) : Prop :=
  ∀ puzzle, match solve puzzle with
    | some answer => ValidSolution puzzle answer
    | none => ¬∃ answer, ValidSolution puzzle answer

def sudokuSolver :
    { solve : (puzzle : Puzzle) → Option (Solution puzzle) // CorrectSolver solve } := by
  lynth

def examplePuzzle : Puzzle :=
  { boxSize := 3
    givens :=
      [ [5, 3, 0, 0, 7, 0, 0, 0, 0],
    [6, 0, 0, 1, 9, 5, 0, 0, 0],
    [0, 9, 8, 0, 0, 0, 0, 6, 0],
    [8, 0, 0, 0, 6, 0, 0, 0, 3],
    [4, 0, 0, 8, 0, 3, 0, 0, 1],
    [7, 0, 0, 0, 2, 0, 0, 0, 6],
    [0, 6, 0, 0, 0, 0, 2, 8, 0],
    [0, 0, 0, 4, 1, 9, 0, 0, 5],
    [0, 0, 0, 0, 8, 0, 0, 7, 9] ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  List.ofFn fun row => List.ofFn fun col => digit puzzle answer (row, col)

/-- Captured from the original Python example, which reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [5, 3, 4, 6, 7, 8, 9, 1, 2],
    [6, 7, 2, 1, 9, 5, 3, 4, 8],
    [1, 9, 8, 3, 4, 2, 5, 6, 7],
    [8, 5, 9, 7, 6, 1, 4, 2, 3],
    [4, 2, 6, 8, 5, 3, 7, 9, 1],
    [7, 1, 3, 9, 2, 4, 8, 5, 6],
    [9, 6, 1, 5, 3, 7, 2, 8, 4],
    [2, 8, 7, 4, 1, 9, 6, 3, 5],
    [3, 4, 5, 2, 8, 6, 1, 7, 9] ]

def exampleResult : Option (Solution examplePuzzle) := sudokuSolver.val examplePuzzle

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      [5, 5, 0, 0, 7, 0, 0, 0, 0] :: examplePuzzle.givens.drop 1 }

#eval (sudokuSolver.val contradictoryPuzzle).isNone
#guard (sudokuSolver.val contradictoryPuzzle).isNone

end FinDomain.Meta.Grilops.Sudoku
