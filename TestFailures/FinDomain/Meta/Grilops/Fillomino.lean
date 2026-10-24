/-
Self-contained high-level Meta translation of the grilops Fillomino example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/fillomino.py
Original puzzle: https://en.wikipedia.org/wiki/Fillomino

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
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

namespace FinDomain.Meta.Grilops.Fillomino

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  height : Nat
  width : Nat
  maxNumber : Nat
  givens : List (List Nat)
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

abbrev Number (puzzle : Puzzle) := { n : Nat // 1 ≤ n ∧ n ≤ puzzle.maxNumber }
abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Number puzzle

def Puzzle.givenAt (puzzle : Puzzle) (p : Point) : Nat :=
  let row := (puzzle.givens[p.y]?).getD []
  (row[p.x]?).getD 0

/-- A region is a maximal orthogonally connected component of equal numbers. -/
def Component (puzzle : Puzzle) (answer : Solution puzzle)
    (start : puzzle.Cell) : Set puzzle.Cell :=
  { cell | Relation.ReflTransGen
      (fun a b => Adjacent a.val b.val ∧ answer a = answer b) start cell }

/-- Every number is the cardinality of its component. Adjoining equal-sized
regions merge automatically because components are maximal. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.givens.length = puzzle.height ∧
  (∀ row ∈ puzzle.givens, row.length = puzzle.width) ∧
  (∀ cell : puzzle.Cell,
    (Component puzzle answer cell).ncard = (answer cell).val ∧
    (puzzle.givenAt cell.val = 0 ∨
      (answer cell).val = puzzle.givenAt cell.val))

def CorrectSolver (solve : (puzzle : Puzzle) → Option (Solution puzzle)) : Prop :=
  ∀ puzzle, (solve puzzle).elim
    (¬∃ answer, ValidSolution puzzle answer) (ValidSolution puzzle)

def fillominoSolver :
    { solve : (puzzle : Puzzle) → Option (Solution puzzle) // CorrectSolver solve } := by
  lynth

def examplePuzzle : Puzzle :=
  { height := 9
    width := 9
    maxNumber := 10
    givens :=
      [ [0, 0, 0, 3, 0, 0, 0, 0, 5],
    [0, 0, 8, 3, 10, 0, 0, 5, 0],
    [0, 3, 0, 0, 0, 4, 4, 0, 0],
    [1, 3, 0, 3, 0, 0, 2, 0, 0],
    [0, 2, 0, 0, 3, 0, 0, 2, 0],
    [0, 0, 2, 0, 0, 3, 0, 1, 3],
    [0, 0, 4, 4, 0, 0, 0, 3, 0],
    [0, 4, 0, 0, 4, 3, 3, 0, 0],
    [6, 0, 0, 0, 0, 1, 0, 0, 0] ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => (answer cell).val

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [8, 8, 3, 3, 10, 10, 10, 10, 5],
    [8, 8, 8, 3, 10, 10, 10, 5, 5],
    [3, 3, 8, 10, 10, 4, 4, 4, 5],
    [1, 3, 8, 3, 10, 2, 2, 4, 5],
    [2, 2, 8, 3, 3, 1, 3, 2, 2],
    [6, 6, 2, 2, 1, 3, 3, 1, 3],
    [6, 4, 4, 4, 2, 2, 1, 3, 3],
    [6, 4, 2, 2, 4, 3, 3, 4, 4],
    [6, 6, 4, 4, 4, 1, 3, 4, 4] ]

def exampleResult : Option (Solution examplePuzzle) := fillominoSolver.val examplePuzzle

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- The source symbol set permits at most ten, so a clue of eleven is impossible. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      [11, 0, 0, 3, 0, 0, 0, 0, 5] :: examplePuzzle.givens.drop 1 }

#eval (fillominoSolver.val contradictoryPuzzle).isNone
#guard (fillominoSolver.val contradictoryPuzzle).isNone

end FinDomain.Meta.Grilops.Fillomino
