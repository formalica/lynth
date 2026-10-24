/-
Self-contained high-level Meta translation of the grilops Araf example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/araf.py
Original puzzle: https://www.gmpuzzles.com/blog/araf-rules-and-info/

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

namespace FinDomain.Meta.Grilops.Araf

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Clue where
  point : Point
  value : Nat
deriving DecidableEq, Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List Clue
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

/-- Connectivity of a set, expressed through paths in its induced grid graph. -/
def ConnectedSet (puzzle : Puzzle) (cells : Set puzzle.Cell) : Prop :=
  ∀ a ∈ cells, ∀ b ∈ cells,
    Relation.ReflTransGen
      (fun x y => x ∈ cells ∧ y ∈ cells ∧ Adjacent x.val y.val) a b

/-- Each cell names the root of its region, chosen at its larger clue. -/
abbrev Solution (puzzle : Puzzle) := puzzle.Cell → puzzle.Cell

def Region (puzzle : Puzzle) (answer : Solution puzzle)
    (root : puzzle.Cell) : Set puzzle.Cell :=
  answer ⁻¹' {root}

/-- Each connected region contains precisely two clues; its area is strictly
between their values. Choosing the larger clue as root matches the source IDs. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ clue ∈ puzzle.givens, clue.point ∈ puzzle.points) ∧
  (∀ cell : puzzle.Cell, answer (answer cell) = answer cell) ∧
  (∀ root : puzzle.Cell, answer root = root →
    ConnectedSet puzzle (Region puzzle answer root) ∧
    ∃ smaller ∈ puzzle.givens, ∃ larger ∈ puzzle.givens,
      smaller.value < larger.value ∧ root.val = larger.point ∧
      (∀ clue ∈ puzzle.givens,
        (∃ cell ∈ Region puzzle answer root, cell.val = clue.point) ↔
          clue = smaller ∨ clue = larger) ∧
      smaller.value < (Region puzzle answer root).ncard ∧
      (Region puzzle answer root).ncard < larger.value)

/-- A solver result carries either a solution with its proof or an
unsatisfiability proof. This makes correctness part of the return type. -/
def Answer (puzzle : Puzzle) : Type :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def arafSolver : (puzzle : Puzzle) → Answer puzzle := by
  lynth

def extractSolution (puzzle : Puzzle) : Answer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none

def examplePuzzle : Puzzle :=
  { height := 7
    width := 7
    givens :=
      [ ⟨⟨0, 0⟩, 1⟩,
        ⟨⟨0, 1⟩, 9⟩,
        ⟨⟨0, 4⟩, 8⟩,
        ⟨⟨1, 6⟩, 8⟩,
        ⟨⟨2, 1⟩, 7⟩,
        ⟨⟨2, 4⟩, 9⟩,
        ⟨⟨2, 6⟩, 7⟩,
        ⟨⟨3, 0⟩, 10⟩,
        ⟨⟨3, 3⟩, 1⟩,
        ⟨⟨4, 0⟩, 3⟩,
        ⟨⟨4, 2⟩, 8⟩,
        ⟨⟨4, 6⟩, 6⟩,
        ⟨⟨5, 0⟩, 2⟩,
        ⟨⟨6, 1⟩, 1⟩,
        ⟨⟨6, 5⟩, 1⟩,
        ⟨⟨6, 6⟩, 3⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map fun cell =>
      let root := (answer cell).val
      root.y * puzzle.width + root.x

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [1, 1, 21, 21, 21, 21, 13],
    [21, 21, 21, 13, 13, 13, 13],
    [21, 15, 15, 13, 18, 20, 20],
    [21, 15, 15, 13, 18, 20, 34],
    [15, 15, 30, 30, 18, 20, 34],
    [30, 30, 30, 30, 18, 20, 34],
    [30, 18, 18, 18, 18, 20, 34] ]

def exampleResult : Option (Solution examplePuzzle) :=
  extractSolution examplePuzzle (arafSolver examplePuzzle)

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A nonempty board cannot be partitioned into regions having two clues each
when the entire input has only one clue. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := [⟨⟨0, 0⟩, 1⟩] }

#eval (extractSolution contradictoryPuzzle (arafSolver contradictoryPuzzle)).isNone
#guard (extractSolution contradictoryPuzzle (arafSolver contradictoryPuzzle)).isNone

end FinDomain.Meta.Grilops.Araf
