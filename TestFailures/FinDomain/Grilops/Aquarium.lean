/-
Self-contained encoding of the grilops Aquarium example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/aquarium.py

The translated grilops example is distributed under the following license:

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

namespace FinDomain.Grilops.Aquarium

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

inductive Fill where
  | water | air
deriving DecidableEq, Repr

structure Puzzle where
  regions : List (List Char)
  rowClues : List Nat
  colClues : List Nat
deriving Repr

def Puzzle.height (puzzle : Puzzle) : Nat := puzzle.regions.length
def Puzzle.width (puzzle : Puzzle) : Nat := puzzle.colClues.length

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }
abbrev Grid (puzzle : Puzzle) := puzzle.Cell → Fill

def Puzzle.regionAt (puzzle : Puzzle) (p : Point) : Option Char :=
  (puzzle.regions[p.y]?).bind fun regionRow => regionRow[p.x]?

def rowWaterCount (puzzle : Puzzle) (grid : Grid puzzle) (y : Nat) : Nat :=
  (puzzle.points.attach.filter fun cell =>
    decide (cell.val.y = y ∧ grid cell = .water)).length

def colWaterCount (puzzle : Puzzle) (grid : Grid puzzle) (x : Nat) : Nat :=
  (puzzle.points.attach.filter fun cell =>
    decide (cell.val.x = x ∧ grid cell = .water)).length

/-- Row and column totals, equal water levels within each row of an aquarium,
and propagation to that aquarium's cells in the immediately following row. -/
def ValidSolution (puzzle : Puzzle) (grid : Grid puzzle) : Prop :=
  (∀ regionRow ∈ puzzle.regions, regionRow.length = puzzle.width) ∧
  puzzle.rowClues = (List.range puzzle.height).map (rowWaterCount puzzle grid) ∧
  puzzle.colClues = (List.range puzzle.width).map (colWaterCount puzzle grid) ∧
  (∀ a b : puzzle.Cell,
    a.val.y = b.val.y →
    puzzle.regionAt a.val = puzzle.regionAt b.val →
    grid a = grid b) ∧
  (∀ a b : puzzle.Cell,
    b.val.y = a.val.y + 1 →
    puzzle.regionAt a.val = puzzle.regionAt b.val →
    grid a = .water → grid b = .water)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Grid puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Grid puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Grid puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { regions := ["ABBCCD", "ABBEED", "FFGGHI", "JKLLMI", "NKOPMQ", "NNOPRR"].map
      String.toList
    rowClues := [3, 5, 2, 5, 3, 4]
    colClues := [3, 2, 4, 5, 4, 4] }

/-- The original symbol indices are B (water) = 0 and W (air) = 1. -/
def Fill.code : Fill → Nat
  | .water => 0
  | .air => 1

def snapshot (puzzle : Puzzle) (grid : Grid puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun p => decide (p.val.y = y)).map
      fun cell => (grid cell).code

/-- Captured from the original Python example, which reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [1, 1, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 1, 1],
    [0, 1, 0, 0, 0, 0],
    [0, 1, 1, 1, 0, 0],
    [0, 0, 0, 0, 1, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Grid examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A six-cell row cannot contain seven water cells. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with rowClues := 7 :: examplePuzzle.rowClues.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Aquarium
