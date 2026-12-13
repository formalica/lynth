/-
Self-contained encoding of the grilops Shikaku example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/shikaku.py
Original puzzle: http://www.nikoli.co.jp/en/puzzles/shikaku.html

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

namespace FinDomain.Grilops.Shikaku

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure AreaClue where
  point : Point
  area : Nat
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List AreaClue
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

/-- Assign each cell the cell that roots its region, matching the original
region IDs, which are the row-major indices of the region roots. -/
abbrev Grid (puzzle : Puzzle) := puzzle.Cell → puzzle.Cell

def regionCells (puzzle : Puzzle) (grid : Grid puzzle)
    (root : puzzle.Cell) : List puzzle.Cell :=
  puzzle.points.attach.filter fun cell => decide (grid cell = root)

def regionSize (puzzle : Puzzle) (grid : Grid puzzle) (root : puzzle.Cell) : Nat :=
  (regionCells puzzle grid root).length

/-- The example passes the minimum and maximum clue areas to RegionConstrainer.
For a clue-free input, allow every nonempty region size up to the board area. -/
def Puzzle.areaBounds (puzzle : Puzzle) : Nat × Nat :=
  match puzzle.givens with
  | [] => (1, puzzle.height * puzzle.width)
  | first :: rest =>
      rest.foldl
        (fun bounds clue => (min bounds.1 clue.area, max bounds.2 clue.area))
        (first.area, first.area)

def insideRectangle (first last middle : Point) : Prop :=
  min first.y last.y ≤ middle.y ∧ middle.y ≤ max first.y last.y ∧
  min first.x last.x ≤ middle.x ∧ middle.x ≤ max first.x last.x

/-- A region contains every board cell in the rectangle between any two of
its cells; this states the rectangular-region condition directly. -/
def RectangularRegion
    (puzzle : Puzzle) (grid : Grid puzzle) (root : puzzle.Cell) : Prop :=
  ∀ a b c : puzzle.Cell,
    grid a = root → grid b = root →
    insideRectangle a.val b.val c.val → grid c = root

def ValidSolution (puzzle : Puzzle) (grid : Grid puzzle) : Prop :=
  (∀ cell : puzzle.Cell, grid (grid cell) = grid cell) ∧
  (∀ root : puzzle.Cell, grid root = root →
    puzzle.areaBounds.1 ≤ regionSize puzzle grid root ∧
    regionSize puzzle grid root ≤ puzzle.areaBounds.2 ∧
    RectangularRegion puzzle grid root) ∧
  (∀ clue ∈ puzzle.givens, ∃ root : puzzle.Cell,
    root.val = clue.point ∧ grid root = root ∧
    regionSize puzzle grid root = clue.area)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Grid puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Grid puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Grid puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 7
    width := 7
    givens :=
      [ ⟨⟨0, 4⟩, 4⟩,
        ⟨⟨1, 0⟩, 8⟩,
        ⟨⟨2, 0⟩, 2⟩,
        ⟨⟨2, 2⟩, 2⟩,
        ⟨⟨2, 3⟩, 3⟩,
        ⟨⟨2, 6⟩, 3⟩,
        ⟨⟨4, 0⟩, 3⟩,
        ⟨⟨4, 3⟩, 9⟩,
        ⟨⟨4, 4⟩, 2⟩,
        ⟨⟨4, 6⟩, 4⟩,
        ⟨⟨5, 6⟩, 6⟩,
        ⟨⟨6, 2⟩, 3⟩ ] }

def snapshot (puzzle : Puzzle) (grid : Grid puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun p => decide (p.val.y = y)).map fun cell =>
      let root := (grid cell).val
      root.y * puzzle.width + root.x

/-- Captured root IDs from the original Python example's unique solution. -/
def pythonReference : List (List Nat) :=
  [ [7, 7, 7, 7, 4, 4, 20],
    [7, 7, 7, 7, 4, 4, 20],
    [14, 16, 16, 17, 17, 17, 20],
    [14, 31, 31, 31, 32, 34, 34],
    [28, 31, 31, 31, 32, 34, 34],
    [28, 31, 31, 31, 41, 41, 41],
    [28, 44, 44, 44, 41, 41, 41] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Grid examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A region of area 50 cannot fit inside a 49-cell board. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      ⟨⟨0, 4⟩, 50⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Shikaku
