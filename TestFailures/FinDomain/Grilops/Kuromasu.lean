/-
Self-contained encoding of the grilops Kuromasu example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/kuromasu.py
Original puzzle: https://en.wikipedia.org/wiki/Kuromasu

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

namespace FinDomain.Grilops.Kuromasu

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

structure Vector where
  dy : Int
  dx : Int
deriving Repr

def Point.translate (p : Point) (v : Vector) : Point :=
  ⟨p.y + v.dy, p.x + v.dx⟩

def directions : List Vector := [⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩]

structure Rectangle where
  height : Nat
  width : Nat
deriving Repr

def Rectangle.points (board : Rectangle) : List Point :=
  (List.range board.height).flatMap fun y =>
    (List.range board.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Rectangle.Cell (board : Rectangle) := { p : Point // p ∈ board.points }

def Rectangle.cellAt (board : Rectangle) (p : Point) : Option board.Cell :=
  if hp : p ∈ board.points then some ⟨p, hp⟩ else none

def Rectangle.neighbors (board : Rectangle) (p : Point) : List board.Cell :=
  directions.filterMap fun direction => board.cellAt (p.translate direction)

def Rectangle.sightline
    (board : Rectangle) (start : Point) (direction : Vector) : List board.Cell :=
  let rec walk (remaining : Nat) (p : Point) : List board.Cell :=
    match remaining with
    | 0 => []
    | n + 1 =>
      if hp : p ∈ board.points then
        ⟨p, hp⟩ :: walk n (p.translate direction)
      else
        []
  walk board.points.length start

inductive Color where
  | black | white
deriving DecidableEq, Repr

structure NumberClue where
  point : Point
  visible : Nat
deriving Repr

structure Puzzle where
  board : Rectangle
  givens : List NumberClue
deriving Repr

abbrev Grid (puzzle : Puzzle) := puzzle.board.Cell → Color

/-- Sightlines exclude the starting cell and stop at the first black cell.
The clue's own white cell contributes one. -/
def visibleWhiteCount (puzzle : Puzzle) (grid : Grid puzzle) (p : Point) : Nat :=
  1 + (directions.map fun direction =>
    ((puzzle.board.sightline (p.translate direction) direction).takeWhile
      fun cell => decide (grid cell = .white)).length).sum

/-- Connectivity is expressed by white-cell paths. The source RegionConstrainer
supplies a spanning tree witnessing the same connectivity property. -/
inductive WhitePath (puzzle : Puzzle) (grid : Grid puzzle) :
    puzzle.board.Cell → puzzle.board.Cell → Prop
  | stay (cell : puzzle.board.Cell) (white : grid cell = .white) :
      WhitePath puzzle grid cell cell
  | extend {start current next : puzzle.board.Cell}
      (path : WhitePath puzzle grid start current)
      (neighbor : next ∈ puzzle.board.neighbors current.val)
      (white : grid next = .white) :
      WhitePath puzzle grid start next

def ValidSolution (puzzle : Puzzle) (grid : Grid puzzle) : Prop :=
  (∀ clue ∈ puzzle.givens, ∃ cell : puzzle.board.Cell,
    cell.val = clue.point ∧ grid cell = .white ∧
    visibleWhiteCount puzzle grid cell.val = clue.visible) ∧
  (∀ cell : puzzle.board.Cell, grid cell = .black →
    ∀ neighbor ∈ puzzle.board.neighbors cell.val, grid neighbor = .white) ∧
  (∀ a b : puzzle.board.Cell, grid a = .white → grid b = .white →
    WhitePath puzzle grid a b)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Grid puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Grid puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Grid puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { board := ⟨11, 11⟩
    givens :=
      [ ⟨⟨0, 2⟩, 9⟩,
        ⟨⟨0, 8⟩, 8⟩,
        ⟨⟨1, 8⟩, 7⟩,
        ⟨⟨2, 4⟩, 12⟩,
        ⟨⟨2, 10⟩, 16⟩,
        ⟨⟨3, 0⟩, 9⟩,
        ⟨⟨4, 1⟩, 10⟩,
        ⟨⟨5, 2⟩, 12⟩,
        ⟨⟨5, 4⟩, 8⟩,
        ⟨⟨5, 6⟩, 11⟩,
        ⟨⟨5, 8⟩, 3⟩,
        ⟨⟨6, 9⟩, 3⟩,
        ⟨⟨7, 10⟩, 3⟩,
        ⟨⟨8, 0⟩, 7⟩,
        ⟨⟨8, 6⟩, 2⟩,
        ⟨⟨9, 2⟩, 7⟩,
        ⟨⟨10, 2⟩, 2⟩,
        ⟨⟨10, 8⟩, 5⟩ ] }

/-- Match the original indices B = 0, W = 1. -/
def Color.code : Color → Nat
  | .black => 0
  | .white => 1

def snapshot (puzzle : Puzzle) (grid : Grid puzzle) : List (List Nat) :=
  (List.range puzzle.board.height).map fun y =>
    (puzzle.board.points.attach.filter fun p => decide (p.val.y = (y : Int))).map
      fun cell => (grid cell).code

/-- Captured from the original Python example, which reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1],
    [1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1],
    [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0],
    [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Grid examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A white numbered cell always sees at least itself. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      ⟨⟨0, 2⟩, 0⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Kuromasu
