/-
Self-contained encoding of the grilops Akari example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/akari.py
Original puzzle: https://en.wikipedia.org/wiki/Light_Up_(puzzle)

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

namespace FinDomain.Grilops.Akari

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

inductive Symbol where
  | black | empty | light
deriving DecidableEq, Repr

structure BlackCell where
  point : Point
  lightCount : Option Nat
deriving Repr

structure Puzzle where
  board : Rectangle
  blackCells : List BlackCell
deriving Repr

abbrev Grid (puzzle : Puzzle) := puzzle.board.Cell → Symbol

def Puzzle.blackCellAt (puzzle : Puzzle) (p : Point) : Option BlackCell :=
  puzzle.blackCells.find? fun given => decide (given.point = p)

/-- Start beyond the current cell, look in all four directions, and stop at
the first black cell, exactly as in the source sightline calls. -/
def visibleLightCount (puzzle : Puzzle) (grid : Grid puzzle) (p : Point) : Nat :=
  (directions.map fun direction =>
    let visible := (puzzle.board.sightline (p.translate direction) direction).takeWhile
      fun cell => decide (grid cell ≠ .black)
    (visible.filter fun cell => decide (grid cell = .light)).length).sum

def ValidSolution (puzzle : Puzzle) (grid : Grid puzzle) : Prop :=
  ∀ cell : puzzle.board.Cell,
    match puzzle.blackCellAt cell.val with
    | some given =>
        grid cell = .black ∧
        ∀ count, given.lightCount = some count →
          ((puzzle.board.neighbors cell.val).filter
            fun neighbor => decide (grid neighbor = .light)).length = count
    | none =>
        grid cell ≠ .black ∧
        if grid cell = .light then visibleLightCount puzzle grid cell.val = 0
        else 0 < visibleLightCount puzzle grid cell.val

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Grid puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Grid puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Grid puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { board := ⟨10, 10⟩
    blackCells :=
      [ ⟨⟨0, 0⟩, none⟩,
        ⟨⟨0, 3⟩, none⟩,
        ⟨⟨0, 9⟩, none⟩,
        ⟨⟨1, 7⟩, none⟩,
        ⟨⟨2, 1⟩, some 3⟩,
        ⟨⟨2, 6⟩, some 0⟩,
        ⟨⟨3, 2⟩, some 2⟩,
        ⟨⟨3, 5⟩, none⟩,
        ⟨⟨3, 9⟩, some 1⟩,
        ⟨⟨4, 3⟩, some 1⟩,
        ⟨⟨4, 4⟩, some 0⟩,
        ⟨⟨4, 5⟩, none⟩,
        ⟨⟨5, 4⟩, some 1⟩,
        ⟨⟨5, 5⟩, none⟩,
        ⟨⟨5, 6⟩, none⟩,
        ⟨⟨6, 0⟩, none⟩,
        ⟨⟨6, 4⟩, some 2⟩,
        ⟨⟨6, 7⟩, some 2⟩,
        ⟨⟨7, 3⟩, none⟩,
        ⟨⟨7, 8⟩, none⟩,
        ⟨⟨8, 2⟩, some 1⟩,
        ⟨⟨9, 0⟩, some 0⟩,
        ⟨⟨9, 6⟩, some 1⟩,
        ⟨⟨9, 9⟩, some 0⟩ ] }

/-- Match the source symbol indices: BLACK = 0, EMPTY = 1, LIGHT = 2. -/
def Symbol.code : Symbol → Nat
  | .black => 0
  | .empty => 1
  | .light => 2

def snapshot (puzzle : Puzzle) (grid : Grid puzzle) : List (List Nat) :=
  (List.range puzzle.board.height).map fun y =>
    ((puzzle.board.points.attach.filter fun p => decide (p.val.y = (y : Int))).map
      fun cell => (grid cell).code)

/-- Captured from the original Python example, which reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [0, 2, 1, 0, 2, 1, 1, 1, 1, 0],
    [1, 1, 1, 2, 1, 1, 1, 0, 1, 1],
    [2, 0, 2, 1, 1, 1, 0, 1, 1, 2],
    [1, 2, 0, 1, 1, 0, 1, 1, 1, 0],
    [1, 1, 1, 0, 0, 0, 2, 1, 1, 1],
    [1, 1, 1, 2, 0, 0, 0, 2, 1, 1],
    [0, 1, 2, 1, 0, 2, 1, 0, 2, 1],
    [2, 1, 1, 0, 2, 1, 1, 1, 0, 2],
    [1, 1, 0, 1, 1, 1, 1, 1, 2, 1],
    [0, 1, 2, 1, 1, 1, 0, 2, 1, 0] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Grid examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A numbered corner cannot have five adjacent lights. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with blackCells := examplePuzzle.blackCells.map fun given =>
      if given.point = ⟨0, 0⟩ then { given with lightCount := some 5 } else given }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Akari
