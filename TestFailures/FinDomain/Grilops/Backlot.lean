/-
Self-contained high-level encoding of Backlot.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/backlot.py
Original puzzle: Backlot, 2020 MIT Mystery Hunt.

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
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Function.Iterate

namespace FinDomain.Grilops.Backlot

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def Point.sub (a b : Point) : Point := ⟨a.y - b.y, a.x - b.x⟩

inductive Direction where
  | north | east | south | west
deriving DecidableEq, Repr

def directions : List Direction := [.north, .east, .south, .west]

def Direction.vector : Direction → Point
  | .north => ⟨-1, 0⟩ | .east => ⟨0, 1⟩
  | .south => ⟨1, 0⟩ | .west => ⟨0, -1⟩

def Direction.opposite : Direction → Direction
  | .north => .south | .east => .west | .south => .north | .west => .east

def directionBetween (a b : Point) : Option Direction :=
  directions.find? fun direction => decide (b = a.add direction.vector)

structure CellInfo where
  exits : Finset Direction
  mandatory : Bool

structure Layout where
  height : Nat
  width : Nat
  cells : Array (Array CellInfo)
  studios : List Point
  gates : List (Direction × Point)
  rowCounts : List (Option Nat)
  colCounts : List (Option Nat)
  extracts : List (Direction × List Nat)
  finalExtract : List Nat

def Layout.points (layout : Layout) : List Point :=
  (List.range layout.height).flatMap fun y =>
    (List.range layout.width).map fun x => ⟨(y : Int), (x : Int)⟩

def Layout.infoAt (layout : Layout) (p : Point) : CellInfo :=
  ((layout.cells[p.y.toNat]?).bind fun row => row[p.x.toNat]?).getD ⟨∅, false⟩

structure Request where
  start : Point
  finish : Point
  minStudios : Nat
deriving Repr

structure Puzzle where
  layout : Layout
  request : Request

/-- The source enumerates every valid simple path, rather than choosing one. -/
abbrev Solution (_puzzle : Puzzle) := Finset (List Point)

def ValidPath (puzzle : Puzzle) (path : List Point) : Prop :=
  2 ≤ path.length ∧ path.Nodup ∧
  (∀ p ∈ path, p ∈ puzzle.layout.points) ∧
  path.head? = some puzzle.request.start ∧
  path.getLast? = some puzzle.request.finish ∧
  puzzle.request.start ∈ puzzle.layout.gates.map Prod.snd ∧
  puzzle.request.finish ∈ puzzle.layout.gates.map Prod.snd ∧
  (∀ edge ∈ path.zip path.tail, ∃ direction ∈ (puzzle.layout.infoAt edge.1).exits,
    edge.2 = edge.1.add direction.vector ∧
    direction.opposite ∈ (puzzle.layout.infoAt edge.2).exits) ∧
  (∀ p ∈ puzzle.layout.points, (puzzle.layout.infoAt p).mandatory = true → p ∈ path) ∧
  puzzle.request.minStudios ≤
    (puzzle.layout.studios.filter fun p => decide (p ∈ path)).length ∧
  (∀ given ∈ puzzle.layout.rowCounts.zipIdx, ∀ count, given.1 = some count →
    path.countP (fun p => decide (p.y = (given.2 : Int))) = count) ∧
  (∀ given ∈ puzzle.layout.colCounts.zipIdx, ∀ count, given.1 = some count →
    path.countP (fun p => decide (p.x = (given.2 : Int))) = count)

/-- For one request, provide a valid path or prove that every path is invalid. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { path : List Point // ValidPath puzzle path } ⊕'
    (∀ path : List Point, ¬ValidPath puzzle path)

def instanceIsSat (puzzle : Puzzle) : InstanceAnswer puzzle → Bool
  | .inl _ => true
  | .inr _ => false


def exampleLayout : Layout :=
  { height := 9, width := 9
    cells :=
      #[#[⟨{.east, .south}, false⟩, ⟨{.east, .west}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.south, .west}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.east, .west}, false⟩, ⟨{.south, .west}, false⟩],
      #[⟨{.north, .east, .south}, false⟩, ⟨{.east, .west}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.north, .east, .south, .west}, true⟩, ⟨{.north, .south, .west}, false⟩, ⟨{.east, .south}, false⟩, ⟨{.north, .south, .west}, false⟩],
      #[⟨{.north, .east, .south}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.south, .west}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.north, .east, .west}, true⟩, ⟨{.north, .south, .west}, false⟩],
      #[⟨{.north, .south}, false⟩, ⟨{.north, .south}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.north, .south, .west}, false⟩, ⟨{.north, .south}, false⟩, ⟨{.north, .south}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.north, .west}, false⟩],
      #[⟨{.north, .south, .west}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.north, .south, .west}, true⟩, ⟨{.north, .east}, false⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.north, .south, .west}, true⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.east, .south, .west}, false⟩],
      #[⟨{.north, .east, .south}, false⟩, ⟨{.north, .south, .west}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.east, .south, .west}, true⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.north, .south, .west}, false⟩, ⟨{.east, .south}, false⟩, ⟨{.north, .south, .west}, false⟩],
      #[⟨{.north, .south}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.north, .east, .south, .west}, true⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.north, .south, .west}, false⟩],
      #[⟨{.north, .east, .south}, true⟩, ⟨{.north, .west}, false⟩, ⟨{.north, .east, .south}, false⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.east, .west}, false⟩, ⟨{.north, .east, .south, .west}, false⟩, ⟨{.east, .south, .west}, true⟩, ⟨{.north, .east, .south, .west}, true⟩, ⟨{.north, .south, .west}, false⟩],
      #[⟨{.north, .east}, false⟩, ⟨{.east, .west}, false⟩, ⟨{.north, .west}, false⟩, ⟨{.north, .east}, false⟩, ⟨{.east, .south, .west}, false⟩, ⟨{.north, .east, .west}, false⟩, ⟨{.north, .east, .west}, true⟩, ⟨{.north, .east, .west}, true⟩, ⟨{.north, .west}, false⟩]]
    studios := [⟨5, 4⟩, ⟨6, 5⟩]
    gates := [(.north, ⟨0, 4⟩), (.east, ⟨4, 8⟩), (.south, ⟨8, 4⟩), (.west, ⟨4, 0⟩)]
    rowCounts := [some 5, some 7, some 8, none, none, none, some 6, some 6, some 5]
    colCounts := [some 6, some 6, some 6, none, none, none, some 7, some 7, some 6]
    extracts := [(.north, [5, 19, 20, 27, 28]), (.east, [4, 6, 8, 16, 18, 27, 29]), (.west, [4, 8, 10, 15, 24, 29]), (.south, [4, 8, 9, 20, 36])]
    finalExtract := [28, 31, 50] }

def request_northEastToEast : Request := ⟨⟨0, 4⟩, ⟨4, 8⟩, 1⟩

def puzzle_northEastToEast : Puzzle := ⟨exampleLayout, request_northEastToEast⟩

def request_eastToWest : Request := ⟨⟨4, 8⟩, ⟨4, 0⟩, 0⟩

def puzzle_eastToWest : Puzzle := ⟨exampleLayout, request_eastToWest⟩

def request_eastToSouth : Request := ⟨⟨4, 8⟩, ⟨8, 4⟩, 0⟩

def puzzle_eastToSouth : Puzzle := ⟨exampleLayout, request_eastToSouth⟩

def request_westToSouth : Request := ⟨⟨4, 0⟩, ⟨8, 4⟩, 0⟩

def puzzle_westToSouth : Puzzle := ⟨exampleLayout, request_westToSouth⟩

def request_northToSouth : Request := ⟨⟨0, 4⟩, ⟨8, 4⟩, 0⟩

def puzzle_northToSouth : Puzzle := ⟨exampleLayout, request_northToSouth⟩

def request_northToWest : Request := ⟨⟨0, 4⟩, ⟨4, 0⟩, 0⟩

def puzzle_northToWest : Puzzle := ⟨exampleLayout, request_northToWest⟩

def request_westToNorth : Request := ⟨⟨4, 0⟩, ⟨0, 4⟩, 0⟩

def puzzle_westToNorth : Puzzle := ⟨exampleLayout, request_westToNorth⟩

def request_southToEast : Request := ⟨⟨8, 4⟩, ⟨4, 8⟩, 0⟩

def puzzle_southToEast : Puzzle := ⟨exampleLayout, request_southToEast⟩

def exampleRequests : List Request :=
  [request_northEastToEast, request_eastToWest, request_eastToSouth, request_westToSouth, request_northToSouth, request_northToWest, request_westToNorth, request_southToEast]

def exampleProblems : List Puzzle :=
  [puzzle_northEastToEast, puzzle_eastToWest, puzzle_eastToSouth, puzzle_westToSouth, puzzle_northToSouth, puzzle_northToWest, puzzle_westToNorth, puzzle_southToEast]

def answer_northEastToEast : InstanceAnswer puzzle_northEastToEast := by
  lynth

def answer_eastToWest : InstanceAnswer puzzle_eastToWest := by
  lynth

def answer_eastToSouth : InstanceAnswer puzzle_eastToSouth := by
  lynth

def answer_westToSouth : InstanceAnswer puzzle_westToSouth := by
  lynth

def answer_northToSouth : InstanceAnswer puzzle_northToSouth := by
  lynth

def answer_northToWest : InstanceAnswer puzzle_northToWest := by
  lynth

def answer_westToNorth : InstanceAnswer puzzle_westToNorth := by
  lynth

def answer_southToEast : InstanceAnswer puzzle_southToEast := by
  lynth

def exampleAnswerFlags : List Bool :=
  [instanceIsSat puzzle_northEastToEast answer_northEastToEast, instanceIsSat puzzle_eastToWest answer_eastToWest, instanceIsSat puzzle_eastToSouth answer_eastToSouth, instanceIsSat puzzle_westToSouth answer_westToSouth, instanceIsSat puzzle_northToSouth answer_northToSouth, instanceIsSat puzzle_northToWest answer_northToWest, instanceIsSat puzzle_westToNorth answer_westToNorth, instanceIsSat puzzle_southToEast answer_southToEast]

#eval exampleAnswerFlags

#guard exampleAnswerFlags = [true, true, true, false, true, true, false, true]

def pythonReferencePaths : List (Finset (List Point)) :=
  [([[⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨3, 6⟩, ⟨3, 7⟩, ⟨4, 7⟩, ⟨4, 6⟩, ⟨5, 6⟩, ⟨5, 5⟩, ⟨5, 4⟩, ⟨5, 3⟩, ⟨5, 2⟩, ⟨4, 2⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨3, 4⟩, ⟨4, 4⟩, ⟨4, 5⟩, ⟨3, 5⟩, ⟨2, 5⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨8, 1⟩, ⟨8, 2⟩, ⟨7, 2⟩, ⟨7, 3⟩, ⟨6, 3⟩, ⟨6, 4⟩, ⟨6, 5⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨8, 6⟩, ⟨8, 7⟩, ⟨7, 7⟩, ⟨6, 7⟩, ⟨6, 8⟩, ⟨5, 8⟩, ⟨4, 8⟩], [⟨0, 4⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨8, 1⟩, ⟨8, 2⟩, ⟨7, 2⟩, ⟨7, 3⟩, ⟨6, 3⟩, ⟨5, 3⟩, ⟨5, 2⟩, ⟨4, 2⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨3, 4⟩, ⟨4, 4⟩, ⟨4, 5⟩, ⟨3, 5⟩, ⟨2, 5⟩, ⟨1, 5⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨3, 6⟩, ⟨3, 7⟩, ⟨4, 7⟩, ⟨4, 6⟩, ⟨5, 6⟩, ⟨5, 5⟩, ⟨5, 4⟩, ⟨6, 4⟩, ⟨6, 5⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨8, 6⟩, ⟨8, 7⟩, ⟨7, 7⟩, ⟨6, 7⟩, ⟨6, 8⟩, ⟨5, 8⟩, ⟨4, 8⟩], [⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨3, 6⟩, ⟨3, 7⟩, ⟨4, 7⟩, ⟨4, 6⟩, ⟨5, 6⟩, ⟨5, 5⟩, ⟨4, 5⟩, ⟨3, 5⟩, ⟨2, 5⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨8, 1⟩, ⟨8, 2⟩, ⟨7, 2⟩, ⟨7, 3⟩, ⟨6, 3⟩, ⟨5, 3⟩, ⟨5, 2⟩, ⟨4, 2⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨3, 4⟩, ⟨4, 4⟩, ⟨5, 4⟩, ⟨6, 4⟩, ⟨6, 5⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨8, 6⟩, ⟨8, 7⟩, ⟨7, 7⟩, ⟨6, 7⟩, ⟨6, 8⟩, ⟨5, 8⟩, ⟨4, 8⟩]] : List (List Point)).toFinset, ([] : List (List Point)).toFinset, ([[⟨4, 8⟩, ⟨4, 7⟩, ⟨4, 6⟩, ⟨3, 6⟩, ⟨3, 7⟩, ⟨3, 8⟩, ⟨2, 8⟩, ⟨1, 8⟩, ⟨1, 7⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨2, 5⟩, ⟨1, 5⟩, ⟨0, 5⟩, ⟨0, 4⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 3⟩, ⟨3, 2⟩, ⟨4, 2⟩, ⟨4, 1⟩, ⟨5, 1⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨7, 1⟩, ⟨6, 1⟩, ⟨6, 2⟩, ⟨6, 3⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨4, 4⟩, ⟨4, 5⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨6, 6⟩, ⟨6, 7⟩, ⟨7, 7⟩, ⟨7, 8⟩, ⟨8, 8⟩, ⟨8, 7⟩, ⟨8, 6⟩, ⟨7, 6⟩, ⟨7, 5⟩, ⟨8, 5⟩, ⟨8, 4⟩]] : List (List Point)).toFinset, ([[⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨7, 1⟩, ⟨6, 1⟩, ⟨6, 2⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨6, 3⟩, ⟨6, 4⟩, ⟨5, 4⟩, ⟨5, 5⟩, ⟨4, 5⟩, ⟨4, 4⟩, ⟨3, 4⟩, ⟨2, 4⟩, ⟨2, 3⟩, ⟨3, 3⟩, ⟨3, 2⟩, ⟨4, 2⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨1, 6⟩, ⟨1, 5⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨2, 8⟩, ⟨3, 8⟩, ⟨3, 7⟩, ⟨3, 6⟩, ⟨4, 6⟩, ⟨4, 7⟩, ⟨4, 8⟩, ⟨5, 8⟩, ⟨5, 7⟩, ⟨6, 7⟩, ⟨7, 7⟩, ⟨7, 8⟩, ⟨8, 8⟩, ⟨8, 7⟩, ⟨8, 6⟩, ⟨7, 6⟩, ⟨7, 5⟩, ⟨8, 5⟩, ⟨8, 4⟩]] : List (List Point)).toFinset, ([] : List (List Point)).toFinset, ([[⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨2, 5⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨3, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 3⟩, ⟨4, 3⟩, ⟨4, 4⟩, ⟨4, 5⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨4, 6⟩, ⟨3, 6⟩, ⟨3, 7⟩, ⟨4, 7⟩, ⟨4, 8⟩, ⟨5, 8⟩, ⟨6, 8⟩, ⟨6, 7⟩, ⟨7, 7⟩, ⟨8, 7⟩, ⟨8, 6⟩, ⟨7, 6⟩, ⟨7, 5⟩, ⟨8, 5⟩, ⟨8, 4⟩, ⟨8, 3⟩, ⟨7, 3⟩, ⟨6, 3⟩, ⟨5, 3⟩, ⟨5, 2⟩, ⟨6, 2⟩, ⟨6, 1⟩, ⟨7, 1⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩]] : List (List Point)).toFinset, ([[⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨7, 1⟩, ⟨6, 1⟩, ⟨6, 2⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨6, 3⟩, ⟨7, 3⟩, ⟨8, 3⟩, ⟨8, 4⟩, ⟨8, 5⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨8, 6⟩, ⟨8, 7⟩, ⟨7, 7⟩, ⟨6, 7⟩, ⟨6, 8⟩, ⟨5, 8⟩, ⟨4, 8⟩, ⟨4, 7⟩, ⟨3, 7⟩, ⟨3, 6⟩, ⟨4, 6⟩, ⟨5, 6⟩, ⟨5, 5⟩, ⟨4, 5⟩, ⟨4, 4⟩, ⟨4, 3⟩, ⟨3, 3⟩, ⟨2, 3⟩, ⟨2, 2⟩, ⟨3, 2⟩, ⟨4, 2⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨2, 8⟩, ⟨1, 8⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 4⟩]] : List (List Point)).toFinset, ([[⟨8, 4⟩, ⟨8, 5⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨8, 6⟩, ⟨8, 7⟩, ⟨8, 8⟩, ⟨7, 8⟩, ⟨7, 7⟩, ⟨6, 7⟩, ⟨6, 6⟩, ⟨5, 6⟩, ⟨5, 5⟩, ⟨4, 5⟩, ⟨4, 4⟩, ⟨5, 4⟩, ⟨5, 3⟩, ⟨6, 3⟩, ⟨6, 2⟩, ⟨6, 1⟩, ⟨7, 1⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨2, 3⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨1, 5⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨1, 7⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨3, 8⟩, ⟨3, 7⟩, ⟨3, 6⟩, ⟨4, 6⟩, ⟨4, 7⟩, ⟨4, 8⟩]] : List (List Point)).toFinset]


def studioMoves (layout : Layout) (path : List Point) : List (Direction × Direction) :=
  layout.studios.filterMap fun studio =>
    match path.zipIdx.find? (fun entry => decide (entry.1 = studio)) with
    | some (_, i + 1) =>
      match path[i]?, path[i + 2]? with
      | some before, some after =>
        match directionBetween studio before, directionBetween studio after with
        | some a, some b => some (a, b)
        | _, _ => none
      | _, _ => none
    | _ => none

def Layout.gateAt (layout : Layout) (direction : Direction) : Point :=
  ((layout.gates.find? fun gate => decide (gate.1 = direction)).map Prod.snd).getD ⟨-1, -1⟩

def query (layout : Layout) (a b : Direction) (minimum : Nat) : Puzzle :=
  ⟨layout, ⟨layout.gateAt a, layout.gateAt b, minimum⟩⟩

/-- Studio legality asks whether each corresponding gate-pair request has a path. -/
def acceptable (layout : Layout) (solve : (puzzle : Puzzle) → Solution puzzle)
    (path : List Point) : Bool :=
  (studioMoves layout path).all fun (a, b) => !(solve (query layout a b 0)).isEmpty

def pickPath (layout : Layout) (solve : (puzzle : Puzzle) → Solution puzzle)
    (a b : Direction) (minimum : Nat) : Option (List Point) :=
  (solve (query layout a b minimum)).toList.find? (acceptable layout solve)

def extractionPoints (path : List Point) (indices : List Nat) : Finset Point :=
  (indices.filterMap fun index => path[index - 1]?).toFinset

/-- The queue in the source is a reachability computation on finite gate-pair
states. A closure over that finite graph gives the same extraction union and
terminates even if a later puzzle has a repeated gate transition. -/
def extraction (layout : Layout) (solve : (puzzle : Puzzle) → Solution puzzle)
    (initial : List (Direction × Direction)) : Finset Point :=
  let rec findFinal : List ((Direction × Direction) × Nat) →
      Option (Nat × (Direction × Direction) × List Point)
    | [] => none
    | (gatePair, index) :: rest =>
      match pickPath layout solve gatePair.1 gatePair.2 1 with
      | some path => some (index, gatePair, path)
      | none => findFinal rest
  match findFinal initial.zipIdx with
  | none => ∅
  | some (index, gatePair, path) =>
    let gateDirections := (layout.gates.map Prod.fst).toFinset
    let states := gateDirections.product gateDirections
    let children := fun pair : Direction × Direction =>
      ((pickPath layout solve pair.1 pair.2 0).map
        (fun p => (studioMoves layout p).toFinset)).getD ∅
    let seeds := ((initial.drop (index + 1)) ++ studioMoves layout path).toFinset
    let expand := fun visited : Finset (Direction × Direction) =>
      visited ∪ visited.biUnion children
    let reached := (expand^[states.card]) seeds
    let normalIndices := fun direction =>
      ((layout.extracts.find? fun entry => decide (entry.1 = direction)).map Prod.snd).getD []
    let finalPoints := extractionPoints path (normalIndices gatePair.2 ++ layout.finalExtract)
    finalPoints ∪ reached.biUnion (fun pair =>
      ((pickPath layout solve pair.1 pair.2 0).map
        (fun p => extractionPoints p (normalIndices pair.2))).getD ∅)

def extractionImage (layout : Layout) (selected : Finset Point) : List String :=
  (List.range layout.height).map fun y =>
    String.ofList ((List.range layout.width).map fun x =>
      if (⟨(y : Int), (x : Int)⟩ : Point) ∈ selected then '█' else ' ')

def exampleInitial : List (Direction × Direction) :=
  [(.north, .east), (.north, .south), (.north, .west)]

def pythonExtraction : List String :=
  [" █     █ ", "███   ███", " █ ███ █ ", "  █████  ", "  █ █ █  ", "  █████  ", " █ █ █ █ ", "███   ███", " █     █ "]


def contradictoryPuzzle : Puzzle :=
  ⟨exampleLayout, ⟨⟨0, 4⟩, ⟨4, 8⟩, 3⟩⟩


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval instanceIsSat contradictoryPuzzle contradictoryAnswer = false
#guard instanceIsSat contradictoryPuzzle contradictoryAnswer = false

end FinDomain.Grilops.Backlot
