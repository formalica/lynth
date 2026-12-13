/-
Self-contained high-level encoding of the grilops Cave example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/cave.py
Original puzzle: https://www.gmpuzzles.com/blog/cave-rules-and-info/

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

namespace FinDomain.Grilops.Cave

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List (List Nat)
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

/-- The answer is the finite set of white cave cells. -/
abbrev Solution (puzzle : Puzzle) := Finset puzzle.Cell

def Puzzle.givenAt (puzzle : Puzzle) (p : Point) : Nat :=
  let row := (puzzle.givens[p.y]?).getD []
  (row[p.x]?).getD 0

def OnSegment (a b p : Point) : Prop :=
  (a.y = b.y ∧ p.y = a.y ∧ min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x) ∨
  (a.x = b.x ∧ p.x = a.x ∧ min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y)

def segmentCells (puzzle : Puzzle) (a b : puzzle.Cell) : Finset puzzle.Cell :=
  puzzle.points.attach.toFinset.filter fun p => OnSegment a.val b.val p.val

/-- A cell is visible precisely when its straight segment to the clue stays
inside the cave. This includes the clue cell itself. -/
def visibleCells (puzzle : Puzzle) (cave : Solution puzzle)
    (start : puzzle.Cell) : Finset puzzle.Cell :=
  puzzle.points.attach.toFinset.filter fun finish =>
    (start.val.y = finish.val.y ∨ start.val.x = finish.val.x) ∧
    segmentCells puzzle start finish ⊆ cave

def regionEdges (puzzle : Puzzle) (cave : Solution puzzle) : Finset (Sym2 puzzle.Cell) :=
  (puzzle.points.attach.flatMap fun a =>
    puzzle.points.attach.filterMap fun b =>
      if Adjacent a.val b.val ∧ ((a ∈ cave) ↔ (b ∈ cave)) then
        some (Sym2.mk a b)
      else none).toFinset

def regionGraph (puzzle : Puzzle) (cave : Solution puzzle) : SimpleGraph puzzle.Cell :=
  SimpleGraph.fromEdgeSet (regionEdges puzzle cave : Set (Sym2 puzzle.Cell))

def OnBoundary (puzzle : Puzzle) (p : Point) : Prop :=
  p.y = 0 ∨ p.x = 0 ∨ p.y + 1 = puzzle.height ∨ p.x + 1 = puzzle.width

/-- White cells share a graph component. Every black component meets the
boundary; equality of connected-component classes expresses reachability. -/
def ValidSolution (puzzle : Puzzle) (cave : Solution puzzle) : Prop :=
  puzzle.givens.length = puzzle.height ∧
  (∀ row ∈ puzzle.givens, row.length = puzzle.width) ∧
  (∀ a ∈ cave, ∀ b ∈ cave,
    (regionGraph puzzle cave).connectedComponentMk a =
      (regionGraph puzzle cave).connectedComponentMk b) ∧
  (∀ cell : puzzle.Cell, cell ∉ cave →
    ∃ boundary : puzzle.Cell, boundary ∉ cave ∧ OnBoundary puzzle boundary.val ∧
      (regionGraph puzzle cave).connectedComponentMk cell =
        (regionGraph puzzle cave).connectedComponentMk boundary) ∧
  (∀ cell : puzzle.Cell, puzzle.givenAt cell.val ≠ 0 →
    cell ∈ cave ∧ (visibleCells puzzle cave cell).card = puzzle.givenAt cell.val)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 10
    width := 10
    givens :=
      [ [6, 0, 0, 0, 6, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
    [0, 0, 3, 0, 0, 0, 0, 5, 0, 0],
    [0, 0, 0, 7, 0, 0, 9, 0, 0, 0],
    [0, 5, 0, 0, 3, 0, 0, 0, 0, 5],
    [5, 0, 0, 0, 0, 5, 0, 0, 2, 0],
    [0, 0, 0, 2, 0, 0, 4, 0, 0, 0],
    [0, 0, 7, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [5, 0, 0, 0, 0, 6, 0, 0, 0, 6] ] }

def snapshot (puzzle : Puzzle) (cave : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => if cell ∈ cave then 1 else 0

/-- B = 0, W = 1, from the original unique Python solution. -/
def pythonReference : List (List Nat) :=
  [ [1, 1, 1, 1, 1, 1, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 0, 0, 0, 1, 1, 1, 0],
    [1, 1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 1],
    [1, 1, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 0, 1, 1, 0, 1, 1, 0, 0, 1],
    [1, 1, 1, 0, 0, 0, 1, 1, 0, 1],
    [1, 1, 1, 0, 1, 0, 0, 1, 0, 0],
    [1, 1, 1, 0, 1, 1, 1, 1, 1, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      [1000, 0, 0, 0, 6, 0, 0, 0, 0, 4] :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Cave
