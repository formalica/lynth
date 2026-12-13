/-
Self-contained high-level encoding of the grilops Battleship example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/battleship.py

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Pairwise
import Mathlib.Data.Finset.Card

namespace FinDomain.Grilops.Battleship

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

inductive Axis where
  | horizontal | vertical
deriving DecidableEq, Repr

inductive Segment where
  | water | north | east | south | west | body | single
deriving DecidableEq, Repr

def Segment.code : Segment → Nat
  | .water => 0
  | .north => 1
  | .east => 2
  | .south => 3
  | .west => 4
  | .body => 5
  | .single => 6

structure Ship where
  start : Point
  axis : Axis
  length : Nat
deriving DecidableEq, Repr

def Ship.pointAt (ship : Ship) (offset : Nat) : Point :=
  match ship.axis with
  | .horizontal => ⟨ship.start.y, ship.start.x + offset⟩
  | .vertical => ⟨ship.start.y + offset, ship.start.x⟩

def Ship.cells (ship : Ship) : Finset Point :=
  (Finset.range ship.length).image ship.pointAt

def Ship.symbolAt (ship : Ship) (p : Point) : Segment :=
  if p ∉ ship.cells then .water
  else if ship.length = 1 then .single
  else if p = ship.start then
    match ship.axis with
    | .horizontal => .west
    | .vertical => .north
  else if p = ship.pointAt (ship.length - 1) then
    match ship.axis with
    | .horizontal => .east
    | .vertical => .south
  else .body

structure Clue where
  point : Point
  segment : Segment
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  fleet : Multiset Nat
  rowCounts : List Nat
  colCounts : List Nat
  givens : List Clue

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

/-- An unordered fleet preserves multiplicities of equal-length ships. -/
abbrev Solution (_puzzle : Puzzle) := Multiset Ship

def Touching (a b : Point) : Prop :=
  a.y ≤ b.y + 1 ∧ b.y ≤ a.y + 1 ∧ a.x ≤ b.x + 1 ∧ b.x ≤ a.x + 1

def symbolCodeAt (answer : Multiset Ship) (p : Point) : Nat :=
  (answer.map fun ship => (ship.symbolAt p).code).sum

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  answer.map Ship.length = puzzle.fleet ∧
  (∀ ship ∈ answer, 0 < ship.length ∧ ship.cells ⊆ puzzle.points.toFinset) ∧
  answer.Pairwise (fun a b => ∀ p ∈ a.cells, ∀ q ∈ b.cells, ¬Touching p q) ∧
  puzzle.rowCounts = (List.range puzzle.height).map
    (fun y => (answer.map fun ship => (ship.cells.filter (fun p => p.y = y)).card).sum) ∧
  puzzle.colCounts = (List.range puzzle.width).map
    (fun x => (answer.map fun ship => (ship.cells.filter (fun p => p.x = x)).card).sum) ∧
  (∀ given ∈ puzzle.givens, symbolCodeAt answer given.point = given.segment.code)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 8
    width := 8
    fleet := (([4, 3, 3, 2, 2, 2, 1, 1, 1] : List Nat) : Multiset Nat)
    rowCounts := [1, 5, 1, 5, 0, 3, 2, 2]
    colCounts := [2, 4, 2, 3, 0, 4, 1, 3]
    givens := [ ⟨⟨2, 5⟩, .south⟩, ⟨⟨6, 1⟩, .south⟩, ⟨⟨7, 5⟩, .single⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (List.range puzzle.width).map fun x => symbolCodeAt answer ⟨y, x⟩

/-- Original symbol indices X,N,E,S,W,B,O, from the unique Python solution. -/
def pythonReference : List (List Nat) :=
  [ [0, 0, 0, 0, 0, 1, 0, 0],
    [4, 5, 2, 0, 0, 5, 0, 6],
    [0, 0, 0, 0, 0, 3, 0, 0],
    [4, 5, 5, 2, 0, 0, 0, 6],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 4, 2],
    [0, 3, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 3, 0, 6, 0, 0] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with rowCounts := 9 :: examplePuzzle.rowCounts.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Battleship
