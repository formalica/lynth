/-
Self-contained high-level encoding of the grilops Heyawake example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/heyawake.py
Original puzzle: http://www.nikoli.co.jp/en/puzzles/heyawake.html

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

namespace FinDomain.Grilops.Heyawake

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  height : Nat
  width : Nat
  regions : List (List Char)
  roomCounts : List (Char × Nat)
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

def Puzzle.regionAt (puzzle : Puzzle) (p : Point) : Option Char :=
  (puzzle.regions[p.y]?).bind fun row => row[p.x]?

def Puzzle.rooms (puzzle : Puzzle) : List Char :=
  puzzle.regions.flatten.eraseDups

/-- True means shaded. -/
abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Bool

/-- Count shaded cells selected by an arbitrary predicate. -/
noncomputable def shadedCount (puzzle : Puzzle) (answer : Solution puzzle)
    (select : puzzle.Cell → Prop) : Nat :=
  { cell | select cell ∧ answer cell = true }.ncard

def OnSegment (a b p : Point) : Prop :=
  (a.y = b.y ∧ p.y = a.y ∧ min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x) ∨
  (a.x = b.x ∧ p.x = a.x ∧ min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y)

/-- Map a set of cells to the set of room labels it meets. -/
def roomNames (puzzle : Puzzle) (cells : Set puzzle.Cell) : Set (Option Char) :=
  (puzzle.regionAt ∘ (fun cell : puzzle.Cell => cell.val)) '' cells

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.regions.length = puzzle.height ∧
  (∀ row ∈ puzzle.regions, row.length = puzzle.width) ∧
  (∀ a b : puzzle.Cell, Adjacent a.val b.val → answer a = true → answer b = false) ∧
  ConnectedSet puzzle { cell | answer cell = false } ∧
  (∀ given ∈ puzzle.roomCounts,
    shadedCount puzzle answer
      (fun cell => puzzle.regionAt cell.val = some given.1) = given.2) ∧
  (∀ a b : puzzle.Cell, a.val.y = b.val.y ∨ a.val.x = b.val.x →
    (∀ cell : puzzle.Cell, OnSegment a.val b.val cell.val → answer cell = false) →
    (roomNames puzzle { cell | OnSegment a.val b.val cell.val }).ncard ≤ 2)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 7
    width := 7
    regions := ["ABCCDEE", "ABCCDEE", "ABFFGGG", "HHFFGGG", "HHIJJKK", "HHIJJKK", "LLLJJMN"].map String.toList
    roomCounts := [ ('A', 2), ('E', 2), ('F', 2), ('G', 1), ('J', 1), ('K', 0), ('L', 1), ('M', 1), ('N', 0) ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => if answer cell then 0 else 1

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [0, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 1, 0, 1],
    [0, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 1, 1, 1, 0],
    [1, 0, 1, 1, 0, 1, 1],
    [1, 1, 0, 1, 1, 1, 1],
    [0, 1, 1, 1, 1, 0, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with roomCounts := ('A', 50) :: examplePuzzle.roomCounts.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Heyawake
