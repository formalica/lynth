/-
Self-contained high-level encoding of the grilops Nanro example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/nanro.py
Original puzzle: https://www.gmpuzzles.com/blog/nanro-rules-and-info/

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

namespace FinDomain.Grilops.Nanro

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Clue where
  point : Point
  value : Nat
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  maxLabel : Nat
  regions : List (List Char)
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

def Puzzle.regionAt (puzzle : Puzzle) (p : Point) : Option Char :=
  (puzzle.regions[p.y]?).bind fun row => row[p.x]?

def Puzzle.rooms (puzzle : Puzzle) : List Char :=
  puzzle.regions.flatten.eraseDups

abbrev Label (puzzle : Puzzle) := { n : Nat // 1 ≤ n ∧ n ≤ puzzle.maxLabel }
abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Option (Label puzzle)

/-- An explicit composition of functions over the optional labels. -/
def labelValues (puzzle : Puzzle) (answer : Solution puzzle) : puzzle.Cell → Option Nat :=
  Option.map (fun label : Label puzzle => label.val) ∘ answer

def labeledInRoom (puzzle : Puzzle) (answer : Solution puzzle)
    (room : Char) : Set puzzle.Cell :=
  { cell | puzzle.regionAt cell.val = some room ∧ answer cell ≠ none }

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.regions.length = puzzle.height ∧
  (∀ row ∈ puzzle.regions, row.length = puzzle.width) ∧
  (∀ clue ∈ puzzle.givens, ∃ cell : puzzle.Cell,
    cell.val = clue.point ∧ labelValues puzzle answer cell = some clue.value) ∧
  ConnectedSet puzzle { cell | answer cell ≠ none } ∧
  (∀ room ∈ puzzle.rooms,
    (labeledInRoom puzzle answer room).Nonempty ∧
    ∀ cell ∈ labeledInRoom puzzle answer room, ∀ label,
      answer cell = some label →
      label.val = (labeledInRoom puzzle answer room).ncard) ∧
  (∀ a b : puzzle.Cell, Adjacent a.val b.val →
    puzzle.regionAt a.val ≠ puzzle.regionAt b.val →
    answer a ≠ none → answer b ≠ none → answer a ≠ answer b) ∧
  (∀ y, y + 1 < puzzle.height → ∀ x, x + 1 < puzzle.width →
    ∃ cell : puzzle.Cell,
      (cell.val.y = y ∨ cell.val.y = y + 1) ∧
      (cell.val.x = x ∨ cell.val.x = x + 1) ∧ answer cell = none)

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
    maxLabel := 6
    regions := ["AAAAABCC", "ADAAEBCC", "FDGGHBIC", "JKLMHNIC", "JKMMHIIO", "JPMQRSSO", "JTUQSSSO", "VTUWXXXO"].map String.toList
    givens :=
      [ ⟨⟨0, 0⟩, 6⟩,
        ⟨⟨0, 7⟩, 3⟩,
        ⟨⟨4, 6⟩, 3⟩,
        ⟨⟨6, 5⟩, 3⟩,
        ⟨⟨7, 4⟩, 2⟩ ] }

/-- Match the source indices 1 through 6, with EMPTY represented by 7. -/
def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => (labelValues puzzle answer cell).getD (puzzle.maxLabel + 1)

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [6, 7, 6, 6, 6, 1, 3, 3],
    [6, 1, 6, 7, 1, 7, 7, 3],
    [1, 7, 7, 1, 2, 7, 3, 7],
    [7, 2, 1, 7, 2, 1, 3, 7],
    [1, 2, 7, 1, 7, 7, 3, 4],
    [7, 1, 7, 2, 1, 3, 7, 4],
    [7, 2, 1, 2, 7, 3, 3, 4],
    [1, 2, 7, 1, 2, 2, 7, 4] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := ⟨⟨0, 0⟩, 7⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Nanro
