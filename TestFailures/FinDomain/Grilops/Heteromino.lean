/-
Self-contained high-level encoding of the grilops Heteromino example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/heteromino.py
Original puzzle: https://jacoblance.wordpress.com/2015/03/24/heteromino-rules/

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
import Mathlib.Order.Partition.Finpartition

namespace FinDomain.Grilops.Heteromino

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

inductive Shape where
  | NS | EW | NE | SE | SW | NW
deriving DecidableEq, Repr

def allShapes : List Shape := [.NS, .EW, .NE, .SE, .SW, .NW]

def Shape.offsets : Shape → Point × Point
  | .NS => (⟨-1, 0⟩, ⟨1, 0⟩)
  | .EW => (⟨0, 1⟩, ⟨0, -1⟩)
  | .NE => (⟨-1, 0⟩, ⟨0, 1⟩)
  | .SE => (⟨1, 0⟩, ⟨0, 1⟩)
  | .SW => (⟨1, 0⟩, ⟨0, -1⟩)
  | .NW => (⟨-1, 0⟩, ⟨0, -1⟩)

def Shape.cells (shape : Shape) (center : Point) : Finset Point :=
  {center, center.add shape.offsets.1, center.add shape.offsets.2}

def Shape.code : Shape → Nat
  | .NS => 1
  | .EW => 2
  | .NE => 3
  | .SE => 4
  | .SW => 5
  | .NW => 6

def shapeOf (part : Finset Point) : Option Shape :=
  allShapes.find? fun shape =>
    part.toList.any fun center => decide (part = shape.cells center)

structure Puzzle where
  height : Nat
  width : Nat
  blackCells : List Point
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Puzzle.activePoints (puzzle : Puzzle) : Finset Point :=
  puzzle.points.toFinset \ puzzle.blackCells.toFinset

/-- Finpartition carries disjointness, nonempty parts, and exact coverage. -/
abbrev Solution (puzzle : Puzzle) := Finpartition puzzle.activePoints

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ part ∈ answer.parts, part.card = 3 ∧ (shapeOf part).isSome) ∧
  (∀ a ∈ answer.parts, ∀ b ∈ answer.parts, a ≠ b →
    (∃ p ∈ a, ∃ q ∈ b, Adjacent p q) → shapeOf a ≠ shapeOf b)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 4
    width := 4
    blackCells := [ ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (List.range puzzle.width).map fun x =>
      let part := answer.parts.toList.find? fun part =>
        decide ((⟨(y : Int), (x : Int)⟩ : Point) ∈ part)
      ((part.bind shapeOf).map Shape.code).getD 0

/-- BL,NS,EW,NE,SE,SW,NW use source indices 0 through 6. -/
def pythonReference : List (List Nat) :=
  [ [0, 2, 2, 2],
    [0, 5, 5, 1],
    [4, 4, 5, 1],
    [4, 0, 0, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- Sixteen active cells cannot be partitioned into triominoes. -/
def contradictoryPuzzle : Puzzle := { examplePuzzle with blackCells := [] }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Heteromino
