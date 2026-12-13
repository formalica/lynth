/-
Self-contained high-level encoding of the grilops Nurikabe example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/nurikabe.py
Original puzzle: https://en.wikipedia.org/wiki/Nurikabe_(puzzle)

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

namespace FinDomain.Grilops.Nurikabe

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Clue where
  point : Point
  area : Nat
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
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

inductive Color where
  | sea | island
deriving DecidableEq, Repr

abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Color

def colorClass (puzzle : Puzzle) (answer : Solution puzzle)
    (color : Color) : Set puzzle.Cell :=
  answer ⁻¹' {color}

def Component (puzzle : Puzzle) (answer : Solution puzzle)
    (start : puzzle.Cell) : Set puzzle.Cell :=
  { cell | Relation.ReflTransGen
      (fun a b => Adjacent a.val b.val ∧ answer a = answer b) start cell }

def clueCells (puzzle : Puzzle) : Set puzzle.Cell :=
  { cell | ∃ clue ∈ puzzle.givens, clue.point = cell.val }

/-- Islands are maximal white components with exactly one clue each. The sea
is connected, has the remaining area, and contains no solid 2-by-2 square. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ clue ∈ puzzle.givens, ∃ cell : puzzle.Cell,
    cell.val = clue.point ∧ answer cell = .island ∧
    (Component puzzle answer cell).ncard = clue.area) ∧
  (∀ cell : puzzle.Cell, answer cell = .island →
    (Component puzzle answer cell ∩ clueCells puzzle).ncard = 1) ∧
  ConnectedSet puzzle (colorClass puzzle answer .sea) ∧
  (colorClass puzzle answer .sea).ncard + (puzzle.givens.map (·.area)).sum =
    puzzle.height * puzzle.width ∧
  (∀ y, y + 1 < puzzle.height → ∀ x, x + 1 < puzzle.width →
    ∃ cell : puzzle.Cell,
      (cell.val.y = y ∨ cell.val.y = y + 1) ∧
      (cell.val.x = x ∨ cell.val.x = x + 1) ∧ answer cell = .island)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 9
    width := 10
    givens :=
      [ ⟨⟨0, 0⟩, 2⟩,
        ⟨⟨0, 9⟩, 2⟩,
        ⟨⟨1, 6⟩, 2⟩,
        ⟨⟨2, 1⟩, 2⟩,
        ⟨⟨2, 4⟩, 7⟩,
        ⟨⟨4, 6⟩, 3⟩,
        ⟨⟨4, 8⟩, 3⟩,
        ⟨⟨5, 2⟩, 2⟩,
        ⟨⟨5, 7⟩, 3⟩,
        ⟨⟨6, 0⟩, 2⟩,
        ⟨⟨6, 3⟩, 4⟩,
        ⟨⟨8, 1⟩, 1⟩,
        ⟨⟨8, 6⟩, 2⟩,
        ⟨⟨8, 8⟩, 4⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => match answer cell with
        | .sea => 0
        | .island => 1

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [1, 1, 0, 1, 1, 1, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 0, 1, 0, 0, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 1, 0, 1, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    [1, 0, 0, 1, 1, 0, 1, 1, 0, 1],
    [0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 1, 1, 0, 1, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- An island containing its clue cannot have zero area. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := ⟨⟨0, 0⟩, 0⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Nurikabe
