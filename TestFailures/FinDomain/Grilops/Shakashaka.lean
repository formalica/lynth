/-
Self-contained high-level encoding of the grilops Shakashaka example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/shakashaka.py
Original puzzle: https://en.wikipedia.org/wiki/Shakashaka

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
import Mathlib.Logic.Relation

namespace FinDomain.Grilops.Shakashaka

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def Point.sub (a b : Point) : Point := ⟨a.y - b.y, a.x - b.x⟩

inductive Direction where
  | north | east | south | west
deriving DecidableEq, Repr

def Direction.vector : Direction → Point
  | .north => ⟨-1, 0⟩ | .east => ⟨0, 1⟩
  | .south => ⟨1, 0⟩ | .west => ⟨0, -1⟩

def Direction.opposite : Direction → Direction
  | .north => .south | .east => .west | .south => .north | .west => .east

inductive Tile where
  | empty | black | NE | SE | SW | NW
deriving DecidableEq, Repr

def Tile.legs : Tile → Option (Direction × Direction)
  | .NE => some (.north, .east) | .SE => some (.south, .east)
  | .SW => some (.south, .west) | .NW => some (.north, .west)
  | _ => none

def corner : Direction → Direction → Tile
  | .north, .east | .east, .north => .NE
  | .south, .east | .east, .south => .SE
  | .south, .west | .west, .south => .SW
  | .north, .west | .west, .north => .NW
  | _, _ => .black

structure Clue where
  point : Point
  triangles : Option Nat
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List Clue
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Tile

def tileAt (puzzle : Puzzle) (answer : Solution puzzle) (p : Point) : Tile :=
  if hp : p ∈ puzzle.points then answer ⟨p, hp⟩ else .black

/-- A triangle diagonal continues or turns through 90 degrees; across it,
neither a black cell nor a 45-degree white corner is allowed. -/
def DiagonalRule (puzzle : Puzzle) (answer : Solution puzzle)
    (p : Point) (a b : Direction) : Prop :=
  let same := corner a b
  let flipped := corner a b.opposite
  let behind := p.add b.opposite.vector
  (tileAt puzzle answer behind = flipped ∨
    tileAt puzzle answer (behind.add a.vector) = same) ∧
  tileAt puzzle answer (p.add a.opposite.vector) ≠ .black ∧
  tileAt puzzle answer (p.add a.opposite.vector) ≠ same ∧
  tileAt puzzle answer (p.add a.opposite.vector) ≠ flipped

def EmptyComponent (puzzle : Puzzle) (answer : Solution puzzle)
    (start : puzzle.Cell) : Set puzzle.Cell :=
  { cell | Relation.ReflTransGen
      (fun a b => answer a = .empty ∧ answer b = .empty ∧ Adjacent a.val b.val)
      start cell }

def Between (a b p : Point) : Prop :=
  min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y ∧
  min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ cell : puzzle.Cell,
    (answer cell = .black ↔ ∃ clue ∈ puzzle.givens, clue.point = cell.val) ∧
    (match (answer cell).legs with
      | none => True
      | some (a, b) => DiagonalRule puzzle answer cell.val a b ∧
          DiagonalRule puzzle answer cell.val b a)) ∧
  (∀ given ∈ puzzle.givens, ∃ cell : puzzle.Cell, cell.val = given.point ∧
    ∀ count, given.triangles = some count →
      (puzzle.points.attach.filter fun n =>
        decide (Adjacent cell.val n.val) && (answer n).legs.isSome).length = count) ∧
  (∀ start : puzzle.Cell, answer start = .empty →
    ∀ a ∈ EmptyComponent puzzle answer start, ∀ b ∈ EmptyComponent puzzle answer start,
      ∀ p : puzzle.Cell, Between a.val b.val p.val → p ∈ EmptyComponent puzzle answer start)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 10, width := 10
    givens :=
      [ ⟨⟨0, 4⟩, none⟩,
        ⟨⟨1, 5⟩, some 2⟩,
        ⟨⟨2, 0⟩, some 2⟩,
        ⟨⟨2, 8⟩, none⟩,
        ⟨⟨4, 5⟩, none⟩,
        ⟨⟨4, 9⟩, some 2⟩,
        ⟨⟨5, 2⟩, some 3⟩,
        ⟨⟨5, 3⟩, none⟩,
        ⟨⟨6, 0⟩, none⟩,
        ⟨⟨6, 4⟩, none⟩,
        ⟨⟨7, 7⟩, some 4⟩,
        ⟨⟨8, 4⟩, some 2⟩,
        ⟨⟨9, 0⟩, some 2⟩,
        ⟨⟨9, 9⟩, some 2⟩ ] }

def Tile.code : Tile → Nat
  | .empty => 0 | .black => 1 | .NE => 2 | .SE => 3 | .SW => 4 | .NW => 5

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = (y : Int))).map
      fun cell => (answer cell).code

def pythonReference : List (List Nat) :=
  [ [5, 2, 0, 0, 1, 0, 5, 2, 5, 2],
    [4, 0, 2, 5, 2, 1, 4, 3, 4, 3],
    [1, 4, 3, 4, 3, 0, 5, 2, 1, 0],
    [0, 5, 2, 5, 2, 0, 4, 0, 2, 0],
    [5, 0, 3, 4, 3, 1, 0, 4, 3, 1],
    [4, 3, 1, 1, 0, 0, 5, 2, 5, 2],
    [1, 5, 2, 0, 1, 5, 0, 3, 4, 3],
    [5, 0, 0, 2, 0, 4, 3, 1, 5, 2],
    [4, 0, 0, 3, 1, 5, 2, 5, 0, 3],
    [1, 4, 3, 0, 0, 4, 3, 4, 3, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := ⟨⟨0, 4⟩, some 5⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Shakashaka
