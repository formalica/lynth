/-
Self-contained high-level encoding of the grilops HexSlitherlink example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/hex_slitherlink.py
Original puzzle: https://www.gmpuzzles.com/blog/2013/05/dr-sudoku-prescribes-105-slitherlink-hex/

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
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

namespace FinDomain.Grilops.HexSlitherlink

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def Point.sub (a b : Point) : Point := ⟨a.y - b.y, a.x - b.x⟩

def neighborVectors : List Point :=
  [⟨-2, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩]

def neighbors (p : Point) : List Point := neighborVectors.map p.add

def Adjacent (a b : Point) : Prop := b ∈ neighbors a

structure Puzzle where
  givens : List (List (Option Nat))
deriving Repr

def Puzzle.pointAt (puzzle : Puzzle) (row col : Nat) : Point :=
  let width := ((puzzle.givens[row]?).getD []).length
  ⟨(row : Int) + 1, 2 * (col : Int) + 1 - (width : Int)⟩

def Puzzle.givenPoints (puzzle : Puzzle) : List Point :=
  puzzle.givens.zipIdx.flatMap fun (row, r) =>
    (List.range row.length).map (puzzle.pointAt r)

/-- The same one-neighbor exterior ring as the source get_lattice helper. -/
def Puzzle.points (puzzle : Puzzle) : List Point :=
  (puzzle.givenPoints.flatMap fun p => p :: neighbors p).eraseDups

abbrev Solution (_puzzle : Puzzle) := Finset Point

def Connected (cells : Finset Point) : Prop :=
  ∀ a ∈ cells, ∀ b ∈ cells,
    Relation.ReflTransGen (fun p q => p ∈ cells ∧ q ∈ cells ∧ Adjacent p q) a b

def boundaryCount (inside : Finset Point) (p : Point) : Nat :=
  (neighbors p).countP fun q => decide (¬((p ∈ inside) ↔ (q ∈ inside)))

def ValidSolution (puzzle : Puzzle) (inside : Solution puzzle) : Prop :=
  inside ⊆ puzzle.givenPoints.toFinset ∧
  Connected inside ∧ Connected (puzzle.points.toFinset \ inside) ∧
  (∀ row ∈ puzzle.givens.zipIdx, ∀ entry ∈ row.1.zipIdx,
    ∀ count, entry.1 = some count →
      boundaryCount inside (puzzle.pointAt row.2 entry.2) = count)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { givens :=
      [ [some 3, some 3],
    [some 3, some 3, some 3],
    [some 3, none, none, some 3],
    [none, none, none, none, none],
    [some 5, some 5, some 4, some 2],
    [some 3, none, some 5, none, some 4],
    [none, some 4, some 3, none],
    [some 4, some 5, some 3, some 5, some 4],
    [none, none, none, none],
    [some 3, none, some 2, none, some 4],
    [none, some 3, some 5, none],
    [some 4, some 3, none, some 1, some 4],
    [none, none, none, none],
    [some 3, some 4, none, some 2, some 5],
    [none, some 3, some 5, none],
    [some 4, none, some 2, none, some 3],
    [none, none, none, none],
    [some 4, some 1, some 3, some 1, some 5],
    [none, some 3, some 3, none],
    [some 4, none, some 3, none, some 3],
    [some 2, some 3, some 3, some 3],
    [none, none, none, none, none],
    [some 4, none, none, some 4],
    [some 4, some 4, some 4],
    [some 4, some 4] ] }

def snapshot (puzzle : Puzzle) (inside : Solution puzzle) : List (List Nat) :=
  puzzle.givens.zipIdx.map fun (row, r) =>
    (List.range row.length).map fun c => if puzzle.pointAt r c ∈ inside then 0 else 1

def pythonReference : List (List Nat) :=
  [ [1, 0],
    [0, 0, 0],
    [0, 0, 0, 1],
    [0, 0, 1, 0, 1],
    [1, 1, 1, 0],
    [1, 0, 0, 0, 0],
    [0, 0, 1, 0],
    [0, 1, 1, 1, 1],
    [0, 1, 0, 0],
    [1, 0, 1, 0, 0],
    [1, 1, 1, 0],
    [0, 1, 0, 0, 1],
    [0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 1, 1, 1],
    [1, 0, 1, 0, 1],
    [0, 1, 0, 0],
    [0, 0, 1, 0, 0],
    [0, 0, 0, 1],
    [1, 0, 1, 0, 1],
    [0, 0, 1, 0],
    [0, 0, 1, 0, 0],
    [1, 1, 1, 1],
    [0, 0, 0],
    [0, 0] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { givens := [some 7, some 3] :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.HexSlitherlink
