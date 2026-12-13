/-
Self-contained high-level encoding of the grilops GokigenNaname example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/gokigen_naname.py
Original puzzle: https://en.wikipedia.org/wiki/Gokigen_Naname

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
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Sym.Sym2

namespace FinDomain.Grilops.GokigenNaname

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

inductive Diagonal where
  | forward | backward
deriving DecidableEq, Repr

structure Clue where
  vertex : Point
  degree : Nat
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

abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Diagonal

/-- The two endpoints of a diagonal are an unordered pair of grid vertices. -/
def diagonalEdge (p : Point) : Diagonal → Sym2 Point
  | .forward => Sym2.mk ⟨p.y + 1, p.x⟩ ⟨p.y, p.x + 1⟩
  | .backward => Sym2.mk p ⟨p.y + 1, p.x + 1⟩

def edges (puzzle : Puzzle) (answer : Solution puzzle) : Finset (Sym2 Point) :=
  puzzle.points.attach.toFinset.image fun cell => diagonalEdge cell.val (answer cell)

def graph (puzzle : Puzzle) (answer : Solution puzzle) : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (edges puzzle answer : Set (Sym2 Point))

/-- Clues give vertex degrees, and the diagonals form a forest. The source
implements the same acyclicity condition using reachability bit vectors. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ clue ∈ puzzle.givens,
    ((edges puzzle answer).filter fun edge => clue.vertex ∈ edge).card = clue.degree) ∧
  (graph puzzle answer).IsAcyclic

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
      [ ⟨⟨0, 1⟩, 0⟩,
        ⟨⟨0, 5⟩, 0⟩,
        ⟨⟨0, 6⟩, 2⟩,
        ⟨⟨1, 2⟩, 2⟩,
        ⟨⟨1, 3⟩, 1⟩,
        ⟨⟨1, 5⟩, 3⟩,
        ⟨⟨1, 7⟩, 3⟩,
        ⟨⟨1, 8⟩, 1⟩,
        ⟨⟨1, 10⟩, 1⟩,
        ⟨⟨2, 0⟩, 0⟩,
        ⟨⟨2, 2⟩, 1⟩,
        ⟨⟨2, 3⟩, 4⟩,
        ⟨⟨2, 4⟩, 2⟩,
        ⟨⟨2, 5⟩, 1⟩,
        ⟨⟨2, 8⟩, 2⟩,
        ⟨⟨2, 9⟩, 3⟩,
        ⟨⟨3, 2⟩, 2⟩,
        ⟨⟨3, 5⟩, 2⟩,
        ⟨⟨3, 6⟩, 2⟩,
        ⟨⟨3, 7⟩, 2⟩,
        ⟨⟨3, 9⟩, 2⟩,
        ⟨⟨4, 4⟩, 3⟩,
        ⟨⟨4, 7⟩, 3⟩,
        ⟨⟨4, 8⟩, 2⟩,
        ⟨⟨4, 9⟩, 2⟩,
        ⟨⟨4, 10⟩, 1⟩,
        ⟨⟨5, 1⟩, 3⟩,
        ⟨⟨5, 7⟩, 2⟩,
        ⟨⟨5, 9⟩, 3⟩,
        ⟨⟨6, 0⟩, 1⟩,
        ⟨⟨6, 2⟩, 2⟩,
        ⟨⟨6, 5⟩, 2⟩,
        ⟨⟨6, 6⟩, 3⟩,
        ⟨⟨6, 9⟩, 2⟩,
        ⟨⟨7, 2⟩, 4⟩,
        ⟨⟨7, 4⟩, 1⟩,
        ⟨⟨7, 5⟩, 1⟩,
        ⟨⟨7, 7⟩, 1⟩,
        ⟨⟨7, 9⟩, 1⟩,
        ⟨⟨7, 10⟩, 1⟩,
        ⟨⟨8, 1⟩, 3⟩,
        ⟨⟨8, 4⟩, 4⟩,
        ⟨⟨9, 0⟩, 0⟩,
        ⟨⟨9, 1⟩, 2⟩,
        ⟨⟨9, 2⟩, 2⟩,
        ⟨⟨9, 3⟩, 3⟩,
        ⟨⟨9, 6⟩, 2⟩,
        ⟨⟨9, 7⟩, 2⟩,
        ⟨⟨9, 8⟩, 3⟩,
        ⟨⟨9, 9⟩, 2⟩,
        ⟨⟨9, 10⟩, 0⟩,
        ⟨⟨10, 4⟩, 1⟩,
        ⟨⟨10, 7⟩, 1⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => match answer cell with
        | .forward => 0
        | .backward => 1

/-- F = 0, B = 1, captured from the original unique Python solution. -/
def pythonReference : List (List Nat) :=
  [ [1, 0, 1, 1, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, 0, 1, 1, 1, 0],
    [0, 0, 0, 1, 1, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
    [1, 0, 0, 0, 1, 0, 0, 1, 1, 1],
    [1, 1, 0, 0, 0, 1, 0, 1, 0, 1],
    [1, 1, 0, 0, 0, 1, 1, 1, 0, 1],
    [1, 0, 1, 1, 0, 0, 1, 0, 1, 1],
    [1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- At most four diagonals can meet at a lattice vertex. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := ⟨⟨0, 1⟩, 5⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.GokigenNaname
