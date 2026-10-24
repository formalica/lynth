/-
Self-contained high-level Meta translation of the grilops Slitherlink example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/slitherlink.py
Original puzzle: https://en.wikipedia.org/wiki/Slitherlink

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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card

namespace FinDomain.Meta.Grilops.Slitherlink

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Clue where
  cell : Point
  count : Nat
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List Clue
deriving Repr

/-- All possible horizontal and vertical edges between the grid's vertices. -/
def Puzzle.edgePairs (puzzle : Puzzle) : List (Point × Point) :=
  (List.range (puzzle.height + 1)).flatMap fun y =>
    (List.range (puzzle.width + 1)).flatMap fun x =>
      let p : Point := ⟨y, x⟩
      (if x < puzzle.width then [(p, ⟨y, x + 1⟩)] else []) ++
      (if y < puzzle.height then [(p, ⟨y + 1, x⟩)] else [])

def Puzzle.allowedEdges (puzzle : Puzzle) : Finset (Sym2 Point) :=
  (puzzle.edgePairs.map fun (a, b) => Sym2.mk a b).toFinset

abbrev Solution (_puzzle : Puzzle) := Finset (Sym2 Point)

def boundary (p : Point) : Finset (Sym2 Point) :=
  { Sym2.mk p ⟨p.y, p.x + 1⟩,
    Sym2.mk ⟨p.y, p.x + 1⟩ ⟨p.y + 1, p.x + 1⟩,
    Sym2.mk ⟨p.y + 1, p.x⟩ ⟨p.y + 1, p.x + 1⟩,
    Sym2.mk p ⟨p.y + 1, p.x⟩ }

def graph (answer : Finset (Sym2 Point)) : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (answer : Set (Sym2 Point))

/-- The selected edges are exactly one simple cycle, and each clue counts its
selected boundary edges. This matches the source's path_solve formulation. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  answer ⊆ puzzle.allowedEdges ∧
  (∃ root : Point, ∃ loop : (graph answer).Walk root root,
    loop.IsCycle ∧ loop.edges.toFinset = answer) ∧
  (∀ given ∈ puzzle.givens, (answer ∩ boundary given.cell).card = given.count)

/-- Successful results carry a correctness proof. The error branch carries
an impossibility proof, lifted from Prop to the error type of Except. -/
abbrev CertifiedResult (puzzle : Puzzle) :=
  Except (PLift (¬∃ answer, ValidSolution puzzle answer))
    { answer : Solution puzzle // ValidSolution puzzle answer }

def slitherlinkSolver : (puzzle : Puzzle) → CertifiedResult puzzle := by
  lynth

def solutionOf (puzzle : Puzzle) : CertifiedResult puzzle → Option (Solution puzzle)
  | .ok answer => some answer.val
  | .error _ => none

def examplePuzzle : Puzzle :=
  { height := 6
    width := 6
    givens :=
      [ ⟨⟨0, 4⟩, 0⟩,
        ⟨⟨1, 0⟩, 3⟩,
        ⟨⟨1, 1⟩, 3⟩,
        ⟨⟨1, 4⟩, 1⟩,
        ⟨⟨2, 2⟩, 1⟩,
        ⟨⟨2, 3⟩, 2⟩,
        ⟨⟨3, 2⟩, 2⟩,
        ⟨⟨3, 3⟩, 0⟩,
        ⟨⟨4, 1⟩, 1⟩,
        ⟨⟨4, 4⟩, 1⟩,
        ⟨⟨4, 5⟩, 1⟩,
        ⟨⟨5, 1⟩, 2⟩ ] }

/-- Canonical row-major endpoint IDs avoid dependence on printed loop glyphs. -/
def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (Nat × Nat) :=
  puzzle.edgePairs.filterMap fun (a, b) =>
    if Sym2.mk a b ∈ answer then
      some (a.y * (puzzle.width + 1) + a.x, b.y * (puzzle.width + 1) + b.x)
    else none

/-- Decoded from the original path_solve grid, which reports a unique solution. -/
def pythonReference : List (Nat × Nat) :=
  [ (0, 1), (0, 7), (1, 2), (2, 3), (3, 10), (7, 14), (8, 9), (8, 15), (9, 16), (10, 17), (12, 13), (12, 19), (13, 20), (14, 15), (16, 23), (17, 18), (18, 25), (19, 26), (20, 27), (23, 30), (25, 26), (27, 34), (30, 31), (31, 38), (34, 41), (35, 36), (35, 42), (36, 37), (37, 38), (39, 40), (39, 46), (40, 47), (41, 48), (42, 43), (43, 44), (44, 45), (45, 46), (47, 48) ]

def exampleResult : Option (Solution examplePuzzle) := solutionOf examplePuzzle (slitherlinkSolver examplePuzzle)

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := ⟨⟨0, 4⟩, 5⟩ :: examplePuzzle.givens.drop 1 }

#eval (solutionOf contradictoryPuzzle (slitherlinkSolver contradictoryPuzzle)).isNone
#guard (solutionOf contradictoryPuzzle (slitherlinkSolver contradictoryPuzzle)).isNone

end FinDomain.Meta.Grilops.Slitherlink
