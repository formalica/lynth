/-
Self-contained high-level encoding of the grilops Numberlink example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/numberlink.py
Original puzzle: https://en.wikipedia.org/wiki/Numberlink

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
import Mathlib.Data.Set.Basic


namespace FinDomain.Grilops.Numberlink

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure TerminalPair where
  label : Nat
  start : Point
  finish : Point
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  pairs : List TerminalPair
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

/-- One simple path for each matching pair; unused cells are allowed, as in
the source PathConstrainer with complete=False and allow_loops=False. -/
abbrev Solution (puzzle : Puzzle) :=
  (pair : Fin puzzle.pairs.length) → List puzzle.Cell

def Puzzle.terminalPair (puzzle : Puzzle) (index : Fin puzzle.pairs.length) :
    TerminalPair :=
  puzzle.pairs[index.val]'index.isLt

def ValidSolution (puzzle : Puzzle) (paths : Solution puzzle) : Prop :=
  (puzzle.pairs.map (·.label)).Nodup ∧
  (∀ index : Fin puzzle.pairs.length,
    let vertices := paths index
    let points := vertices.map (fun cell => cell.val)
    (puzzle.terminalPair index).start ≠ (puzzle.terminalPair index).finish ∧
    points.head? = some (puzzle.terminalPair index).start ∧
    points.getLast? = some (puzzle.terminalPair index).finish ∧
    vertices.Nodup ∧
    (∀ edge ∈ vertices.zip vertices.tail, Adjacent edge.1.val edge.2.val)) ∧
  (List.ofFn paths).Pairwise
    (fun left right =>
      Disjoint ({ cell | cell ∈ left } : Set puzzle.Cell) { cell | cell ∈ right })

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
    pairs :=
      [ ⟨4, ⟨0, 3⟩, ⟨6, 4⟩⟩,
        ⟨3, ⟨1, 1⟩, ⟨2, 3⟩⟩,
        ⟨2, ⟨1, 4⟩, ⟨6, 0⟩⟩,
        ⟨5, ⟨1, 5⟩, ⟨3, 3⟩⟩,
        ⟨1, ⟨2, 4⟩, ⟨5, 2⟩⟩ ] }

def snapshot (puzzle : Puzzle) (paths : Solution puzzle) : List (List Point) :=
  List.ofFn (fun index => (paths index).map (fun cell => cell.val))

/-- The unique Python symbol grid, decoded into paths from the first to the
second occurrence of each number, in the original insertion order of pairs. -/
def pythonReference : List (List Point) :=
  [ [⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨1, 6⟩, ⟨2, 6⟩, ⟨3, 6⟩, ⟨4, 6⟩, ⟨5, 6⟩, ⟨6, 6⟩, ⟨6, 5⟩, ⟨6, 4⟩],
    [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩],
    [⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩],
    [⟨1, 5⟩, ⟨2, 5⟩, ⟨3, 5⟩, ⟨4, 5⟩, ⟨5, 5⟩, ⟨5, 4⟩, ⟨5, 3⟩, ⟨6, 3⟩, ⟨6, 2⟩, ⟨6, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩],
    [⟨2, 4⟩, ⟨3, 4⟩, ⟨4, 4⟩, ⟨4, 3⟩, ⟨4, 2⟩, ⟨5, 2⟩] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- The first terminal is moved outside the board. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with pairs :=
      ⟨4, ⟨examplePuzzle.height, 0⟩, ⟨6, 4⟩⟩ :: examplePuzzle.pairs.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Numberlink
