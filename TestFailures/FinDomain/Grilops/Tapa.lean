/-
Self-contained high-level encoding of the grilops Tapa example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/tapa.py
Original puzzle: https://www.gmpuzzles.com/blog/tapa-rules-and-info/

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
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

namespace FinDomain.Grilops.Tapa

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

structure Clue where
  point : Point
  runs : List Nat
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

/-- True means shaded. -/
abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Bool

def colorAt (puzzle : Puzzle) (answer : Solution puzzle) (p : Point) : Bool :=
  if hp : p ∈ puzzle.points then answer ⟨p, hp⟩ else false

/-- Clockwise neighbors; locations outside the board remain white gaps. -/
def offsets : List Point :=
  [⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩,
   ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, -1⟩]

def ringValues (puzzle : Puzzle) (answer : Solution puzzle) (p : Point) : List Bool :=
  offsets.map fun offset => colorAt puzzle answer (p.add offset)

/-- Fold from right to left, accumulating the current run and completed runs. -/
def runLengths (colors : List Bool) : List Nat :=
  let state := colors.foldr (fun shaded (state : Nat × List Nat) =>
    if shaded then (state.1 + 1, state.2)
    else if state.1 = 0 then state
    else (0, state.1 :: state.2)) (0, [])
  if state.1 = 0 then state.2 else state.1 :: state.2

/-- Cut the ring at a white gap, then compare run lengths up to permutation.
An entirely shaded ring is its single full-length run. -/
def MatchesRuns (ring : List Bool) (given : List Nat) : Prop :=
  ∃ cut : Fin ring.length,
    let rotated := ring.rotate cut.val
    (rotated.head? = some false ∨ rotated.all id = true) ∧
    (runLengths rotated).Perm given

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ clue ∈ puzzle.givens, ∃ cell : puzzle.Cell,
    cell.val = clue.point ∧ answer cell = false ∧
    MatchesRuns (ringValues puzzle answer clue.point) clue.runs) ∧
  (∀ a b : puzzle.Cell, answer a = true → answer b = true →
    Relation.ReflTransGen
      (fun p q => answer p = true ∧ answer q = true ∧ Adjacent p.val q.val) a b) ∧
  (∀ y, y + 1 < puzzle.height → ∀ x, x + 1 < puzzle.width →
    let top : Point := ⟨(y : Int), (x : Int)⟩
    ∃ p ∈ [top, top.add ⟨1, 0⟩, top.add ⟨0, 1⟩, top.add ⟨1, 1⟩],
      colorAt puzzle answer p = false)

/-- A custom certified decision type, indexed by the input puzzle. -/
inductive Verdict (puzzle : Puzzle) : Type
  | solved (answer : Solution puzzle) (valid : ValidSolution puzzle answer) :
      Verdict puzzle
  | impossible (unsatisfiable : ∀ answer, ¬ValidSolution puzzle answer) :
      Verdict puzzle


def solutionOf (puzzle : Puzzle) : Verdict puzzle → Option (Solution puzzle)
  | .solved answer _ => some answer
  | .impossible _ => none

def examplePuzzle : Puzzle :=
  { height := 10
    width := 10
    givens :=
      [ ⟨⟨0, 3⟩, [1, 1]⟩,
        ⟨⟨1, 0⟩, [1]⟩,
        ⟨⟨1, 6⟩, [2, 2]⟩,
        ⟨⟨1, 9⟩, [2]⟩,
        ⟨⟨3, 3⟩, [1]⟩,
        ⟨⟨4, 2⟩, [1, 1]⟩,
        ⟨⟨4, 5⟩, [2]⟩,
        ⟨⟨4, 7⟩, [2, 2]⟩,
        ⟨⟨5, 2⟩, [4]⟩,
        ⟨⟨5, 4⟩, [4]⟩,
        ⟨⟨5, 7⟩, [3]⟩,
        ⟨⟨6, 6⟩, [3]⟩,
        ⟨⟨8, 0⟩, [4]⟩,
        ⟨⟨8, 3⟩, [4]⟩,
        ⟨⟨8, 9⟩, [3]⟩,
        ⟨⟨9, 6⟩, [3]⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = (y : Int))).map
      fun cell => if answer cell then 0 else 1

/-- B = 0 and W = 1, captured from the original unique Python solution. -/
def pythonReference : List (List Nat) :=
  [ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 0, 1, 0, 0, 1, 0, 1, 1],
    [1, 0, 0, 1, 1, 0, 1, 0, 0, 0],
    [0, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    [0, 1, 1, 1, 1, 1, 1, 1, 0, 0],
    [0, 1, 1, 0, 1, 1, 1, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 0, 0, 1, 0, 0],
    [1, 0, 1, 1, 0, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 1, 0, 1, 1] ]

def exampleAnswer : Verdict examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  solutionOf examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- An eight-cell neighborhood cannot contain a run of length nine. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens := ⟨⟨0, 3⟩, [9]⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : Verdict contradictoryPuzzle := by
  lynth

#eval (solutionOf contradictoryPuzzle contradictoryAnswer).isNone
#guard (solutionOf contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Tapa
