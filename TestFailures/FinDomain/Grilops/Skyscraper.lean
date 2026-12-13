/-
Self-contained encoding of the grilops Skyscraper example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/skyscraper.py
Original puzzle: https://www.puzzlemix.com/Skyscraper

The translated grilops example is distributed under the following license:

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

namespace FinDomain.Grilops.Skyscraper

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  size : Nat
  givenTop : List Nat
  givenLeft : List Nat
  givenRight : List Nat
  givenBottom : List Nat
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.size).flatMap fun y =>
    (List.range puzzle.size).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }
abbrev BuildingHeight (puzzle : Puzzle) :=
  { value : Nat // 1 ≤ value ∧ value ≤ puzzle.size }
abbrev Grid (puzzle : Puzzle) := puzzle.Cell → BuildingHeight puzzle

def rowValues (puzzle : Puzzle) (grid : Grid puzzle) (y : Nat) : List Nat :=
  (puzzle.points.attach.filter fun p => decide (p.val.y = y)).map
    fun cell => (grid cell).val

def colValues (puzzle : Puzzle) (grid : Grid puzzle) (x : Nat) : List Nat :=
  (puzzle.points.attach.filter fun p => decide (p.val.x = x)).map
    fun cell => (grid cell).val

/-- The same two-field accumulator used by the original sightline reducer. -/
structure Acc where
  tallest : Nat
  numVisible : Nat
deriving Repr

def accumulate (a : Acc) (height : Nat) : Acc :=
  if height > a.tallest then ⟨height, a.numVisible + 1⟩ else a

def visibleCount (heights : List Nat) : Nat :=
  (heights.foldl accumulate ⟨0, 0⟩).numVisible

def ValidSolution (puzzle : Puzzle) (grid : Grid puzzle) : Prop :=
  (∀ i ∈ List.range puzzle.size,
    (rowValues puzzle grid i).Nodup ∧ (colValues puzzle grid i).Nodup) ∧
  puzzle.givenTop =
    (List.range puzzle.size).map (fun x => visibleCount (colValues puzzle grid x)) ∧
  puzzle.givenLeft =
    (List.range puzzle.size).map (fun y => visibleCount (rowValues puzzle grid y)) ∧
  puzzle.givenRight =
    (List.range puzzle.size).map
      (fun y => visibleCount (rowValues puzzle grid y).reverse) ∧
  puzzle.givenBottom =
    (List.range puzzle.size).map
      (fun x => visibleCount (colValues puzzle grid x).reverse)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Grid puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Grid puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Grid puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { size := 5
    givenTop := [4, 2, 1, 2, 3]
    givenLeft := [3, 2, 3, 2, 1]
    givenRight := [3, 4, 1, 2, 2]
    givenBottom := [1, 4, 3, 2, 2] }

def snapshot (puzzle : Puzzle) (grid : Grid puzzle) : List (List Nat) :=
  (List.range puzzle.size).map (rowValues puzzle grid)

/-- Captured from the original Python example, which reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [2, 3, 5, 4, 1],
    [1, 5, 4, 3, 2],
    [3, 4, 2, 1, 5],
    [4, 2, 1, 5, 3],
    [5, 1, 3, 2, 4] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Grid examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A nonempty line of positive-height buildings always shows a building. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givenTop := 0 :: examplePuzzle.givenTop.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Skyscraper
