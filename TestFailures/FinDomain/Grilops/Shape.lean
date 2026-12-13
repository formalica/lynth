/-
Self-contained high-level encoding of the grilops Shape example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/shape.py
Original puzzle: https://www.gmpuzzles.com/blog/2019/02/sss-sundoko-snake-shape-by-yuki-kawabe/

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
import Std.Data.HashSet.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Card

namespace FinDomain.Grilops.Shape

structure Point where
  y : Int
  x : Int
deriving DecidableEq, BEq, Hashable, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def rotate (p : Point) : Point := ⟨-p.x, p.y⟩
def reflect (p : Point) : Point := ⟨p.y, -p.x⟩

structure Motion where
  shift : Point
  quarterTurns : Fin 4
  mirrored : Bool
deriving Repr

def Motion.apply (motion : Motion) : Point → Point :=
  (fun p => p.add motion.shift) ∘
    (rotate^[motion.quarterTurns.val]) ∘
    (if motion.mirrored then reflect else id)

structure Puzzle where
  points : List Point
  pieces : Array (Finset Point)

/-- A native vector contains one placement for each input piece. -/
abbrev Solution (puzzle : Puzzle) := Vector Motion puzzle.pieces.size

def pieceCells (puzzle : Puzzle) (answer : Solution puzzle)
    (index : Fin puzzle.pieces.size) : Finset Point :=
  (puzzle.pieces[index.val]'index.isLt).image (answer.get index).apply

/-- Paint the placements with monadic loops into a native hash set. -/
def painted (puzzle : Puzzle) (answer : Solution puzzle) : Std.HashSet Point :=
  let action : StateM (Std.HashSet Point) Unit := do
    for index in List.finRange puzzle.pieces.size do
      for cell in (pieceCells puzzle answer index).toList do
        modify fun state => state.insert cell
  (action.run ({} : Std.HashSet Point)).2

def Touching (a b : Point) : Prop :=
  a.y ≤ b.y + 1 ∧ b.y ≤ a.y + 1 ∧ a.x ≤ b.x + 1 ∧ b.x ≤ a.x + 1

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ piece ∈ puzzle.pieces.toList, piece.Nonempty) ∧
  ((painted puzzle answer).toList.all fun p => decide (p ∈ puzzle.points)) = true ∧
  (∀ a b : Fin puzzle.pieces.size, a ≠ b →
    ∀ p ∈ pieceCells puzzle answer a, ∀ q ∈ pieceCells puzzle answer b, ¬Touching p q)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


/-- O cells from the original irregular GRID; the X and missing cells are excluded. -/
def examplePuzzle : Puzzle :=
  { points := [ ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 3⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 3⟩ ]
    pieces :=
      #[{⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩},
      {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩},
      {⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩}] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (Point × Nat) :=
  puzzle.points.map fun p => (p, if (painted puzzle answer).contains p then 0 else 1)

/-- Original B = 0, W = 1 at each existing cell, from the unique Python solution. -/
def pythonReference : List (Point × Nat) :=
  [ (⟨0, 0⟩, 0),
    (⟨0, 1⟩, 0),
    (⟨0, 2⟩, 0),
    (⟨0, 3⟩, 0),
    (⟨1, 0⟩, 1),
    (⟨1, 1⟩, 1),
    (⟨2, 0⟩, 0),
    (⟨2, 1⟩, 0),
    (⟨2, 3⟩, 1),
    (⟨3, 0⟩, 0),
    (⟨3, 1⟩, 1),
    (⟨3, 2⟩, 1),
    (⟨3, 3⟩, 0),
    (⟨3, 4⟩, 0),
    (⟨4, 0⟩, 0),
    (⟨4, 1⟩, 1),
    (⟨4, 2⟩, 0),
    (⟨4, 3⟩, 0) ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with points := [⟨0, 0⟩] }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Shape
