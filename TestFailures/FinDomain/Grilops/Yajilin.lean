/-
Self-contained high-level encoding of the grilops Yajilin example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/yajilin.py
Original puzzle: https://www.gmpuzzles.com/blog/yajilin-rules-and-info/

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
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Card

namespace FinDomain.Grilops.Yajilin

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

inductive Direction where
  | north | east | south | west
deriving DecidableEq, Repr

structure Clue where
  point : Point
  direction : Direction
  count : Nat
deriving DecidableEq, Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List Clue
  grays : List Point
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

def Puzzle.clueAt (puzzle : Puzzle) (p : Point) : Option Clue :=
  puzzle.givens.find? fun clue => decide (clue.point = p)

def LoopCondition (puzzle : Puzzle) (black : Finset puzzle.Cell)
    (cell : puzzle.Cell) : Prop :=
  cell ∉ black ∧ cell.val ∉ puzzle.grays ∧ puzzle.clueAt cell.val = none

abbrev LoopCell (puzzle : Puzzle) (black : Finset puzzle.Cell) :=
  { cell : puzzle.Cell // LoopCondition puzzle black cell }

/-- The successor permutation's domain depends on the chosen black cells. -/
structure Solution (puzzle : Puzzle) where
  black : Finset puzzle.Cell
  next : Equiv.Perm (LoopCell puzzle black)

def OnRay (start p : Point) : Direction → Prop
  | .north => p.x = start.x ∧ p.y < start.y
  | .east => p.y = start.y ∧ start.x < p.x
  | .south => p.x = start.x ∧ start.y < p.y
  | .west => p.y = start.y ∧ p.x < start.x

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ cell ∈ answer.black, cell.val ∉ puzzle.grays ∧ puzzle.clueAt cell.val = none) ∧
  (∀ a ∈ answer.black, ∀ b ∈ answer.black, ¬Adjacent a.val b.val) ∧
  4 ≤ ({ cell : puzzle.Cell | LoopCondition puzzle answer.black cell } : Set puzzle.Cell).ncard ∧
  answer.next.IsCycle ∧
  (∀ cell : LoopCell puzzle answer.black,
    Adjacent cell.val.val (answer.next cell).val.val) ∧
  (∀ given ∈ puzzle.givens,
    (answer.black.filter fun cell => OnRay given.point cell.val given.direction).card =
      given.count)

def segmentCode (center a b : Point) : Nat :=
  if a.x = center.x ∧ b.x = center.x then 0
  else if a.y = center.y ∧ b.y = center.y then 5
  else if a.y < center.y ∨ b.y < center.y then
    if center.x < a.x ∨ center.x < b.x then 1 else 2
  else if center.x < a.x ∨ center.x < b.x then 3 else 4

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 12
    width := 12
    givens :=
      [ ⟨⟨0, 4⟩, .south, 1⟩,
        ⟨⟨2, 5⟩, .east, 1⟩,
        ⟨⟨2, 10⟩, .north, 1⟩,
        ⟨⟨4, 6⟩, .west, 2⟩,
        ⟨⟨4, 11⟩, .west, 3⟩,
        ⟨⟨5, 9⟩, .south, 2⟩,
        ⟨⟨6, 2⟩, .east, 2⟩,
        ⟨⟨7, 0⟩, .north, 2⟩,
        ⟨⟨7, 5⟩, .north, 3⟩,
        ⟨⟨9, 1⟩, .north, 0⟩,
        ⟨⟨9, 6⟩, .south, 1⟩,
        ⟨⟨11, 7⟩, .west, 3⟩ ]
    grays := [ ⟨1, 2⟩, ⟨3, 3⟩, ⟨3, 8⟩, ⟨5, 4⟩, ⟨6, 7⟩, ⟨8, 3⟩, ⟨8, 8⟩, ⟨10, 9⟩ ] }

def cellCode (puzzle : Puzzle) (answer : Solution puzzle) (cell : puzzle.Cell) : Nat :=
  if hl : LoopCondition puzzle answer.black cell then
    let vertex : LoopCell puzzle answer.black := ⟨cell, hl⟩
    segmentCode cell.val (answer.next vertex).val.val (answer.next.symm vertex).val.val
  else if puzzle.clueAt cell.val ≠ none then 12
  else if cell.val ∈ puzzle.grays then 11
  else 10

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      (cellCode puzzle answer)

/-- Original path indices, BLACK = 10, GRAY = 11, INDICATIVE = 12. -/
def pythonReference : List (List Nat) :=
  [ [10, 3, 5, 4, 12, 10, 3, 5, 5, 5, 5, 4],
    [3, 2, 11, 1, 5, 5, 2, 3, 5, 4, 10, 0],
    [0, 3, 5, 5, 4, 12, 3, 2, 10, 0, 12, 0],
    [1, 2, 10, 11, 0, 10, 1, 4, 11, 0, 3, 2],
    [10, 3, 4, 10, 1, 4, 12, 0, 10, 1, 2, 12],
    [3, 2, 1, 4, 11, 1, 4, 1, 4, 12, 3, 4],
    [1, 4, 12, 1, 4, 10, 0, 11, 0, 10, 0, 0],
    [12, 0, 3, 5, 2, 12, 1, 4, 1, 4, 0, 0],
    [3, 2, 0, 11, 10, 3, 5, 2, 11, 1, 2, 0],
    [0, 12, 1, 5, 5, 2, 12, 3, 4, 10, 3, 2],
    [1, 4, 3, 5, 4, 3, 5, 2, 0, 11, 1, 4],
    [10, 1, 2, 10, 1, 2, 10, 12, 1, 5, 5, 2] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      ⟨⟨0, 4⟩, .south, 13⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Yajilin
