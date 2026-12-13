/-
Self-contained high-level encoding of the grilops StarBattle example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/star_battle.py
Original puzzle: https://krazydad.com/starbattle/tutorial/tutorial_10x10.php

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

namespace FinDomain.Grilops.StarBattle

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  height : Nat
  width : Nat
  regions : List (List Char)
  starsPerUnit : Nat
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Puzzle.regionAt (puzzle : Puzzle) (p : Point) : Option Char :=
  (puzzle.regions[p.y]?).bind fun row => row[p.x]?

def Puzzle.rooms (puzzle : Puzzle) : List Char :=
  puzzle.regions.flatten.eraseDups

/-- The answer is a finite set of occupied cells. -/
abbrev Solution (puzzle : Puzzle) := Finset puzzle.Cell

def Touching (a b : Point) : Prop :=
  a.y ≤ b.y + 1 ∧ b.y ≤ a.y + 1 ∧ a.x ≤ b.x + 1 ∧ b.x ≤ a.x + 1

def ValidSolution (puzzle : Puzzle) (stars : Solution puzzle) : Prop :=
  puzzle.regions.length = puzzle.height ∧
  (∀ row ∈ puzzle.regions, row.length = puzzle.width) ∧
  (∀ y < puzzle.height,
    (stars.filter fun cell => cell.val.y = y).card = puzzle.starsPerUnit) ∧
  (∀ x < puzzle.width,
    (stars.filter fun cell => cell.val.x = x).card = puzzle.starsPerUnit) ∧
  (∀ room ∈ puzzle.rooms,
    (stars.filter fun cell => puzzle.regionAt cell.val = some room).card =
      puzzle.starsPerUnit) ∧
  (∀ a ∈ stars, ∀ b ∈ stars, a ≠ b → ¬Touching a.val b.val)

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
    regions := ["AAAAABBCCC", "AAAAABBBCC", "AAAAABBBBB", "DDDAEEBBBF", "DGGGEEBBFF", "GGGGEEBFFF", "GGGGGHBFFF", "GGGGGHBFFH", "JJJHHHHHHH", "HHHHIIIIII"].map String.toList
    starsPerUnit := 2 }

def snapshot (puzzle : Puzzle) (stars : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map
      fun cell => if cell ∈ stars then 1 else 0

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    [1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 1, 0, 0, 0] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A ten-cell row cannot contain eleven stars. -/
def contradictoryPuzzle : Puzzle := { examplePuzzle with starsPerUnit := 11 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.StarBattle
