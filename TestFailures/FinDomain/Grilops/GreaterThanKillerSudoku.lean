/-
Self-contained high-level encoding of the grilops GreaterThanKillerSudoku example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/greater_than_killer_sudoku.py
Original puzzle: https://www.mumspuzzlehunt.com/puzzles/III.S%20Killer%20Cluedoku.pdf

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
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FinDomain.Grilops.GreaterThanKillerSudoku

open scoped BigOperators

inductive Comparison where
  | equal | greater
deriving DecidableEq, Repr

structure CageRelation where
  left : Char
  comparison : Comparison
  right : Char
deriving Repr

structure Puzzle where
  boxSize : Nat
  cages : Array (Array Char)
  sums : List (Char × Nat)
  relations : List CageRelation
deriving Repr

def Puzzle.size (puzzle : Puzzle) : Nat := puzzle.boxSize * puzzle.boxSize
abbrev Coordinate (puzzle : Puzzle) := Fin puzzle.size × Fin puzzle.size
abbrev Digit (puzzle : Puzzle) := { n : Nat // 1 ≤ n ∧ n ≤ puzzle.size }
abbrev Solution (puzzle : Puzzle) :=
  Matrix (Fin puzzle.size) (Fin puzzle.size) (Digit puzzle)

def Puzzle.cageAt (puzzle : Puzzle) (p : Coordinate puzzle) : Option Char :=
  (puzzle.cages[p.1.val]?).bind fun row => row[p.2.val]?

def cageSum (puzzle : Puzzle) (answer : Solution puzzle) (label : Char) : Nat :=
  ∑ p ∈ (Finset.univ : Finset (Coordinate puzzle)).filter
      (fun p => puzzle.cageAt p = some label),
    (answer p.1 p.2).val

def SameBox (puzzle : Puzzle) (a b : Coordinate puzzle) : Prop :=
  a.1.val / puzzle.boxSize = b.1.val / puzzle.boxSize ∧
  a.2.val / puzzle.boxSize = b.2.val / puzzle.boxSize

def Comparison.holds : Comparison → Nat → Nat → Prop
  | .equal, a, b => a = b
  | .greater, a, b => a > b

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.cages.size = puzzle.size ∧
  (∀ row ∈ puzzle.cages.toList, row.size = puzzle.size) ∧
  (∀ row, Function.Injective (answer row)) ∧
  (∀ col, Function.Injective (answer.transpose col)) ∧
  (∀ a b : Coordinate puzzle, SameBox puzzle a b →
    answer a.1 a.2 = answer b.1 b.2 → a = b) ∧
  (∀ a b : Coordinate puzzle, puzzle.cageAt a = puzzle.cageAt b →
    answer a.1 a.2 = answer b.1 b.2 → a = b) ∧
  (∀ given ∈ puzzle.sums, cageSum puzzle answer given.1 = given.2) ∧
  (∀ relation ∈ puzzle.relations, relation.comparison.holds
    (cageSum puzzle answer relation.left) (cageSum puzzle answer relation.right))

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { boxSize := 3
    cages := #["AABCCDDEE", "FFBGGHIJK", "FLMNHHIJK", "LLMNNOIPP", "QQRNSOTTU", "VWRSSXTUU", "VWYYSXZaa", "bccddXZee", "bbbdffZgg"].map (List.toArray ∘ String.toList)
    sums := [ ('B', 6), ('D', 16), ('F', 14), ('H', 17), ('I', 9), ('J', 12), ('K', 9), ('L', 20), ('M', 13), ('N', 29), ('O', 4), ('R', 8), ('S', 12), ('V', 8), ('W', 14), ('Y', 17), ('b', 11), ('d', 11), ('e', 8) ]
    relations :=
      [ ⟨'C', .equal, 'G'⟩,
        ⟨'J', .greater, 'E'⟩,
        ⟨'E', .greater, 'K'⟩,
        ⟨'W', .greater, 'c'⟩,
        ⟨'c', .greater, 'b'⟩,
        ⟨'f', .greater, 'd'⟩,
        ⟨'X', .greater, 'f'⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  List.ofFn fun row => List.ofFn fun col => (answer row col).val

/-- Captured from the original Python example, which reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [8, 1, 2, 4, 3, 9, 7, 6, 5],
    [3, 5, 4, 1, 6, 7, 2, 9, 8],
    [6, 9, 7, 5, 8, 2, 4, 3, 1],
    [4, 7, 6, 8, 9, 1, 3, 5, 2],
    [9, 2, 5, 7, 4, 3, 1, 8, 6],
    [1, 8, 3, 2, 5, 6, 9, 7, 4],
    [7, 6, 8, 9, 1, 4, 5, 2, 3],
    [5, 4, 9, 3, 2, 8, 6, 1, 7],
    [2, 3, 1, 6, 7, 5, 8, 4, 9] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with sums := ('B', 0) :: examplePuzzle.sums.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.GreaterThanKillerSudoku
