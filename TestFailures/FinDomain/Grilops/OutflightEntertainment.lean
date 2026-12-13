/-
Self-contained high-level encoding of the grilops OutflightEntertainment example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/outflight_entertainment.py
Original puzzle: https://puzzlehunt.club.cc.cmu.edu/puzzle/11030/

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
import Mathlib.Logic.Relation

namespace FinDomain.Grilops.OutflightEntertainment

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  boxRows : Nat
  boxCols : Nat
  cages : List (List Char)
  peaks : List Point
deriving Repr

def Puzzle.height (puzzle : Puzzle) : Nat := puzzle.boxRows * puzzle.boxCols
def Puzzle.width (puzzle : Puzzle) : Nat := puzzle.height
def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

abbrev Number (puzzle : Puzzle) := { n : Nat // 1 ≤ n ∧ n ≤ puzzle.height }
abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Number puzzle

def Puzzle.cageAt (puzzle : Puzzle) (p : Point) : Option Char :=
  (puzzle.cages[p.y]?).bind fun row => row[p.x]?

def SameBox (puzzle : Puzzle) (a b : Point) : Prop :=
  a.y / puzzle.boxRows = b.y / puzzle.boxRows ∧
  a.x / puzzle.boxCols = b.x / puzzle.boxCols

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.cages.length = puzzle.height ∧
  (∀ row ∈ puzzle.cages, row.length = puzzle.width) ∧
  (∀ a b : puzzle.Cell,
    (a.val.y = b.val.y ∨ a.val.x = b.val.x ∨ SameBox puzzle a.val b.val) →
    answer a = answer b → a = b) ∧
  (∀ cage ∈ puzzle.cages.flatten.eraseDups,
    ∃! peak, peak ∈ puzzle.peaks ∧ puzzle.cageAt peak = some cage) ∧
  (∀ peak ∈ puzzle.peaks, ∃ root : puzzle.Cell, root.val = peak ∧
    ∀ cell : puzzle.Cell, puzzle.cageAt cell.val = puzzle.cageAt peak →
      Relation.ReflTransGen
        (fun a b => Adjacent a.val b.val ∧
          puzzle.cageAt a.val = puzzle.cageAt b.val ∧ (answer a).val < (answer b).val)
        cell root)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { boxRows := 2, boxCols := 3
    cages := ["AABCCD", "EFBCGD", "EFFHGI", "EJJHGI", "EKJHGL", "KKJLLL"].map String.toList
    peaks := [⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨2, 1⟩, ⟨2, 3⟩, ⟨3, 0⟩, ⟨3, 5⟩, ⟨4, 2⟩, ⟨5, 1⟩, ⟨5, 4⟩] }

def numberAt (puzzle : Puzzle) (answer : Solution puzzle) (p : Point) : Nat :=
  if hp : p ∈ puzzle.points then (answer ⟨p, hp⟩).val else 0

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (List.range puzzle.width).map fun x => numberAt puzzle answer ⟨y, x⟩

def extractText (puzzle : Puzzle) (answer : Solution puzzle)
    (groups : List (List Point)) : String :=
  String.ofList (groups.map fun group =>
    Char.ofNat (64 + (group.map (numberAt puzzle answer)).sum))

def exampleExtraction : List (List Point) :=
  [[⟨5, 2⟩, ⟨0, 3⟩], [⟨3, 2⟩, ⟨1, 4⟩], [⟨0, 1⟩, ⟨1, 5⟩, ⟨4, 2⟩], [⟨3, 5⟩, ⟨1, 0⟩], [⟨5, 5⟩, ⟨3, 4⟩, ⟨5, 1⟩], [⟨0, 5⟩, ⟨4, 4⟩]]

def pythonReference : List (List Nat) :=
  [ [4, 6, 5, 2, 1, 3],
    [1, 2, 3, 4, 5, 6],
    [3, 5, 2, 6, 4, 1],
    [6, 1, 4, 5, 3, 2],
    [5, 3, 6, 1, 2, 4],
    [2, 4, 1, 3, 6, 5] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

#eval exampleResult.map (fun answer => extractText examplePuzzle answer exampleExtraction)
#guard exampleResult.map (fun answer => extractText examplePuzzle answer exampleExtraction) = some "CIRCLE"

def contradictoryPuzzle : Puzzle := { examplePuzzle with peaks := [] }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.OutflightEntertainment
