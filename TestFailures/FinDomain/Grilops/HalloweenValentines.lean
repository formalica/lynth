/-
Self-contained high-level encoding of the grilops HalloweenValentines example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/halloween_valentines.py
Original puzzle: http://web.mit.edu/puzzle/www/2019/problem/halloween_valentines_day.html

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
import Mathlib.Logic.Function.Iterate

namespace FinDomain.Grilops.HalloweenValentines

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

structure Puzzle where
  words : List String
  start : Point
  next : Point
deriving Repr

def Puzzle.height (puzzle : Puzzle) : Nat := puzzle.words.length
def Puzzle.width (puzzle : Puzzle) : Nat := ((puzzle.words.head?).getD "").toList.length

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

abbrev Solution (puzzle : Puzzle) := Equiv.Perm puzzle.Cell

def Puzzle.letterAt (puzzle : Puzzle) (p : Point) : Char :=
  let row := ((puzzle.words[p.y]?).getD "").toList
  (row[p.x]?).getD ' '

def IsTurn (puzzle : Puzzle) (answer : Solution puzzle) (cell : puzzle.Cell) : Prop :=
  ¬((answer.symm cell).val.y + (answer cell).val.y = 2 * cell.val.y ∧
    (answer.symm cell).val.x + (answer cell).val.x = 2 * cell.val.x)

def orderedLoop (puzzle : Puzzle) (answer : Solution puzzle) : List puzzle.Cell :=
  if hp : puzzle.start ∈ puzzle.points then
    (List.range puzzle.points.length).map fun n =>
      ((answer : puzzle.Cell → puzzle.Cell)^[n]) ⟨puzzle.start, hp⟩
  else []

def turns (puzzle : Puzzle) (answer : Solution puzzle) : List puzzle.Cell :=
  (orderedLoop puzzle answer).filter fun cell => decide (IsTurn puzzle answer cell)

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  4 ≤ puzzle.points.length ∧
  (∀ row ∈ puzzle.words, row.toList.length = puzzle.width) ∧
  answer.IsCycle ∧
  (∀ cell : puzzle.Cell, Adjacent cell.val (answer cell).val) ∧
  (∃ start : puzzle.Cell, start.val = puzzle.start ∧ (answer start).val = puzzle.next) ∧
  (turns puzzle answer).length =
    2 * (puzzle.words.flatMap String.toList).countP (fun c => c == 'O') ∧
  (∀ cell : puzzle.Cell, puzzle.letterAt cell.val = 'O' → IsTurn puzzle answer cell) ∧
  (∀ i : Fin (turns puzzle answer).length,
    puzzle.letterAt ((turns puzzle answer)[i.val]'i.isLt).val = 'O' ↔ i.val % 2 = 1)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { words := ["HATAMOTO", "IONESKYE", "JARGONIC", "KLONDIKE", "LUCHADOR", "MOCKTAIL", "NURSEJOY", "OMOPLATE"], start := ⟨5, 6⟩, next := ⟨5, 5⟩ }

def segmentCode (center a b : Point) : Nat :=
  if a.x = center.x ∧ b.x = center.x then 0
  else if a.y = center.y ∧ b.y = center.y then 5
  else if a.y < center.y ∨ b.y < center.y then
    if center.x < a.x ∨ center.x < b.x then 1 else 2
  else if center.x < a.x ∨ center.x < b.x then 3 else 4

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun p => decide (p.val.y = y)).map fun cell =>
      segmentCode cell.val (answer.symm cell).val (answer cell).val

def extraction (puzzle : Puzzle) (answer : Solution puzzle) : String :=
  String.ofList ((turns puzzle answer).map (fun cell => puzzle.letterAt cell.val) |>.filter
    fun c => c != 'O')

def pythonReference : List (List Nat) :=
  [ [3, 5, 5, 5, 5, 4, 3, 4],
    [0, 3, 5, 5, 4, 0, 0, 0],
    [0, 0, 3, 5, 2, 0, 0, 0],
    [0, 0, 1, 5, 5, 2, 0, 0],
    [0, 1, 5, 5, 5, 5, 2, 0],
    [0, 3, 5, 5, 5, 5, 4, 0],
    [0, 0, 3, 5, 5, 5, 2, 0],
    [1, 2, 1, 5, 5, 5, 5, 2] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

#eval exampleResult.map (extraction examplePuzzle)
#guard exampleResult.map (extraction examplePuzzle) = some "IMHIRSUTER"

def contradictoryPuzzle : Puzzle := { examplePuzzle with next := examplePuzzle.start }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.HalloweenValentines
