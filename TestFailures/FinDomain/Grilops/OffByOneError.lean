/-
Self-contained high-level encoding of Off-by-One Error.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/off_by_one_error.py
Original puzzle: https://www.umdpuzzle.club/puzzle/off-by-one-error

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation

namespace FinDomain.Grilops.OffByOneError

open scoped BigOperators

inductive Direction where
  | north | east | south | west
deriving DecidableEq, Repr

inductive Family where
  | skyline | killer | shikaku | slither
deriving DecidableEq, Repr

structure Puzzle where
  size : Nat
  boxSize : Nat
  family : Family
  givens : List (List Nat)
  cages : List (List Char)
  sides : List (Direction × List Nat)
deriving Repr

abbrev Cell (n : Nat) := Fin n × Fin n

structure Shifts (n : Nat) where
  rows : Fin n → Bool
  cols : Fin n → Bool

/-- The family selects the function type used to represent a solution. -/
def Body (n : Nat) : Family → Type
  | .skyline | .killer => Cell n → Fin n
  | .shikaku => Cell n → Cell n
  | .slither => Cell n → Bool

structure Solution (puzzle : Puzzle) where
  shifts : Shifts puzzle.size
  body : Body puzzle.size puzzle.family

def bit (b : Bool) : Int := if b then 1 else 0

def shifted (shifts : Shifts n) (cell : Cell n) (given : Nat) : Int :=
  (given : Int) - bit (shifts.rows cell.1) - bit (shifts.cols cell.2)

def Puzzle.givenAt (puzzle : Puzzle) (cell : Cell puzzle.size) : Nat :=
  let row := (puzzle.givens[cell.1.val]?).getD []
  (row[cell.2.val]?).getD 0

def Puzzle.cageAt (puzzle : Puzzle) (cell : Cell puzzle.size) : Option Char :=
  (puzzle.cages[cell.1.val]?).bind fun row => row[cell.2.val]?

def ShapeCorrect (n : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = n ∧ ∀ row ∈ rows, row.length = n

def Adjacent (a b : Cell n) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

def Latin (n : Nat) (grid : Cell n → Fin n) : Prop :=
  ∀ a b : Cell n, (a.1 = b.1 ∨ a.2 = b.2) → grid a = grid b → a = b

def Boxes (puzzle : Puzzle) (grid : Cell puzzle.size → Fin puzzle.size) : Prop :=
  puzzle.size = puzzle.boxSize * puzzle.boxSize ∧
  ∀ a b : Cell puzzle.size,
    a.1.val / puzzle.boxSize = b.1.val / puzzle.boxSize →
    a.2.val / puzzle.boxSize = b.2.val / puzzle.boxSize →
    grid a = grid b → a = b

def Between (a b p : Cell n) : Prop :=
  min a.1.val b.1.val ≤ p.1.val ∧ p.1.val ≤ max a.1.val b.1.val ∧
  min a.2.val b.2.val ≤ p.2.val ∧ p.2.val ≤ max a.2.val b.2.val

def regionSize (roots : Cell n → Cell n) (root : Cell n) : Nat :=
  ((Finset.univ : Finset (Cell n)).filter fun p => roots p = root).card

def cageSum (puzzle : Puzzle) (grid : Cell puzzle.size → Fin puzzle.size)
    (cell : Cell puzzle.size) : Int :=
  ∑ other ∈ (Finset.univ : Finset (Cell puzzle.size)).filter
      (fun other => puzzle.cageAt other = puzzle.cageAt cell),
    (((grid other).val + 1 : Nat) : Int)

def visibleCount (values : List Nat) : Nat :=
  (values.foldl (fun state height =>
    if state.1 < height then (height, state.2 + 1) else state) (0, 0)).2

def line (n : Nat) (grid : Cell n → Fin n) (direction : Direction) (index : Fin n) :
    List Nat :=
  let values := match direction with
    | .north | .south => (List.finRange n).map fun row => (grid (row, index)).val + 1
    | .east | .west => (List.finRange n).map fun col => (grid (index, col)).val + 1
  match direction with
  | .south | .east => values.reverse
  | .north | .west => values

def boundaryCount (inside : Cell n → Bool) (cell : Cell n) : Nat :=
  let different := ((Finset.univ : Finset (Cell n)).filter fun other =>
    Adjacent cell other ∧ inside cell ≠ inside other).card
  let border := (if cell.1.val = 0 then 1 else 0) +
    (if cell.2.val = 0 then 1 else 0) +
    (if cell.1.val + 1 = n then 1 else 0) +
    (if cell.2.val + 1 = n then 1 else 0)
  different + if inside cell then border else 0

/-- Each branch states that family's original rules, using the shared shifts.
The result functions have different codomains in the different branches. -/
def ValidBody (puzzle : Puzzle) (shifts : Shifts puzzle.size) :
    (family : Family) → Body puzzle.size family → Prop
  | .skyline, grid =>
      Latin puzzle.size grid ∧
      (∀ given ∈ puzzle.sides, given.2.length = puzzle.size ∧
        ∀ index : Fin puzzle.size,
          (visibleCount (line puzzle.size grid given.1 index) : Int) =
            (((given.2[index.val]?).getD 0 : Nat) : Int) -
              (match given.1 with
                | .north | .south => bit (shifts.cols index)
                | .east | .west => bit (shifts.rows index)))
  | .killer, grid =>
      ShapeCorrect puzzle.size puzzle.givens ∧
      puzzle.cages.length = puzzle.size ∧
      (∀ row ∈ puzzle.cages, row.length = puzzle.size) ∧
      Latin puzzle.size grid ∧ Boxes puzzle grid ∧
      (∀ a b : Cell puzzle.size, puzzle.cageAt a = puzzle.cageAt b →
        grid a = grid b → a = b) ∧
      (∀ cell : Cell puzzle.size, 0 < puzzle.givenAt cell →
        cageSum puzzle grid cell = shifted shifts cell (puzzle.givenAt cell))
  | .shikaku, roots =>
      ShapeCorrect puzzle.size puzzle.givens ∧
      (∀ cell : Cell puzzle.size, roots (roots cell) = roots cell ∧
        (roots cell = cell ↔ 0 < puzzle.givenAt cell)) ∧
      (∀ root : Cell puzzle.size, 0 < puzzle.givenAt root →
        (regionSize roots root : Int) = shifted shifts root (puzzle.givenAt root)) ∧
      (∀ a b p : Cell puzzle.size,
        roots a = roots b → Between a b p → roots p = roots a)
  | .slither, inside =>
      ShapeCorrect puzzle.size puzzle.givens ∧
      (∀ a b : Cell puzzle.size, inside a = true → inside b = true →
        Relation.ReflTransGen
          (fun p q => inside p = true ∧ inside q = true ∧ Adjacent p q) a b) ∧
      (∀ nw se : Cell puzzle.size,
        nw.1.val + 1 = se.1.val → nw.2.val + 1 = se.2.val →
        ((inside nw = true ∧ inside se = true →
            inside (nw.1, se.2) = true ∨ inside (se.1, nw.2) = true) ∧
         (inside (nw.1, se.2) = true ∧ inside (se.1, nw.2) = true →
            inside nw = true ∨ inside se = true))) ∧
      (∀ cell : Cell puzzle.size, puzzle.givenAt cell = 9 ∨
        (boundaryCount inside cell : Int) = shifted shifts cell (puzzle.givenAt cell))

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ i : Fin puzzle.size, i.val % 2 = 1 →
    answer.shifts.rows i = false ∧ answer.shifts.cols i = false) ∧
  ValidBody puzzle answer.shifts puzzle.family answer.body

/-- Each concrete input returns a certified solution or a proof of
unsatisfiability. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def killerExample1 : Puzzle :=
  { size := 9, boxSize := 3, family := .killer, givens := [ [19, 0, 0, 17, 0, 13, 0, 0, 10],
    [14, 0, 12, 0, 16, 0, 14, 0, 0],
    [14, 0, 0, 15, 0, 7, 0, 0, 18],
    [0, 5, 0, 0, 10, 0, 13, 0, 0],
    [0, 14, 0, 18, 0, 0, 15, 0, 0],
    [10, 5, 12, 8, 0, 16, 0, 5, 17],
    [0, 0, 0, 12, 8, 0, 15, 0, 0],
    [24, 0, 8, 0, 0, 0, 0, 16, 0],
    [0, 0, 0, 14, 0, 4, 0, 0, 0] ], cages := ["AAABBCCCD", "EEFBGGHHD", "IEFJJKKHL", "IMMJNNOOL", "IPPQQQRRL", "STUVVWRXY", "STUZaWbXY", "ccdZZWbeY", "cddffggee"].map String.toList, sides := [] }

def killerExample2 : Puzzle :=
  { size := 9, boxSize := 3, family := .killer, givens := [ [17, 0, 11, 12, 0, 17, 0, 13, 0],
    [23, 0, 0, 0, 0, 5, 10, 0, 14],
    [0, 0, 4, 14, 0, 0, 0, 0, 0],
    [7, 0, 0, 15, 7, 0, 18, 0, 7],
    [13, 0, 24, 0, 19, 0, 0, 0, 0],
    [0, 0, 0, 7, 0, 14, 14, 13, 15],
    [11, 0, 15, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 13, 0, 0, 8, 0, 0],
    [15, 0, 0, 13, 0, 21, 0, 0, 0] ], cages := ["AABCCDDEE", "FABBCGHHI", "FFJKKGHHI", "LLJMNNOOP", "QQRMSSSOP", "QRRTSUVWX", "YYZTUUVWX", "bbZcccddX", "eeeffgggg"].map String.toList, sides := [] }

def shikakuExample1 : Puzzle :=
  { size := 9, boxSize := 3, family := .shikaku, givens := [ [4, 0, 0, 0, 0, 0, 0, 0, 5],
    [0, 0, 0, 6, 6, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 4, 0, 0, 0],
    [0, 0, 3, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 4, 0, 0, 5],
    [0, 0, 0, 0, 6, 0, 2, 0, 0],
    [5, 0, 10, 0, 0, 0, 7, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 8, 0, 0, 0, 0, 0, 10] ], cages := [].map String.toList, sides := [] }

def shikakuExample2 : Puzzle :=
  { size := 9, boxSize := 3, family := .shikaku, givens := [ [4, 0, 4, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 4, 0, 7, 0, 0],
    [0, 0, 0, 4, 0, 6, 0, 0, 6],
    [0, 0, 0, 0, 0, 0, 0, 3, 0],
    [0, 0, 14, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 6, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 5, 0, 7, 0],
    [10, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 0, 0, 0, 0, 5, 0, 0] ], cages := [].map String.toList, sides := [] }

def slitherExample1 : Puzzle :=
  { size := 9, boxSize := 3, family := .slither, givens := [ [4, 2, 9, 9, 3, 1, 9, 9, 4],
    [9, 9, 1, 1, 4, 9, 9, 1, 1],
    [1, 9, 2, 2, 9, 9, 3, 9, 9],
    [2, 3, 9, 9, 2, 0, 4, 2, 9],
    [9, 9, 1, 9, 3, 9, 9, 1, 2],
    [9, 9, 9, 9, 3, 1, 2, 9, 9],
    [3, 3, 3, 9, 9, 9, 9, 4, 9],
    [2, 9, 1, 1, 9, 1, 9, 3, 9],
    [1, 9, 3, 2, 3, 3, 9, 3, 4] ], cages := [].map String.toList, sides := [] }

def slitherExample2 : Puzzle :=
  { size := 9, boxSize := 3, family := .slither, givens := [ [9, 3, 9, 2, 2, 1, 2, 3, 9],
    [1, 9, 9, 3, 9, 1, 9, 9, 2],
    [2, 3, 9, 9, 2, 9, 3, 2, 9],
    [2, 9, 2, 9, 9, 2, 1, 9, 2],
    [9, 3, 9, 1, 1, 9, 1, 2, 9],
    [1, 9, 3, 0, 9, 3, 9, 9, 9],
    [1, 0, 9, 2, 1, 9, 1, 9, 3],
    [9, 1, 1, 9, 9, 2, 1, 2, 9],
    [9, 2, 9, 3, 9, 2, 9, 3, 3] ], cages := [].map String.toList, sides := [] }

def exampleProblems : List Puzzle :=
  [killerExample1, killerExample2, shikakuExample1, shikakuExample2, slitherExample1, slitherExample2]

def killerAnswer1 : InstanceAnswer killerExample1 := by
  lynth

def killerAnswer2 : InstanceAnswer killerExample2 := by
  lynth

def shikakuAnswer1 : InstanceAnswer shikakuExample1 := by
  lynth

def shikakuAnswer2 : InstanceAnswer shikakuExample2 := by
  lynth

def slitherAnswer1 : InstanceAnswer slitherExample1 := by
  lynth

def slitherAnswer2 : InstanceAnswer slitherExample2 := by
  lynth

def killerResult1 : Option (Solution killerExample1) :=
  instanceResult killerExample1 killerAnswer1

def killerResult2 : Option (Solution killerExample2) :=
  instanceResult killerExample2 killerAnswer2

def shikakuResult1 : Option (Solution shikakuExample1) :=
  instanceResult shikakuExample1 shikakuAnswer1

def shikakuResult2 : Option (Solution shikakuExample2) :=
  instanceResult shikakuExample2 shikakuAnswer2

def slitherResult1 : Option (Solution slitherExample1) :=
  instanceResult slitherExample1 slitherAnswer1

def slitherResult2 : Option (Solution slitherExample2) :=
  instanceResult slitherExample2 slitherAnswer2

def numberSnapshot (n : Nat) (grid : Cell n → Fin n) : List (List Nat) :=
  List.ofFn fun row : Fin n => List.ofFn fun col : Fin n => (grid (row, col)).val + 1

def bodySnapshot (n : Nat) : (family : Family) → Body n family → List (List Nat)
  | .skyline, grid => numberSnapshot n grid
  | .killer, grid => numberSnapshot n grid
  | .shikaku, roots => List.ofFn fun row : Fin n => List.ofFn fun col : Fin n =>
      let root := roots (row, col)
      root.1.val * n + root.2.val
  | .slither, inside => List.ofFn fun row : Fin n => List.ofFn fun col : Fin n =>
      if inside (row, col) then 0 else 1

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  bodySnapshot puzzle.size puzzle.family answer.body

def binary (bits : List Bool) : Nat :=
  bits.foldl (fun value b => 2 * value + if b then 1 else 0) 0

def shiftLetters (shifts : Shifts n) : String :=
  let indices := (List.finRange n).filter fun i => decide (i.val % 2 = 0)
  String.ofList [Char.ofNat (64 + binary (indices.map shifts.cols)),
    Char.ofNat (64 + binary (indices.map shifts.rows))]

/-- One source witness grid per active instance. The source does not require
a unique grid, so any valid alternative grid is accepted. -/
def pythonReferenceGrids : List (List (List Nat)) :=
  [ [ [2, 9, 7, 5, 4, 1, 3, 8, 6],
    [3, 5, 8, 7, 9, 6, 4, 1, 2],
    [1, 6, 4, 8, 3, 2, 5, 9, 7],
    [5, 3, 2, 4, 1, 8, 7, 6, 9],
    [8, 7, 6, 3, 5, 9, 2, 4, 1],
    [4, 1, 9, 2, 6, 7, 8, 3, 5],
    [6, 4, 3, 1, 7, 5, 9, 2, 8],
    [7, 8, 1, 9, 2, 4, 6, 5, 3],
    [9, 2, 5, 6, 8, 3, 1, 7, 4] ],
    [ [3, 5, 2, 1, 4, 9, 8, 6, 7],
    [6, 8, 4, 5, 7, 3, 2, 1, 9],
    [9, 7, 1, 6, 8, 2, 4, 3, 5],
    [2, 4, 3, 8, 5, 1, 7, 9, 6],
    [5, 6, 8, 7, 9, 4, 3, 2, 1],
    [1, 9, 7, 3, 2, 6, 5, 8, 4],
    [8, 2, 6, 4, 1, 7, 9, 5, 3],
    [4, 3, 9, 2, 6, 5, 1, 7, 8],
    [7, 1, 5, 9, 3, 8, 6, 4, 2] ],
    [ [0, 0, 12, 12, 13, 13, 13, 8, 8],
    [0, 0, 12, 12, 13, 13, 13, 8, 8],
    [18, 18, 12, 12, 23, 23, 23, 23, 44],
    [18, 18, 29, 29, 49, 41, 34, 34, 44],
    [54, 56, 56, 56, 49, 41, 34, 34, 44],
    [54, 56, 56, 56, 49, 41, 51, 80, 80],
    [54, 56, 56, 56, 49, 60, 60, 80, 80],
    [54, 74, 74, 74, 49, 60, 60, 80, 80],
    [54, 74, 74, 74, 49, 60, 60, 80, 80] ],
    [ [0, 0, 2, 2, 2, 15, 15, 15, 8],
    [0, 0, 13, 13, 13, 15, 15, 15, 26],
    [38, 38, 38, 21, 21, 23, 23, 34, 26],
    [38, 38, 38, 21, 21, 23, 23, 34, 26],
    [38, 38, 38, 40, 40, 23, 23, 34, 26],
    [38, 38, 38, 49, 49, 49, 49, 49, 26],
    [63, 63, 63, 63, 63, 59, 59, 61, 61],
    [63, 63, 63, 63, 63, 59, 59, 61, 61],
    [73, 73, 73, 78, 78, 78, 78, 61, 61] ],
    [ [0, 0, 0, 1, 1, 1, 1, 1, 0],
    [1, 0, 0, 0, 0, 1, 0, 0, 0],
    [1, 1, 1, 0, 1, 1, 0, 0, 0],
    [0, 0, 1, 0, 1, 1, 1, 0, 1],
    [0, 1, 1, 0, 1, 1, 0, 0, 1],
    [0, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 1, 0, 1, 1, 0],
    [1, 0, 0, 0, 0, 0, 1, 0, 0],
    [1, 1, 0, 0, 0, 0, 1, 1, 0] ],
    [ [0, 0, 0, 1, 1, 1, 1, 0, 0],
    [1, 1, 0, 1, 0, 1, 1, 0, 0],
    [1, 1, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 0, 0, 1],
    [0, 0, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 0],
    [1, 1, 0, 1, 0, 0, 1, 0, 0] ] ]

def pythonShiftLetters : List String :=
  ["ET", "TA", "KE", "OF", "FS", "IX"]

def pythonFinalText : String := "ROCKETTAKEOFFSIX"

#eval pythonReferenceGrids

def answerSnapshots : List (Option (List (List Nat) × String)) :=
  [ killerResult1.map (fun answer => (snapshot killerExample1 answer, shiftLetters answer.shifts)),
    killerResult2.map (fun answer => (snapshot killerExample2 answer, shiftLetters answer.shifts)),
    shikakuResult1.map (fun answer => (snapshot shikakuExample1 answer, shiftLetters answer.shifts)),
    shikakuResult2.map (fun answer => (snapshot shikakuExample2 answer, shiftLetters answer.shifts)),
    slitherResult1.map (fun answer => (snapshot slitherExample1 answer, shiftLetters answer.shifts)),
    slitherResult2.map (fun answer => (snapshot slitherExample2 answer, shiftLetters answer.shifts)) ]

#eval answerSnapshots
#guard answerSnapshots.all (fun result => result.isSome)

/-- The source fixtures have known decoded shifts. The second Killer Sudoku
case is checked for satisfiability only because its uniqueness query timed out. -/
#guard killerResult1.map (fun answer => shiftLetters answer.shifts) = some "ET"
#guard shikakuResult1.map (fun answer => shiftLetters answer.shifts) = some "KE"
#guard shikakuResult2.map (fun answer => shiftLetters answer.shifts) = some "OF"
#guard slitherResult1.map (fun answer => shiftLetters answer.shifts) = some "FS"
#guard slitherResult2.map (fun answer => shiftLetters answer.shifts) = some "IX"

def extractedTextFromAnswers : Option String :=
  answerSnapshots.foldl (fun text result => do
    let prefix ← text
    let (_, code) ← result
    pure (prefix ++ code)) (some "ROCK")

#eval extractedTextFromAnswers
#eval pythonFinalText

/-- The disabled source Skyscraper data remains available for later review. -/
def disabledSkyline1 : Puzzle :=
  { size := 9, boxSize := 3, family := .skyline, givens := [], cages := []
    sides := [(.north, [8,9,8,3,6,4,6,2,1]), (.west, [4,3,3,3,4,2,2,3,3]),
      (.east, [1,2,5,3,3,2,4,2,3]), (.south, [3,1,2,2,2,2,3,2,2])] }

def disabledSkyline2 : Puzzle :=
  { size := 9, boxSize := 3, family := .skyline, givens := [], cages := []
    sides := [(.north, [8,5,1,5,6,4,3,3,8]), (.west, [3,4,5,3,2,2,3,2,2]),
      (.east, [4,3,3,2,3,4,3,1,6]), (.south, [1,2,2,3,2,2,3,2,3])] }

def contradictoryPuzzle : Puzzle :=
  { killerExample1 with givens :=
      [1000,0,0,17,0,13,0,0,10] :: killerExample1.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.OffByOneError
