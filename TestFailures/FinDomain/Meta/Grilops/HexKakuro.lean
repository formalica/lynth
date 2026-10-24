/-
Meta translation of the grilops Hex Kakuro example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/hex_kakuro.py
Original puzzle: https://www.gmpuzzles.com/blog/2015/02/hex-kakuro-serkan-yurekli/

The source example and the geometry/sightline helpers translated here are
distributed under the following license:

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

namespace FinDomain.Meta.Grilops.HexKakuro

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

structure Vector where
  dy : Int
  dx : Int
deriving DecidableEq, Repr

def Vector.negate (v : Vector) : Vector := ⟨-v.dy, -v.dx⟩

def Point.translate (p : Point) (v : Vector) : Point :=
  ⟨p.y + v.dy, p.x + v.dx⟩

inductive Direction where
  | E | W | NE | NW | SE | SW
deriving DecidableEq, Repr

/-- Doubled coordinates for the original pointy-topped hexagonal lattice. -/
def Direction.vector : Direction → Vector
  | .E => ⟨0, 2⟩
  | .W => ⟨0, -2⟩
  | .NE => ⟨-1, 1⟩
  | .NW => ⟨-1, -1⟩
  | .SE => ⟨1, 1⟩
  | .SW => ⟨1, -1⟩

structure HexagonalLattice where
  points : List Point
deriving Repr

abbrev HexagonalLattice.Cell (lattice : HexagonalLattice) :=
  { p : Point // p ∈ lattice.points }

/-- Include the starting cell and stop at the first point outside the lattice,
including a hole inside the board, as in `grilops.sightlines.count_cells`.
Every direction is nonzero, so a ray visits each lattice point at most once
and has at most `lattice.points.length` cells. -/
def HexagonalLattice.sightline
    (lattice : HexagonalLattice) (start : Point) (direction : Direction) :
    List lattice.Cell :=
  let rec walk (remaining : Nat) (p : Point) : List lattice.Cell :=
    match remaining with
    | 0 => []
    | n + 1 =>
      if hp : p ∈ lattice.points then
        ⟨p, hp⟩ :: walk n (p.translate direction.vector)
      else
        []
  walk lattice.points.length start

structure SumClue where
  start : Point
  direction : Direction
  total : Int
deriving Repr

structure Puzzle where
  lattice : HexagonalLattice
  sums : List SumClue
deriving Repr

/-- The source symbol set consists of the integers from 1 through 9. -/
abbrev Digit := { value : Int // 1 ≤ value ∧ value ≤ 9 }

/-- A digit assignment to precisely the cells of the input lattice. -/
abbrev Grid (puzzle : Puzzle) := puzzle.lattice.Cell → Digit

def lineValues (puzzle : Puzzle) (grid : Grid puzzle)
    (start : Point) (direction : Direction) : List Int :=
  (puzzle.lattice.sightline start direction).map fun p => (grid p).val

/-- These three directions cover each undirected run once, as in the source. -/
def runDirections : List Direction := [.E, .SE, .SW]

/-- The original two rule families: the sum of each clue's sightline, and
distinct digits on every maximal contiguous run in each of three directions. -/
def ValidSolution (puzzle : Puzzle) (grid : Grid puzzle) : Prop :=
  (∀ clue ∈ puzzle.sums,
    (lineValues puzzle grid clue.start clue.direction).sum = clue.total) ∧
  (∀ p ∈ puzzle.lattice.points, ∀ direction ∈ runDirections,
    p.translate (direction.vector.negate) ∉ puzzle.lattice.points →
      (lineValues puzzle grid p direction).Nodup)

/-- Soundness, completeness, and the meaning of `none` for arbitrary input
point sets and clue lists. The result type depends on the input lattice. -/
def CorrectSolver (solve : (puzzle : Puzzle) → Option (Grid puzzle)) : Prop :=
  (∀ puzzle grid, solve puzzle = some grid → ValidSolution puzzle grid) ∧
  (∀ puzzle, (∃ grid, ValidSolution puzzle grid) →
    ∃ grid, solve puzzle = some grid) ∧
  (∀ puzzle, solve puzzle = none ↔ ¬∃ grid, ValidSolution puzzle grid)

/-- Synthesize the solver itself, for every finite lattice and clue list. -/
def hexKakuroSolver :
    { solve : (puzzle : Puzzle) → Option (Grid puzzle) //
      CorrectSolver solve } := by
  lynth

def row (y : Int) (xs : List Int) : List Point :=
  xs.map fun x => ⟨y, x⟩

/-- Exactly the 32 points constructed by `examples/hex_kakuro.py`. -/
def exampleLattice : HexagonalLattice :=
  { points :=
      row 1 [-3, -1, 1, 3] ++
      row 2 [-4, -2, 0, 2, 4] ++
      row 3 [-5, -3, 3, 5] ++
      row 4 [-6, -4, -2, 2, 4, 6] ++
      row 5 [-5, -3, 3, 5] ++
      row 6 [-4, -2, 0, 2, 4] ++
      row 7 [-3, -1, 1, 3] }

/-- The original `SUMS` list, with the same start points and directions. -/
def exampleSums : List SumClue :=
  [ ⟨⟨2, -2⟩, .NW, 4⟩,
    ⟨⟨2, 0⟩, .NE, 11⟩,
    ⟨⟨2, 0⟩, .NW, 10⟩,
    ⟨⟨2, 2⟩, .NE, 3⟩,
    ⟨⟨3, 3⟩, .E, 12⟩,
    ⟨⟨4, 2⟩, .SE, 22⟩,
    ⟨⟨4, 2⟩, .E, 8⟩,
    ⟨⟨4, 2⟩, .NE, 12⟩,
    ⟨⟨5, 3⟩, .E, 12⟩,
    ⟨⟨6, 2⟩, .SE, 4⟩,
    ⟨⟨6, 0⟩, .SW, 13⟩,
    ⟨⟨6, 0⟩, .SE, 15⟩,
    ⟨⟨6, -2⟩, .SW, 10⟩,
    ⟨⟨5, -3⟩, .W, 17⟩,
    ⟨⟨4, -2⟩, .NW, 10⟩,
    ⟨⟨4, -2⟩, .W, 12⟩,
    ⟨⟨4, -2⟩, .SW, 11⟩,
    ⟨⟨3, -3⟩, .W, 16⟩ ]

def examplePuzzle : Puzzle := ⟨exampleLattice, exampleSums⟩

/-- Serialize a grid in the point-list order for display and comparison. -/
def snapshot (puzzle : Puzzle) (grid : Grid puzzle) : List (Point × Int) :=
  puzzle.lattice.points.attach.map fun p => (p.val, (grid p).val)

/-
Reference obtained by running the unmodified Python example with Z3:

   1 4 5 2
  2 3 6 1 4
 9 7     3 9
5 6 1   5 2 1
 9 8     8 4
  2 4 8 1 9
   6 5 7 3

Unique solution
-/
def pythonReference : List (Point × Int) :=
  exampleLattice.points.zip
    [ 1, 4, 5, 2,
      2, 3, 6, 1, 4,
      9, 7, 3, 9,
      5, 6, 1, 5, 2, 1,
      9, 8, 8, 4,
      2, 4, 8, 1, 9,
      6, 5, 7, 3 ]

def exampleResult : Option (Grid examplePuzzle) :=
  hexKakuroSolver.val examplePuzzle

-- Display the synthesized solver's answer, then compare it to the unique
-- Python solution. The second evaluation should print `true`.
#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- The first source clue requires sum 4; adding sum 5 on the same sightline
makes an unsatisfiable input for the same synthesized solver. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with sums := exampleSums ++ [⟨⟨2, -2⟩, .NW, 5⟩] }

#eval (hexKakuroSolver.val contradictoryPuzzle).isNone
#guard (hexKakuroSolver.val contradictoryPuzzle).isNone

end FinDomain.Meta.Grilops.HexKakuro
