/-
Self-contained high-level encoding of the grilops SpiralGalaxies example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/spiral_galaxies.py
Original puzzle: https://www.gmpuzzles.com/blog/spiral-galaxies-rules-info/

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
import Mathlib.Logic.Relation
import Mathlib.Data.Rat.Floor

namespace FinDomain.Grilops.SpiralGalaxies

structure Point where
  y : Nat
  x : Nat
deriving DecidableEq, Repr

/-- Rational coordinates represent circles on cells, edges, and vertices exactly. -/
structure Center where
  y : Rat
  x : Rat
deriving DecidableEq, Repr

def Center.root (center : Center) : Point :=
  ⟨center.y.floor.toNat, center.x.floor.toNat⟩

structure Puzzle where
  height : Nat
  width : Nat
  centers : List Center
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨y, x⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

/-- Connectivity of a set, expressed through paths in its induced grid graph. -/
def ConnectedSet (puzzle : Puzzle) (cells : Set puzzle.Cell) : Prop :=
  ∀ a ∈ cells, ∀ b ∈ cells,
    Relation.ReflTransGen
      (fun x y => x ∈ cells ∧ y ∈ cells ∧ Adjacent x.val y.val) a b

abbrev GalaxyId (puzzle : Puzzle) := Fin puzzle.centers.length

def Puzzle.center (puzzle : Puzzle) (id : GalaxyId puzzle) : Center :=
  puzzle.centers[id.val]'id.isLt

/-- A solution is a record containing a function assigning cells to circles. -/
structure Solution (puzzle : Puzzle) where
  galaxyAt : puzzle.Cell → GalaxyId puzzle

def galaxyCells (puzzle : Puzzle) (answer : Solution puzzle)
    (id : GalaxyId puzzle) : Set puzzle.Cell :=
  answer.galaxyAt ⁻¹' {id}

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ id : GalaxyId puzzle,
    (∃ root : puzzle.Cell,
      root.val = (puzzle.center id).root ∧ answer.galaxyAt root = id) ∧
    ConnectedSet puzzle (galaxyCells puzzle answer id)) ∧
  (∀ cell : puzzle.Cell, ∃ partner : puzzle.Cell,
    let center := puzzle.center (answer.galaxyAt cell)
    (partner.val.y : Rat) = 2 * center.y - (cell.val.y : Rat) ∧
    (partner.val.x : Rat) = 2 * center.x - (cell.val.x : Rat) ∧
    answer.galaxyAt partner = answer.galaxyAt cell)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 7
    width := 7
    centers :=
      [ ⟨0, 5 / 2⟩,
        ⟨0, 6⟩,
        ⟨1 / 2, 0⟩,
        ⟨3 / 2, 9 / 2⟩,
        ⟨2, 2⟩,
        ⟨4, 1⟩,
        ⟨4, 6⟩,
        ⟨9 / 2, 4⟩,
        ⟨5, 1⟩,
        ⟨11 / 2, 0⟩,
        ⟨6, 9 / 2⟩ ] }

/-- Use each circle's upper-left root index, matching the source region IDs. -/
def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = y)).map fun cell =>
      let root := (puzzle.center (answer.galaxyAt cell)).root
      root.y * puzzle.width + root.x

/-- The original Python example reports a unique solution. -/
def pythonReference : List (List Nat) :=
  [ [0, 2, 2, 2, 2, 11, 6],
    [0, 16, 16, 16, 11, 11, 11],
    [29, 29, 16, 11, 11, 11, 34],
    [29, 16, 16, 16, 11, 32, 34],
    [29, 29, 29, 32, 32, 32, 34],
    [35, 36, 29, 32, 32, 32, 34],
    [35, 29, 29, 32, 46, 46, 34] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A circle whose required root lies beyond the board cannot own a galaxy. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with centers :=
      ⟨(examplePuzzle.height : Rat), 0⟩ :: examplePuzzle.centers }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.SpiralGalaxies
