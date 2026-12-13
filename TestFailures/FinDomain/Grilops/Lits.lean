/-
Self-contained high-level encoding of the grilops Lits example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/lits.py
Original puzzle: https://en.wikipedia.org/wiki/LITS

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
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

namespace FinDomain.Grilops.Lits

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩

def rotate (p : Point) : Point := ⟨-p.x, p.y⟩
def reflect (p : Point) : Point := ⟨p.y, -p.x⟩

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

inductive Kind where
  | L | I | T | S
deriving DecidableEq, Repr

def Kind.canonical : Kind → Finset Point
  | .L => {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩}
  | .I => {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩}
  | .T => {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 1⟩}
  | .S => {⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩}

def Kind.code : Kind → Nat
  | .L => 0
  | .I => 1
  | .T => 2
  | .S => 3

structure Motion where
  shift : Point
  quarterTurns : Fin 4
  mirrored : Bool
deriving Repr

/-- A square-lattice isometry, using function iteration and composition. -/
def Motion.apply (motion : Motion) : Point → Point :=
  (fun p => p.add motion.shift) ∘
    (rotate^[motion.quarterTurns.val]) ∘
    (if motion.mirrored then reflect else id)

structure Placement where
  kind : Kind
  motion : Motion
deriving Repr

def Placement.cells (placement : Placement) : Finset Point :=
  placement.kind.canonical.image placement.motion.apply

structure Puzzle where
  height : Nat
  width : Nat
  regions : List (List Char)
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Puzzle.rooms (puzzle : Puzzle) : List Char := puzzle.regions.flatten.eraseDups
abbrev Room (puzzle : Puzzle) := { label : Char // label ∈ puzzle.rooms }

def Puzzle.regionAt (puzzle : Puzzle) (p : Point) : Option Char :=
  (puzzle.regions[p.y.toNat]?).bind fun row => row[p.x.toNat]?

def roomCells (puzzle : Puzzle) (room : Room puzzle) : Finset Point :=
  puzzle.points.toFinset.filter fun p => puzzle.regionAt p = some room.val

/-- One movable tetromino for each input room. -/
abbrev Solution (puzzle : Puzzle) := Room puzzle → Placement

def occupied (puzzle : Puzzle) (answer : Solution puzzle) : Finset Point :=
  puzzle.rooms.attach.toFinset.biUnion fun room => (answer room).cells

def placements (puzzle : Puzzle) (answer : Solution puzzle) : List Placement :=
  puzzle.rooms.attach.map answer

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  puzzle.regions.length = puzzle.height ∧
  (∀ row ∈ puzzle.regions, row.length = puzzle.width) ∧
  (∀ room : Room puzzle,
    (answer room).cells.card = 4 ∧ (answer room).cells ⊆ roomCells puzzle room) ∧
  (∀ a ∈ occupied puzzle answer, ∀ b ∈ occupied puzzle answer,
    Relation.ReflTransGen
      (fun p q => p ∈ occupied puzzle answer ∧ q ∈ occupied puzzle answer ∧
        Adjacent p q) a b) ∧
  (∀ y, y + 1 < puzzle.height → ∀ x, x + 1 < puzzle.width →
    let top : Point := ⟨(y : Int), (x : Int)⟩
    ¬(({top, top.add ⟨1, 0⟩, top.add ⟨0, 1⟩, top.add ⟨1, 1⟩} : Finset Point) ⊆
      occupied puzzle answer)) ∧
  (∀ a b : Room puzzle, a ≠ b →
    (∃ p ∈ (answer a).cells, ∃ q ∈ (answer b).cells, Adjacent p q) →
    (answer a).kind ≠ (answer b).kind)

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
    regions := ["AAAAABCCCC", "ADAAABBEEE", "ADAAAABEFF", "ADABBBBEEF", "ADDGGGGEFF", "HHHHHHGFFF", "IIHHHGGFFJ", "KIIKKKLFJJ", "KKKKKKLFFJ", "MMMMKLLLFF"].map String.toList }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (List.range puzzle.width).map fun x =>
      let piece := (placements puzzle answer).find? fun piece =>
        decide ((⟨(y : Int), (x : Int)⟩ : Point) ∈ piece.cells)
      (piece.map fun placement => placement.kind.code).getD 4

/-- L,I,T,S,W use source indices 0 through 4; the Python grid is unique. -/
def pythonReference : List (List Nat) :=
  [ [4, 4, 4, 4, 4, 4, 1, 1, 1, 1],
    [4, 4, 4, 3, 3, 4, 4, 0, 4, 4],
    [4, 0, 3, 3, 4, 4, 4, 0, 4, 1],
    [4, 0, 4, 1, 1, 1, 1, 0, 0, 1],
    [4, 0, 0, 4, 4, 4, 0, 4, 4, 1],
    [4, 4, 2, 2, 2, 4, 0, 4, 4, 1],
    [3, 3, 4, 2, 4, 0, 0, 4, 4, 2],
    [4, 3, 3, 0, 0, 4, 4, 4, 2, 2],
    [4, 4, 4, 4, 0, 4, 2, 4, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 4, 4] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { height := 1, width := 1, regions := ["A"].map String.toList }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Lits
