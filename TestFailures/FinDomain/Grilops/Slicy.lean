/-
Self-contained high-level encoding of the grilops Slicy example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/slicy.py
Original puzzle: https://www.gmpuzzles.com/blog/2015/02/slicy-thomas-snyder/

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

namespace FinDomain.Grilops.Slicy

/-- Axial coordinates avoid fractions in the hexagonal symmetry group. -/
structure Hex where
  q : Int
  r : Int
deriving DecidableEq, Repr

def Hex.add (a b : Hex) : Hex := ⟨a.q + b.q, a.r + b.r⟩
def Hex.sub (a b : Hex) : Hex := ⟨a.q - b.q, a.r - b.r⟩
def rotate (p : Hex) : Hex := ⟨-p.r, p.q + p.r⟩
def reflect (p : Hex) : Hex := ⟨p.r, p.q⟩

def Adjacent (a b : Hex) : Prop :=
  b.sub a ∈ ([⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩] : List Hex)

inductive Kind where
  | S | L | I | C | Y
deriving DecidableEq, Repr

def Kind.canonical : Kind → Finset Hex
  | .S => {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩}
  | .L => {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, -1⟩}
  | .I => {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩}
  | .C => {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩}
  | .Y => {⟨0, 0⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨1, 1⟩}

def Kind.code : Kind → Nat
  | .S => 0 | .L => 1 | .I => 2 | .C => 3 | .Y => 4

structure Motion where
  shift : Hex
  turns : Fin 6
  mirrored : Bool
deriving Repr

def Motion.apply (motion : Motion) : Hex → Hex :=
  (fun p => p.add motion.shift) ∘ (rotate^[motion.turns.val]) ∘
    (if motion.mirrored then reflect else id)

structure Placement where
  kind : Kind
  motion : Motion
deriving Repr

def Placement.cells (placement : Placement) : Finset Hex :=
  placement.kind.canonical.image placement.motion.apply

structure Puzzle where
  areas : List (List Char)
deriving Repr

def Puzzle.pointAt (puzzle : Puzzle) (row col : Nat) : Hex :=
  let width := ((puzzle.areas[row]?).getD []).length
  let y : Int := (row : Int) + 1
  let x : Int := 2 * (col : Int) + 1 - (width : Int)
  ⟨(x - y) / 2, y⟩

def Puzzle.labeledCells (puzzle : Puzzle) : List (Hex × Char) :=
  puzzle.areas.zipIdx.flatMap fun (row, r) =>
    row.zipIdx.map fun (label, c) => (puzzle.pointAt r c, label)

def Puzzle.rooms (puzzle : Puzzle) : List Char := puzzle.areas.flatten.eraseDups
abbrev Room (puzzle : Puzzle) := { label : Char // label ∈ puzzle.rooms }
abbrev Solution (puzzle : Puzzle) := Room puzzle → Placement

def roomCells (puzzle : Puzzle) (room : Room puzzle) : Finset Hex :=
  ((puzzle.labeledCells.filter fun entry => decide (entry.2 = room.val)).map Prod.fst).toFinset

def occupied (puzzle : Puzzle) (answer : Solution puzzle) : Finset Hex :=
  puzzle.rooms.attach.toFinset.biUnion fun room => (answer room).cells

/-- One tetrahex per room; a connected sea with no fully filled vertex triple;
and different kinds whenever pieces in different rooms touch. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ room : Room puzzle,
    (answer room).cells.card = 4 ∧ (answer room).cells ⊆ roomCells puzzle room) ∧
  (∀ a ∈ occupied puzzle answer, ∀ b ∈ occupied puzzle answer,
    Relation.ReflTransGen
      (fun p q => p ∈ occupied puzzle answer ∧ q ∈ occupied puzzle answer ∧ Adjacent p q) a b) ∧
  (∀ a ∈ occupied puzzle answer, ∀ b ∈ occupied puzzle answer, ∀ c ∈ occupied puzzle answer,
    a ≠ b → b ≠ c → a ≠ c → Adjacent a b → Adjacent b c → ¬Adjacent c a) ∧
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
  { areas := ["AAAAAAAA", "ABBBBBBBA", "CDDDDEBEFA", "CCDDDEEEEFA", "CCCDDGGHHIFA", "CCCDDJGGKHIFL", "CCCDJJJJGKHIFL", "CCCDJMMNGKKHIFL", "CCOJMMNKKKHIFL", "COJJMMNNKHIFL", "COJMNNNPHIFL", "OJNNNPPPPIP", "ONOPPPQQPP", "OOORRRQQP", "OOORRQQQ"].map String.toList }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  let pieces := puzzle.rooms.attach.map answer
  puzzle.areas.zipIdx.map fun (row, r) =>
    (List.range row.length).map fun c =>
      let piece := pieces.find? fun piece => decide (puzzle.pointAt r c ∈ piece.cells)
      (piece.map fun placement => placement.kind.code).getD 5

def pythonReference : List (List Nat) :=
  [ [5, 5, 5, 5, 5, 1, 1, 1],
    [5, 2, 2, 2, 2, 5, 5, 5, 1],
    [5, 1, 5, 5, 5, 3, 5, 3, 2, 5],
    [5, 5, 1, 5, 5, 5, 3, 3, 5, 2, 5],
    [5, 5, 5, 1, 5, 1, 1, 5, 2, 5, 2, 5],
    [5, 3, 3, 1, 5, 0, 5, 1, 5, 2, 5, 2, 1],
    [5, 3, 5, 5, 0, 0, 5, 5, 1, 5, 2, 5, 5, 1],
    [5, 5, 3, 5, 0, 5, 4, 5, 5, 4, 5, 2, 5, 5, 1],
    [5, 5, 0, 5, 4, 4, 5, 4, 4, 5, 5, 1, 5, 1],
    [5, 0, 5, 5, 5, 4, 5, 5, 4, 5, 1, 5, 5],
    [5, 0, 5, 5, 0, 5, 5, 0, 5, 1, 5, 5],
    [0, 5, 0, 0, 5, 0, 0, 5, 5, 1, 5],
    [5, 0, 5, 5, 0, 5, 1, 1, 5, 5],
    [5, 5, 5, 3, 5, 3, 5, 1, 5],
    [5, 5, 5, 3, 3, 5, 5, 1] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle := { areas := ["AA"].map String.toList }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Slicy
