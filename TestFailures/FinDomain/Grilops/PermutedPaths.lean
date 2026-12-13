/-
Self-contained high-level encoding of the grilops Permuted Paths example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/permuted_paths.py
Original puzzle: https://www.umdpuzzle.club/puzzle/permuted-paths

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
import Init.Control.Reader
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Iterate

namespace FinDomain.Grilops.PermutedPaths

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def rotate (p : Point) : Point := ⟨-p.x, p.y⟩

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

inductive Color where
  | yellow | blue | red | white
deriving DecidableEq, Repr

inductive Payload where
  | blank
  | mark (letter : Char) (color : Color)
deriving DecidableEq, Repr

instance : Zero Payload := ⟨.blank⟩

def Payload.letter : Payload → Char
  | .blank => ' '
  | .mark letter _ => letter

def Payload.color : Payload → Option Color
  | .blank => none
  | .mark _ color => some color

def Color.initial : Color → Char
  | .yellow => 'Y'
  | .blue => 'B'
  | .red => 'R'
  | .white => 'W'

structure Motion where
  shift : Point
  quarterTurns : Fin 4
deriving Repr

/-- Pieces may rotate and translate, but may not reflect, as in the source. -/
def Motion.apply (motion : Motion) : Point → Point :=
  (fun p => p.add motion.shift) ∘ (rotate^[motion.quarterTurns.val])

structure Puzzle where
  height : Nat
  width : Nat
  pieces : Array (Array (Point × Payload))
  anchors : List (Nat × Finset Point)
  fixedLetters : List (Point × Char)

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

/-- A finite-support map carries both letter and color payloads. -/
abbrev Solution (_puzzle : Puzzle) := Point →₀ Payload
abbrev Motions (puzzle : Puzzle) := Fin puzzle.pieces.size → Motion

def placedCells (puzzle : Puzzle) (motions : Motions puzzle)
    (index : Fin puzzle.pieces.size) : Finset Point :=
  ((puzzle.pieces[index.val]'index.isLt).toList.map
    fun entry => (motions index).apply entry.1).toFinset

def TilesBoard (puzzle : Puzzle) (answer : Solution puzzle)
    (motions : Motions puzzle) : Prop :=
  (∀ index : Fin puzzle.pieces.size,
    0 < (puzzle.pieces[index.val]'index.isLt).size ∧
    ((puzzle.pieces[index.val]'index.isLt).toList.map Prod.fst).Nodup ∧
    placedCells puzzle motions index ⊆ puzzle.points.toFinset ∧
    (∀ entry ∈ (puzzle.pieces[index.val]'index.isLt).toList,
      answer ((motions index).apply entry.1) = entry.2)) ∧
  (∀ a b : Fin puzzle.pieces.size, a ≠ b →
    Disjoint (placedCells puzzle motions a) (placedCells puzzle motions b)) ∧
  (Finset.univ.biUnion fun index => placedCells puzzle motions index) =
    puzzle.points.toFinset ∧
  (∀ anchor ∈ puzzle.anchors, ∃ index : Fin puzzle.pieces.size,
    index.val = anchor.1 ∧ placedCells puzzle motions index = anchor.2)

def Component (puzzle : Puzzle) (answer : Solution puzzle) (start : Point) : Set Point :=
  { finish | finish ∈ puzzle.points ∧ Relation.ReflTransGen
      (fun a b => a ∈ puzzle.points ∧ b ∈ puzzle.points ∧ Adjacent a b ∧
        (answer a).color = (answer b).color) start finish }

def Between (a b p : Point) : Prop :=
  min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y ∧
  min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  answer.support = puzzle.points.toFinset ∧
  (∃ motions : Motions puzzle, TilesBoard puzzle answer motions) ∧
  (∀ given ∈ puzzle.fixedLetters, (answer given.1).letter = given.2) ∧
  (∀ start ∈ puzzle.points,
    2 ≤ (Component puzzle answer start).ncard ∧
    ∀ a ∈ Component puzzle answer start, ∀ b ∈ Component puzzle answer start,
      ∀ p ∈ puzzle.points, Between a b p → p ∈ Component puzzle answer start)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { height := 6
    width := 10
    pieces :=
      #[#[(⟨0, 1⟩, .mark 'R' .blue), (⟨1, 0⟩, .mark 'R' .blue), (⟨1, 1⟩, .mark 'E' .blue), (⟨1, 2⟩, .mark 'V' .blue), (⟨2, 1⟩, .mark 'R' .blue)],
      #[(⟨0, 0⟩, .mark 'E' .white), (⟨0, 1⟩, .mark 'R' .white), (⟨0, 2⟩, .mark 'S' .yellow), (⟨1, 0⟩, .mark 'A' .blue), (⟨1, 2⟩, .mark 'O' .blue)],
      #[(⟨0, 0⟩, .mark 'C' .yellow), (⟨0, 1⟩, .mark 'L' .yellow), (⟨1, 1⟩, .mark 'F' .yellow), (⟨1, 2⟩, .mark 'E' .blue), (⟨2, 1⟩, .mark 'A' .yellow)],
      #[(⟨0, 0⟩, .mark 'T' .red), (⟨1, 0⟩, .mark 'E' .red), (⟨2, 0⟩, .mark 'I' .white), (⟨3, 0⟩, .mark 'N' .white), (⟨4, 0⟩, .mark 'T' .white)],
      #[(⟨0, 0⟩, .mark 'S' .red), (⟨0, 1⟩, .mark 'E' .red), (⟨1, 0⟩, .mark 'R' .red), (⟨2, 0⟩, .mark 'I' .red), (⟨3, 0⟩, .mark 'S' .white)],
      #[(⟨0, 0⟩, .mark 'Y' .white), (⟨0, 1⟩, .mark 'D' .white), (⟨0, 2⟩, .mark 'W' .white), (⟨1, 2⟩, .mark 'D' .blue), (⟨1, 3⟩, .mark 'O' .blue)],
      #[(⟨0, 0⟩, .mark 'L' .yellow), (⟨0, 1⟩, .mark 'R' .yellow), (⟨0, 2⟩, .mark 'R' .yellow), (⟨1, 1⟩, .mark 'C' .white), (⟨1, 2⟩, .mark 'G' .white)],
      #[(⟨0, 0⟩, .mark 'C' .yellow), (⟨0, 1⟩, .mark 'E' .yellow), (⟨0, 2⟩, .mark 'D' .white), (⟨1, 1⟩, .mark 'T' .yellow), (⟨2, 1⟩, .mark 'T' .yellow)],
      #[(⟨0, 1⟩, .mark 'Q' .red), (⟨0, 2⟩, .mark 'Y' .red), (⟨1, 0⟩, .mark 'Y' .red), (⟨1, 1⟩, .mark 'B' .red), (⟨2, 0⟩, .mark 'M' .red)],
      #[(⟨0, 0⟩, .mark 'A' .white), (⟨0, 1⟩, .mark 'A' .red), (⟨0, 2⟩, .mark 'X' .red), (⟨1, 0⟩, .mark 'N' .blue), (⟨2, 0⟩, .mark 'A' .blue)],
      #[(⟨0, 1⟩, .mark 'L' .white), (⟨0, 2⟩, .mark 'S' .red), (⟨1, 1⟩, .mark 'W' .white), (⟨2, 0⟩, .mark 'W' .white), (⟨2, 1⟩, .mark 'U' .white)],
      #[(⟨0, 0⟩, .mark 'P' .red), (⟨0, 1⟩, .mark 'N' .white), (⟨0, 2⟩, .mark 'O' .white), (⟨0, 3⟩, .mark 'W' .white), (⟨1, 1⟩, .mark 'U' .blue)]]
    anchors := [(0, {⟨2, 4⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨4, 4⟩})]
    fixedLetters := [(⟨3, 5⟩, 'V')] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List String :=
  (List.range puzzle.height).map fun y =>
    String.ofList ((List.range puzzle.width).map fun x =>
      (answer ⟨(y : Int), (x : Int)⟩).letter)

def snapshotColors (puzzle : Puzzle) (answer : Solution puzzle) : List String :=
  (List.range puzzle.height).map fun y =>
    String.ofList ((List.range puzzle.width).map fun x =>
      ((answer ⟨(y : Int), (x : Int)⟩).color.map Color.initial).getD '?')

/-- The captured Python letter grid was also checked for uniqueness. -/
def pythonReference : List String :=
  ["YTEINTCEDO", "QBPNOWATWD", "SYMUREFTDA", "LWUREVLCYN", "GCWORAEXAA", "RRLSRESRIS"]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

#eval exampleResult.map (snapshotColors examplePuzzle)

/-- The extraction is a Reader computation over the solved payload map.
A deterministic arrow walk either leaves the board within its cell count or
repeats a cell; the latter case returns none. -/
def followArrows (puzzle : Puzzle) (arrows : List (List Char)) (start : Point) :
    ReaderM (Solution puzzle) (Option String) := do
  let answer ← read
  let step : Char → Point := fun
    | '↑' => ⟨-1, 0⟩
    | '↗' => ⟨-1, 1⟩
    | '→' => ⟨0, 1⟩
    | '↘' => ⟨1, 1⟩
    | '↓' => ⟨1, 0⟩
    | '↙' => ⟨1, -1⟩
    | '←' => ⟨0, -1⟩
    | '↖' => ⟨-1, -1⟩
    | _ => ⟨0, 0⟩
  let rec walk (fuel : Nat) (p : Point) : Option (List Char) :=
    if p ∉ puzzle.points then some []
    else match fuel with
      | 0 => none
      | n + 1 =>
        let row := (arrows[p.y.toNat]?).getD []
        let direction := (row[p.x.toNat]?).getD ' '
        (walk n (p.add (step direction))).map fun rest => (answer p).letter :: rest
  return (walk puzzle.points.length start).map String.ofList

def reverseArrow : Char → Char
  | '↑' => '↓' | '↗' => '↙' | '→' => '←' | '↘' => '↖'
  | '↓' => '↑' | '↙' => '↗' | '←' => '→' | '↖' => '↘'
  | c => c

def clockwiseArrow : Char → Char
  | '↑' => '→' | '↗' => '↘' | '→' => '↓' | '↘' => '↙'
  | '↓' => '←' | '↙' => '↖' | '←' => '↑' | '↖' => '↗'
  | c => c

def reflectArrow : Char → Char
  | '↑' => '↑' | '↗' => '↖' | '→' => '←' | '↘' => '↙'
  | '↓' => '↓' | '↙' => '↘' | '←' => '→' | '↖' => '↗'
  | c => c

def shiftTwo (text : String) : String :=
  String.ofList (text.toList.map fun c =>
    Char.ofNat ((c.toNat - 'A'.toNat + 2) % 26 + 'A'.toNat))

def extractedMessages (puzzle : Puzzle) (answer : Solution puzzle)
    (arrows : List String) (start : Point) : List (Option String) :=
  let original := arrows.map String.toList
  let reversed := original.map (List.map reverseArrow)
  let clockwise := reversed.map (List.map clockwiseArrow)
  let reflected := clockwise.map (List.map reflectArrow)
  let readFrom := fun grid => (followArrows puzzle grid start).run answer
  [readFrom original, readFrom reversed, readFrom clockwise,
    (readFrom reflected).map shiftTwo]

def exampleArrows : List String :=
  ["↘→→↑→↖↗→↖↘", "←↓↓↘↙↘←↓↘↗", "←↗↖↓↓↓←↙↓→", "←→↙↓→↘←→←↗", "←↖↘←↓←↘↙↑→", "↙↗↓↓↖↑←←↓→"]

def pythonMessages : List (Option String) :=
  (["REVERSEARROWS", "ROTATECWNINETY", "REFLECTYAXISANDADDTWO", "TWOTWENTYYARDSUNIT"] : List String).map some

#eval exampleResult.map fun answer =>
  extractedMessages examplePuzzle answer exampleArrows ⟨2, 4⟩
#guard exampleResult.map (fun answer =>
  extractedMessages examplePuzzle answer exampleArrows ⟨2, 4⟩) = some pythonMessages

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with fixedLetters := (⟨3, 5⟩, 'A') :: examplePuzzle.fixedLetters }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.PermutedPaths
