/-
Self-contained high-level encoding of Hunting.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/hunting.py
Original puzzle: https://puzzlehunt.club.cc.cmu.edu/puzzle/15011/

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
import Mathlib.Data.Finset.Card

namespace FinDomain.Grilops.Hunting

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def Point.sub (a b : Point) : Point := ⟨a.y - b.y, a.x - b.x⟩

inductive Direction where
  | north | east | south | west
deriving DecidableEq, Repr

def Direction.vector : Direction → Point
  | .north => ⟨-1, 0⟩ | .east => ⟨0, 1⟩
  | .south => ⟨1, 0⟩ | .west => ⟨0, -1⟩

def Direction.opposite : Direction → Direction
  | .north => .south | .east => .west | .south => .north | .west => .east

inductive Terrain where
  | buffalo (id : Nat) | ground | ice | tree
deriving DecidableEq, Repr

def Terrain.ofCode : Nat → Terrain
  | 1 => .buffalo 1 | 2 => .buffalo 2 | 3 => .buffalo 3
  | 4 => .buffalo 4 | 5 => .buffalo 5 | 6 => .ground | 7 => .ice | _ => .tree

inductive Trail where
  | blank | NS | EW | NE | ES | SW | WN | crossing
deriving DecidableEq, Repr

def Trail.ports : Trail → Finset Direction
  | .blank => ∅ | .NS => {.north, .south} | .EW => {.east, .west}
  | .NE => {.north, .east} | .ES => {.east, .south}
  | .SW => {.south, .west} | .WN => {.west, .north}
  | .crossing => {.north, .east, .south, .west}

def Trail.code : Trail → Nat
  | .blank => 0 | .NS => 1 | .EW => 2 | .NE => 3
  | .ES => 4 | .SW => 5 | .WN => 6 | .crossing => 7

structure Puzzle where
  terrain : List (List Terrain)
  logs : List (Point × Direction)
  letters : List String
  start : Point
  startDirection : Direction
deriving Repr

def Puzzle.height (puzzle : Puzzle) : Nat := puzzle.terrain.length
def Puzzle.width (puzzle : Puzzle) : Nat := ((puzzle.terrain.head?).getD []).length

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

abbrev Solution (puzzle : Puzzle) := puzzle.Cell → Trail

def Puzzle.terrainAt (puzzle : Puzzle) (p : Point) : Option Terrain :=
  (puzzle.terrain[p.y.toNat]?).bind fun row => row[p.x.toNat]?

def trailAt (puzzle : Puzzle) (answer : Solution puzzle) (p : Point) : Trail :=
  if hp : p ∈ puzzle.points then answer ⟨p, hp⟩ else .blank

/-- These are the original local trail constraints. No extra global
single-loop condition is imposed: crossings continue straight on ice. -/
def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ row ∈ puzzle.terrain, row.length = puzzle.width) ∧
  (∀ cell : puzzle.Cell,
    (match puzzle.terrainAt cell.val with
      | some (.buffalo _) | some .tree => answer cell = .blank
      | some .ice => answer cell = .NS ∨ answer cell = .EW ∨ answer cell = .crossing
      | some .ground => answer cell ≠ .blank ∧ answer cell ≠ .crossing
      | none => False) ∧
    (∀ direction ∈ (answer cell).ports,
      cell.val.add direction.vector ∈ puzzle.points ∧
      direction.opposite ∈ (trailAt puzzle answer (cell.val.add direction.vector)).ports)) ∧
  (∀ log ∈ puzzle.logs, log.2 ∉ (trailAt puzzle answer log.1).ports)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { terrain := ([ [6, 6, 4, 8, 6, 7, 6, 6, 6, 6],
    [6, 7, 7, 6, 7, 6, 6, 8, 6, 6],
    [8, 6, 6, 7, 7, 7, 6, 6, 7, 6],
    [6, 7, 7, 6, 6, 6, 6, 7, 6, 6],
    [7, 7, 6, 6, 7, 6, 6, 7, 6, 8],
    [6, 7, 7, 7, 7, 7, 6, 6, 7, 6],
    [6, 6, 6, 7, 7, 6, 7, 6, 6, 6],
    [6, 6, 6, 7, 7, 7, 6, 7, 2, 6],
    [6, 7, 6, 5, 6, 1, 6, 7, 6, 6],
    [7, 7, 6, 6, 7, 6, 6, 6, 7, 7],
    [6, 6, 3, 8, 6, 6, 6, 6, 6, 6] ]).map (List.map Terrain.ofCode)
    logs := [ (⟨3, 3⟩, .south), (⟨7, 2⟩, .south), (⟨9, 5⟩, .east) ]
    letters := ["#26 I HUN", "TED SOME ", "BUFFALO T", "ODAY. WIL", "D COUNTRY", "IS INCRED", "IBLE, I'V", "E BEEN SA", "YING FROM", "THE START"]
    start := ⟨4, 3⟩, startDirection := .east }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (List Nat) :=
  (List.range puzzle.height).map fun y =>
    (puzzle.points.attach.filter fun cell => decide (cell.val.y = (y : Int))).map
      fun cell => (answer cell).code

def instruction (puzzle : Puzzle) (answer : Solution puzzle) : String :=
  String.ofList (puzzle.letters.zipIdx.flatMap fun (row, y) =>
    row.toList.zipIdx.filterMap fun (letter, x) =>
      let p : Point := ⟨(y : Int), (x : Int)⟩
      let has := fun offset direction =>
        decide (direction ∈ (trailAt puzzle answer (p.add offset)).ports)
      if has ⟨0, 0⟩ .east && has ⟨0, 0⟩ .south &&
         has ⟨0, 1⟩ .south && has ⟨0, 1⟩ .west &&
         has ⟨1, 0⟩ .north && has ⟨1, 0⟩ .east &&
         has ⟨1, 1⟩ .north && has ⟨1, 1⟩ .west
      then some letter else none)

def shoot (puzzle : Puzzle) (origin : Point) (direction : Direction)
    (dead : List (Nat × Char)) : Option Nat :=
  let rec walk (fuel : Nat) (p : Point) : Option Nat :=
    if p ∉ puzzle.points then none
    else if puzzle.logs.any (fun log =>
      decide (log.1 = p ∧ (log.2 = direction ∨ log.2 = direction.opposite))) then none
    else match fuel with
      | 0 => none
      | n + 1 =>
        match puzzle.terrainAt p with
        | some (.buffalo id) =>
          if id ∈ dead.map Prod.fst then walk n (p.add direction.vector) else some id
        | _ => walk n (p.add direction.vector)
  walk puzzle.points.length origin

def extractAnswer (puzzle : Puzzle) (answer : Solution puzzle) : Option String :=
  let rec trace (fuel : Nat) (p : Point) (direction : Direction)
      (turns : Nat) (dead : List (Nat × Char)) : Option (List (Nat × Char)) :=
    if p = puzzle.start then some dead
    else if p ∉ puzzle.points then none
    else match fuel with
      | 0 => none
      | n + 1 =>
        let ports := (trailAt puzzle answer p).ports
        if direction ∈ ports then
          trace n (p.add direction.vector) direction turns dead
        else match (ports.erase direction.opposite).toList with
          | [next] =>
            let turns := turns + 1
            let dead := match shoot puzzle p next dead with
              | none => dead
              | some id => dead ++ [(id, Char.ofNat (64 + turns))]
            trace n (p.add next.vector) next turns dead
          | _ => none
  (trace (4 * puzzle.points.length) (puzzle.start.add puzzle.startDirection.vector)
    puzzle.startDirection 0 []).map fun dead =>
      String.ofList ((dead.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd)

def pythonReference : List (List Nat) :=
  [ [4, 5, 0, 0, 4, 2, 2, 2, 2, 5],
    [3, 7, 2, 5, 1, 4, 5, 0, 4, 6],
    [0, 1, 4, 7, 7, 7, 6, 4, 7, 5],
    [4, 7, 7, 6, 1, 3, 5, 1, 3, 6],
    [1, 1, 3, 2, 7, 5, 3, 7, 5, 0],
    [3, 7, 2, 2, 7, 7, 5, 3, 7, 5],
    [4, 6, 4, 2, 7, 6, 1, 4, 6, 1],
    [3, 5, 3, 2, 7, 2, 6, 1, 0, 1],
    [4, 7, 5, 0, 1, 0, 4, 7, 5, 1],
    [1, 1, 3, 2, 7, 5, 1, 1, 1, 1],
    [3, 6, 0, 0, 3, 6, 3, 6, 3, 6] ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

#eval exampleResult.map (instruction examplePuzzle)
#guard exampleResult.map (instruction examplePuzzle) = some "#OFTURNS"
#eval exampleResult.bind (extractAnswer examplePuzzle)
#guard exampleResult.bind (extractAnswer examplePuzzle) = some "ADULT"

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with logs := (⟨0, 0⟩, .east) :: examplePuzzle.logs }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Hunting
