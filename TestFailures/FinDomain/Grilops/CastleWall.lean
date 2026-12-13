/-
Self-contained high-level encoding of the grilops CastleWall example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/castle_wall.py
Original puzzle: https://www.gmpuzzles.com/blog/castle-wall-rules-and-info/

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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card

namespace FinDomain.Grilops.CastleWall

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

inductive Direction where
  | north | east | south | west
deriving DecidableEq, Repr

def Direction.step : Direction → Point
  | .north => ⟨-1, 0⟩
  | .east => ⟨0, 1⟩
  | .south => ⟨1, 0⟩
  | .west => ⟨0, -1⟩

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩

structure Clue where
  point : Point
  inside : Bool
  ray : Option (Direction × Nat)
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  givens : List Clue
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Puzzle.edgePairs (puzzle : Puzzle) : List (Point × Point) :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).flatMap fun x =>
      let p : Point := ⟨(y : Int), (x : Int)⟩
      (if x + 1 < puzzle.width then [(p, ⟨(y : Int), (x : Int) + 1⟩)] else []) ++
      (if y + 1 < puzzle.height then [(p, ⟨(y : Int) + 1, (x : Int)⟩)] else [])

abbrev Solution (_puzzle : Puzzle) := Finset (Sym2 Point)

def graph (answer : Finset (Sym2 Point)) : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (answer : Set (Sym2 Point))

/-- As in LoopConstrainer, look north and toggle on each west-going crossing. -/
def inside (puzzle : Puzzle) (answer : Solution puzzle) (query : Point) : Bool :=
  (puzzle.edgePairs.filterMap fun (a, b) =>
    if a.y = b.y ∧ b.x = query.x ∧ b.y ≤ query.y then
      some (decide (Sym2.mk a b ∈ answer))
    else none).foldl Bool.xor false

def OnRay (start p : Point) : Direction → Prop
  | .north => p.x = start.x ∧ p.y ≤ start.y
  | .east => p.y = start.y ∧ start.x ≤ p.x
  | .south => p.x = start.x ∧ start.y ≤ p.y
  | .west => p.y = start.y ∧ p.x ≤ start.x

def segmentCount (puzzle : Puzzle) (answer : Solution puzzle)
    (start : Point) (direction : Direction) : Nat :=
  (puzzle.points.filter fun p =>
    decide (OnRay start p direction ∧
      Sym2.mk p (p.add direction.step) ∈ answer)).length

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  answer ⊆ (puzzle.edgePairs.map (fun (a, b) => Sym2.mk a b)).toFinset ∧
  (∃ root : Point, ∃ loop : (graph answer).Walk root root,
    loop.IsCycle ∧ loop.edges.toFinset = answer) ∧
  (∀ given ∈ puzzle.givens,
    given.point ∈ puzzle.points ∧
    (∀ edge ∈ answer, given.point ∉ edge) ∧
    inside puzzle answer given.point = given.inside ∧
    ∀ direction count, given.ray = some (direction, count) →
      segmentCount puzzle answer given.point direction = count)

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
    givens :=
      [ ⟨⟨1, 5⟩, true, some (.south, 1)⟩,
        ⟨⟨2, 1⟩, true, some (.north, 0)⟩,
        ⟨⟨2, 3⟩, false, none⟩,
        ⟨⟨3, 3⟩, false, some (.west, 2)⟩,
        ⟨⟨4, 3⟩, false, none⟩,
        ⟨⟨4, 5⟩, true, some (.west, 2)⟩,
        ⟨⟨5, 1⟩, true, some (.east, 3)⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (Nat × Nat) :=
  puzzle.edgePairs.filterMap fun (a, b) =>
    if Sym2.mk a b ∈ answer then
      some (a.y.toNat * puzzle.width + a.x.toNat, b.y.toNat * puzzle.width + b.x.toNat)
    else none

/-- Edges decoded from the original unique Python symbol grid. -/
def pythonReference : List (Nat × Nat) :=
  [ (0, 1), (0, 7), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 13), (7, 14), (9, 10), (9, 16), (10, 11), (11, 18), (13, 20), (14, 21), (16, 23), (18, 25), (20, 27), (21, 22), (22, 23), (25, 32), (27, 34), (28, 29), (28, 35), (29, 30), (30, 37), (32, 39), (34, 41), (35, 42), (37, 38), (38, 39), (40, 41), (40, 47), (42, 43), (43, 44), (44, 45), (45, 46), (46, 47) ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with givens :=
      ⟨⟨1, 5⟩, true, some (.south, 8)⟩ :: examplePuzzle.givens.drop 1 }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.CastleWall
