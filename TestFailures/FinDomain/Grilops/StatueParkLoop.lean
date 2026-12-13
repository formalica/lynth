/-
Self-contained high-level encoding of the grilops StatueParkLoop example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/statue_park_loop.py
Original puzzle: https://www.gmpuzzles.com/blog/2018/07/statue-park-loop-by-serkan-yurekli/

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
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Function.Iterate

namespace FinDomain.Grilops.StatueParkLoop

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def Point.sub (a b : Point) : Point := ⟨a.y - b.y, a.x - b.x⟩

def rotate (p : Point) : Point := ⟨-p.x, p.y⟩
def reflect (p : Point) : Point := ⟨p.y, -p.x⟩

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

structure Motion where
  shift : Point
  turns : Fin 4
  mirrored : Bool
deriving Repr

def Motion.apply (motion : Motion) : Point → Point :=
  (fun p => p.add motion.shift) ∘ (rotate^[motion.turns.val]) ∘
    (if motion.mirrored then reflect else id)

structure Puzzle where
  points : List Point
  shapes : Array (Finset Point)
  white : List Point
  black : List Point

structure Solution (puzzle : Puzzle) where
  poses : Vector Motion puzzle.shapes.size
  loop : Finset (Sym2 Point)

def pieceCells (puzzle : Puzzle) (answer : Solution puzzle)
    (index : Fin puzzle.shapes.size) : Finset Point :=
  (puzzle.shapes[index.val]'index.isLt).image (answer.poses.get index).apply

def occupied (puzzle : Puzzle) (answer : Solution puzzle) : Finset Point :=
  Finset.univ.biUnion fun index => pieceCells puzzle answer index

def allowedEdges (puzzle : Puzzle) : Finset (Sym2 Point) :=
  (puzzle.points.flatMap fun a => puzzle.points.filterMap fun b =>
    if Adjacent a b then some (Sym2.mk a b) else none).toFinset

def loopVertices (puzzle : Puzzle) (answer : Solution puzzle) : Finset Point :=
  puzzle.points.toFinset.filter fun p =>
    answer.loop.toList.any (fun edge => decide (p ∈ edge)) = true

def graph (answer : Finset (Sym2 Point)) : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (answer : Set (Sym2 Point))

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  (∀ index : Fin puzzle.shapes.size,
    pieceCells puzzle answer index ⊆ puzzle.points.toFinset) ∧
  (∀ a b : Fin puzzle.shapes.size, a ≠ b →
    Disjoint (pieceCells puzzle answer a) (pieceCells puzzle answer b) ∧
    ∀ p ∈ pieceCells puzzle answer a, ∀ q ∈ pieceCells puzzle answer b, ¬Adjacent p q) ∧
  answer.loop ⊆ allowedEdges puzzle ∧
  (∃ root : Point, ∃ cycle : (graph answer.loop).Walk root root,
    cycle.IsCycle ∧ cycle.edges.toFinset = answer.loop) ∧
  loopVertices puzzle answer = puzzle.points.toFinset \ occupied puzzle answer ∧
  (∀ p ∈ puzzle.white, p ∈ loopVertices puzzle answer) ∧
  (∀ p ∈ puzzle.black, p ∈ occupied puzzle answer)

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { points := [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨1, 7⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨3, 5⟩, ⟨3, 6⟩, ⟨3, 7⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 3⟩, ⟨4, 4⟩, ⟨4, 5⟩, ⟨4, 6⟩, ⟨4, 7⟩, ⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨5, 5⟩, ⟨5, 6⟩, ⟨5, 7⟩, ⟨6, 0⟩, ⟨6, 1⟩, ⟨6, 2⟩, ⟨6, 3⟩, ⟨6, 4⟩, ⟨6, 5⟩, ⟨6, 6⟩, ⟨6, 7⟩, ⟨7, 1⟩, ⟨7, 2⟩, ⟨7, 3⟩, ⟨7, 4⟩, ⟨7, 5⟩, ⟨7, 6⟩, ⟨7, 7⟩]
    shapes :=
      #[{⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 1⟩},
      {⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩},
      {⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩},
      {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩},
      {⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩}]
    white := [⟨0, 5⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨6, 6⟩, ⟨7, 6⟩]
    black := [⟨0, 1⟩, ⟨1, 6⟩, ⟨2, 7⟩, ⟨5, 0⟩, ⟨5, 7⟩, ⟨7, 2⟩] }

def symbolCode (answer : Finset (Sym2 Point)) (p : Point) : Nat :=
  let n := decide (Sym2.mk p (p.add ⟨-1, 0⟩) ∈ answer)
  let e := decide (Sym2.mk p (p.add ⟨0, 1⟩) ∈ answer)
  let s := decide (Sym2.mk p (p.add ⟨1, 0⟩) ∈ answer)
  let w := decide (Sym2.mk p (p.add ⟨0, -1⟩) ∈ answer)
  if n && s then 0 else if n && e then 1 else if n && w then 2
  else if s && e then 3 else if s && w then 4 else if e && w then 5 else 10

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (Point × Nat) :=
  puzzle.points.map fun p => (p, symbolCode answer.loop p)

def pythonReference : List (Point × Nat) :=
  [ (⟨0, 0⟩, 10),
    (⟨0, 1⟩, 10),
    (⟨0, 2⟩, 10),
    (⟨0, 3⟩, 10),
    (⟨0, 4⟩, 3),
    (⟨0, 5⟩, 4),
    (⟨0, 6⟩, 10),
    (⟨0, 7⟩, 10),
    (⟨1, 0⟩, 10),
    (⟨1, 1⟩, 3),
    (⟨1, 2⟩, 5),
    (⟨1, 3⟩, 4),
    (⟨1, 4⟩, 0),
    (⟨1, 5⟩, 0),
    (⟨1, 6⟩, 10),
    (⟨1, 7⟩, 10),
    (⟨2, 0⟩, 3),
    (⟨2, 1⟩, 2),
    (⟨2, 2⟩, 10),
    (⟨2, 3⟩, 1),
    (⟨2, 4⟩, 2),
    (⟨2, 5⟩, 1),
    (⟨2, 6⟩, 4),
    (⟨2, 7⟩, 10),
    (⟨3, 0⟩, 0),
    (⟨3, 1⟩, 10),
    (⟨3, 2⟩, 10),
    (⟨3, 3⟩, 10),
    (⟨3, 4⟩, 3),
    (⟨3, 5⟩, 4),
    (⟨3, 6⟩, 1),
    (⟨3, 7⟩, 4),
    (⟨4, 0⟩, 1),
    (⟨4, 1⟩, 4),
    (⟨4, 2⟩, 10),
    (⟨4, 3⟩, 3),
    (⟨4, 4⟩, 2),
    (⟨4, 5⟩, 1),
    (⟨4, 6⟩, 5),
    (⟨4, 7⟩, 2),
    (⟨5, 0⟩, 10),
    (⟨5, 1⟩, 1),
    (⟨5, 2⟩, 4),
    (⟨5, 3⟩, 1),
    (⟨5, 4⟩, 4),
    (⟨5, 5⟩, 10),
    (⟨5, 6⟩, 10),
    (⟨5, 7⟩, 10),
    (⟨6, 0⟩, 10),
    (⟨6, 1⟩, 10),
    (⟨6, 2⟩, 1),
    (⟨6, 3⟩, 4),
    (⟨6, 4⟩, 1),
    (⟨6, 5⟩, 5),
    (⟨6, 6⟩, 4),
    (⟨6, 7⟩, 10),
    (⟨7, 1⟩, 10),
    (⟨7, 2⟩, 10),
    (⟨7, 3⟩, 1),
    (⟨7, 4⟩, 5),
    (⟨7, 5⟩, 5),
    (⟨7, 6⟩, 2),
    (⟨7, 7⟩, 10) ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with white := ⟨0, 1⟩ :: examplePuzzle.white }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.StatueParkLoop
