/-
Self-contained high-level encoding of the grilops Masyu example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/masyu.py
Original puzzle: https://en.wikipedia.org/wiki/Masyu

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
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card

namespace FinDomain.Grilops.Masyu

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

inductive Pearl where
  | white | black
deriving DecidableEq, Repr

structure Clue where
  point : Point
  pearl : Pearl
deriving Repr

structure Puzzle where
  height : Nat
  width : Nat
  pearls : List Clue
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).map fun x => ⟨(y : Int), (x : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

def Adjacent (a b : Point) : Prop :=
  (a.y = b.y ∧ (a.x + 1 = b.x ∨ b.x + 1 = a.x)) ∨
  (a.x = b.x ∧ (a.y + 1 = b.y ∨ b.y + 1 = a.y))

/-- A cyclically indexed sequence, independent of its starting point and
traversal direction. The length remains part of the synthesized answer. -/
structure Solution (puzzle : Puzzle) where
  length : Nat
  positive : 0 < length
  visit : ZMod length → puzzle.Cell

def Straight (puzzle : Puzzle) (answer : Solution puzzle) (i : ZMod answer.length) : Prop :=
  (answer.visit (i - 1)).val.y + (answer.visit (i + 1)).val.y =
    2 * (answer.visit i).val.y ∧
  (answer.visit (i - 1)).val.x + (answer.visit (i + 1)).val.x =
    2 * (answer.visit i).val.x

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  4 ≤ answer.length ∧ answer.length ≤ puzzle.points.length ∧
  Function.Injective answer.visit ∧
  (∀ i : ZMod answer.length,
    Adjacent (answer.visit i).val (answer.visit (i + 1)).val) ∧
  (∀ clue ∈ puzzle.pearls, ∃ i : ZMod answer.length,
    (answer.visit i).val = clue.point ∧
    match clue.pearl with
    | .white => Straight puzzle answer i ∧
        (¬Straight puzzle answer (i - 1) ∨ ¬Straight puzzle answer (i + 1))
    | .black => ¬Straight puzzle answer i ∧
        Straight puzzle answer (i - 1) ∧ Straight puzzle answer (i + 1))

def loopEdges (puzzle : Puzzle) (answer : Solution puzzle) : Finset (Sym2 Point) :=
  ((List.range answer.length).map fun n =>
    let i : ZMod answer.length := n
    Sym2.mk (answer.visit i).val (answer.visit (i + 1)).val).toFinset

def Puzzle.edgePairs (puzzle : Puzzle) : List (Point × Point) :=
  (List.range puzzle.height).flatMap fun y =>
    (List.range puzzle.width).flatMap fun x =>
      let p : Point := ⟨(y : Int), (x : Int)⟩
      (if x + 1 < puzzle.width then [(p, ⟨(y : Int), (x : Int) + 1⟩)] else []) ++
      (if y + 1 < puzzle.height then [(p, ⟨(y : Int) + 1, (x : Int)⟩)] else [])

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
    pearls :=
      [ ⟨⟨0, 2⟩, .white⟩,
        ⟨⟨0, 4⟩, .white⟩,
        ⟨⟨1, 4⟩, .white⟩,
        ⟨⟨1, 8⟩, .black⟩,
        ⟨⟨2, 2⟩, .black⟩,
        ⟨⟨2, 4⟩, .black⟩,
        ⟨⟨2, 6⟩, .white⟩,
        ⟨⟨3, 3⟩, .white⟩,
        ⟨⟨3, 6⟩, .white⟩,
        ⟨⟨4, 0⟩, .black⟩,
        ⟨⟨4, 5⟩, .white⟩,
        ⟨⟨4, 9⟩, .white⟩,
        ⟨⟨5, 2⟩, .white⟩,
        ⟨⟨5, 7⟩, .white⟩,
        ⟨⟨6, 2⟩, .black⟩,
        ⟨⟨6, 6⟩, .white⟩,
        ⟨⟨7, 0⟩, .white⟩,
        ⟨⟨7, 4⟩, .black⟩,
        ⟨⟨7, 9⟩, .white⟩,
        ⟨⟨8, 6⟩, .white⟩,
        ⟨⟨8, 7⟩, .white⟩,
        ⟨⟨9, 2⟩, .black⟩,
        ⟨⟨9, 9⟩, .black⟩ ] }

def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (Nat × Nat) :=
  puzzle.edgePairs.filterMap fun (a, b) =>
    if Sym2.mk a b ∈ loopEdges puzzle answer then
      some (a.y.toNat * puzzle.width + a.x.toNat, b.y.toNat * puzzle.width + b.x.toNat)
    else none

/-- Edges decoded from the original unique Python symbol grid. -/
def pythonReference : List (Nat × Nat) :=
  [ (1, 2), (1, 11), (2, 3), (3, 4), (4, 5), (5, 15), (6, 7), (6, 16), (7, 8), (8, 9), (9, 19), (10, 11), (10, 20), (13, 14), (13, 23), (14, 15), (16, 17), (17, 18), (18, 28), (19, 29), (20, 21), (21, 22), (22, 32), (23, 33), (24, 25), (24, 34), (25, 26), (26, 27), (27, 37), (28, 38), (29, 39), (32, 42), (33, 43), (34, 44), (35, 36), (35, 45), (36, 37), (38, 48), (39, 49), (40, 41), (40, 50), (41, 42), (43, 44), (45, 55), (47, 48), (47, 57), (49, 59), (50, 60), (51, 52), (51, 61), (52, 53), (53, 54), (54, 64), (55, 65), (57, 67), (58, 59), (58, 68), (60, 70), (61, 71), (62, 63), (62, 72), (63, 64), (65, 66), (66, 67), (68, 69), (69, 79), (70, 80), (71, 81), (72, 82), (74, 75), (74, 84), (75, 76), (76, 77), (77, 78), (78, 88), (79, 89), (80, 81), (82, 92), (84, 94), (85, 86), (85, 95), (86, 87), (87, 88), (89, 99), (92, 93), (93, 94), (95, 96), (96, 97), (97, 98), (98, 99) ]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

/-- A corner cannot carry a white pearl, which requires going straight. -/
def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with pearls := ⟨⟨0, 0⟩, .white⟩ :: examplePuzzle.pearls }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.Masyu
