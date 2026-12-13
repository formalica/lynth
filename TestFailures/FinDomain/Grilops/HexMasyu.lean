/-
Self-contained high-level encoding of the grilops HexMasyu example.

Original examples: https://github.com/obijywk/grilops/tree/master/examples
Original source: https://github.com/obijywk/grilops/blob/master/examples/hex_masyu.py
Original puzzle: https://www.gmpuzzles.com/blog/2015/02/hex-masyu-serkan-yurekli/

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

namespace FinDomain.Grilops.HexMasyu

structure Point where
  y : Int
  x : Int
deriving DecidableEq, Repr

def Point.add (a b : Point) : Point := ⟨a.y + b.y, a.x + b.x⟩
def Point.sub (a b : Point) : Point := ⟨a.y - b.y, a.x - b.x⟩

def neighborVectors : List Point :=
  [⟨0, 2⟩, ⟨0, -2⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩]

def Adjacent (a b : Point) : Prop := b.sub a ∈ neighborVectors

inductive Pearl where
  | white | black
deriving DecidableEq, Repr

structure Clue where
  point : Point
  pearl : Pearl
deriving Repr

structure Puzzle where
  rowWidths : List Nat
  pearls : List Clue
deriving Repr

def Puzzle.points (puzzle : Puzzle) : List Point :=
  puzzle.rowWidths.zipIdx.flatMap fun (width, row) =>
    (List.range width).map fun col =>
      ⟨(row : Int), 2 * (col : Int) + 1 - (width : Int)⟩

abbrev Puzzle.Cell (puzzle : Puzzle) := { p : Point // p ∈ puzzle.points }

structure Solution (puzzle : Puzzle) where
  length : Nat
  positive : 0 < length
  visit : ZMod length → puzzle.Cell

def Straight (puzzle : Puzzle) (answer : Solution puzzle) (i : ZMod answer.length) : Prop :=
  (answer.visit (i - 1)).val.add (answer.visit (i + 1)).val =
    (answer.visit i).val.add (answer.visit i).val

/-- Two hex-grid directions make an allowed 120-degree interior angle precisely
when their sum is again a unit neighbor vector. Adjacent 60-degree pairs fail. -/
def Turn (puzzle : Puzzle) (answer : Solution puzzle) (i : ZMod answer.length) : Prop :=
  Adjacent (answer.visit i).val
    (((answer.visit (i - 1)).val.add (answer.visit (i + 1)).val).sub (answer.visit i).val)

def ValidSolution (puzzle : Puzzle) (answer : Solution puzzle) : Prop :=
  3 ≤ answer.length ∧ answer.length ≤ puzzle.points.length ∧
  Function.Injective answer.visit ∧
  (∀ i : ZMod answer.length,
    Adjacent (answer.visit i).val (answer.visit (i + 1)).val ∧
    (Straight puzzle answer i ∨ Turn puzzle answer i)) ∧
  (∀ clue ∈ puzzle.pearls, ∃ i : ZMod answer.length,
    (answer.visit i).val = clue.point ∧
    match clue.pearl with
    | .white => Straight puzzle answer i ∧
        (Turn puzzle answer (i - 1) ∨ Turn puzzle answer (i + 1))
    | .black => Turn puzzle answer i ∧
        Straight puzzle answer (i - 1) ∧ Straight puzzle answer (i + 1))

def loopEdges (puzzle : Puzzle) (answer : Solution puzzle) : Finset (Sym2 Point) :=
  ((List.range answer.length).map fun n =>
    let i : ZMod answer.length := n
    Sym2.mk (answer.visit i).val (answer.visit (i + 1)).val).toFinset

/-- A concrete puzzle instance returns either a checked solution or a proof
that no solution exists. --/
abbrev InstanceAnswer (puzzle : Puzzle) :=
  { answer : Solution puzzle // ValidSolution puzzle answer } ⊕'
    (∀ answer : Solution puzzle, ¬ValidSolution puzzle answer)

def instanceResult (puzzle : Puzzle) : InstanceAnswer puzzle → Option (Solution puzzle)
  | .inl answer => some answer.val
  | .inr _ => none


def examplePuzzle : Puzzle :=
  { rowWidths := [9, 10, 11, 12, 13, 14, 15, 16, 17, 16, 15, 14, 13, 12, 11, 10, 9]
    pearls :=
      [ ⟨⟨0, 4⟩, .black⟩,
        ⟨⟨1, -5⟩, .black⟩,
        ⟨⟨1, 1⟩, .white⟩,
        ⟨⟨2, -8⟩, .white⟩,
        ⟨⟨2, -6⟩, .white⟩,
        ⟨⟨2, 0⟩, .white⟩,
        ⟨⟨2, 10⟩, .black⟩,
        ⟨⟨3, -9⟩, .black⟩,
        ⟨⟨3, 7⟩, .white⟩,
        ⟨⟨4, 0⟩, .black⟩,
        ⟨⟨4, 4⟩, .black⟩,
        ⟨⟨5, -5⟩, .white⟩,
        ⟨⟨6, -12⟩, .white⟩,
        ⟨⟨6, 14⟩, .white⟩,
        ⟨⟨7, 1⟩, .white⟩,
        ⟨⟨7, 7⟩, .black⟩,
        ⟨⟨8, -14⟩, .white⟩,
        ⟨⟨8, -12⟩, .white⟩,
        ⟨⟨8, -6⟩, .white⟩,
        ⟨⟨8, 0⟩, .black⟩,
        ⟨⟨8, 6⟩, .white⟩,
        ⟨⟨8, 12⟩, .black⟩,
        ⟨⟨8, 14⟩, .white⟩,
        ⟨⟨9, -7⟩, .white⟩,
        ⟨⟨9, -1⟩, .black⟩,
        ⟨⟨10, -14⟩, .white⟩,
        ⟨⟨10, 12⟩, .white⟩,
        ⟨⟨11, 5⟩, .white⟩,
        ⟨⟨12, -4⟩, .white⟩,
        ⟨⟨12, 0⟩, .black⟩,
        ⟨⟨13, -7⟩, .black⟩,
        ⟨⟨13, 9⟩, .white⟩,
        ⟨⟨14, -10⟩, .white⟩,
        ⟨⟨14, 0⟩, .black⟩,
        ⟨⟨14, 6⟩, .black⟩,
        ⟨⟨14, 8⟩, .white⟩,
        ⟨⟨15, -1⟩, .black⟩,
        ⟨⟨15, 5⟩, .white⟩,
        ⟨⟨16, -4⟩, .white⟩ ] }

/-- Indices are in the original row order, independent of loop traversal. -/
def snapshot (puzzle : Puzzle) (answer : Solution puzzle) : List (Nat × Nat) :=
  puzzle.points.zipIdx.flatMap fun (a, i) =>
    puzzle.points.zipIdx.filterMap fun (b, j) =>
      if i < j ∧ Sym2.mk a b ∈ loopEdges puzzle answer then some (i, j) else none

def pythonReference : List (Nat × Nat) :=
  [(1, 2), (1, 10), (2, 3), (3, 4), (4, 5), (5, 6), (6, 16), (10, 20), (11, 12), (11, 21), (12, 13), (13, 14), (14, 15), (15, 26), (16, 27), (20, 31), (21, 32), (22, 23), (22, 33), (23, 24), (24, 25), (25, 37), (26, 38), (27, 28), (28, 29), (29, 41), (31, 44), (32, 45), (33, 46), (37, 50), (38, 39), (39, 40), (40, 53), (41, 54), (44, 58), (45, 59), (46, 47), (47, 48), (48, 62), (50, 51), (51, 52), (52, 66), (53, 67), (54, 68), (56, 57), (56, 70), (57, 72), (58, 73), (59, 74), (62, 77), (66, 80), (67, 81), (68, 83), (70, 85), (72, 87), (73, 88), (74, 89), (77, 92), (80, 95), (81, 97), (83, 99), (85, 101), (86, 87), (86, 102), (88, 105), (89, 106), (92, 108), (93, 94), (93, 109), (94, 111), (95, 112), (97, 114), (99, 115), (101, 117), (102, 118), (103, 104), (103, 119), (104, 121), (105, 122), (106, 107), (107, 108), (109, 126), (111, 128), (112, 129), (114, 130), (115, 131), (117, 133), (118, 134), (119, 135), (121, 137), (122, 123), (123, 124), (124, 140), (126, 142), (128, 143), (129, 144), (130, 145), (131, 146), (133, 148), (134, 149), (135, 136), (136, 151), (137, 138), (138, 139), (139, 154), (140, 155), (142, 156), (143, 157), (144, 158), (145, 159), (146, 160), (148, 162), (149, 150), (150, 164), (151, 165), (154, 168), (155, 156), (157, 170), (158, 172), (159, 173), (160, 174), (162, 175), (164, 177), (165, 166), (166, 167), (167, 180), (168, 169), (169, 170), (172, 184), (173, 185), (174, 186), (175, 187), (177, 178), (178, 179), (179, 191), (180, 192), (184, 195), (185, 196), (186, 197), (187, 198), (191, 202), (192, 193), (193, 194), (194, 195), (196, 206), (197, 207), (198, 199), (199, 209), (202, 203), (203, 204), (204, 205), (205, 206), (207, 216), (209, 210), (210, 211), (211, 212), (212, 213), (213, 214), (214, 215), (215, 216)]

def exampleAnswer : InstanceAnswer examplePuzzle := by
  lynth

def exampleResult : Option (Solution examplePuzzle) :=
  instanceResult examplePuzzle exampleAnswer

#eval exampleResult.map (snapshot examplePuzzle)
#eval decide (exampleResult.map (snapshot examplePuzzle) = some pythonReference)
#guard exampleResult.map (snapshot examplePuzzle) = some pythonReference

def contradictoryPuzzle : Puzzle :=
  { examplePuzzle with pearls := ⟨⟨0, -8⟩, .white⟩ :: examplePuzzle.pearls }


def contradictoryAnswer : InstanceAnswer contradictoryPuzzle := by
  lynth

#eval (instanceResult contradictoryPuzzle contradictoryAnswer).isNone
#guard (instanceResult contradictoryPuzzle contradictoryAnswer).isNone

end FinDomain.Grilops.HexMasyu
