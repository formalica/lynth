-- Expected to fail until the Meta solver handles custom finite inductive
-- types as graph vertices and color values.
import Lynth

namespace FinDomain.Meta

inductive Vertex
  | v0
  | v1
  | v2
  | v3
deriving DecidableEq

inductive Color
  | red
  | green
  | blue
deriving DecidableEq

abbrev Graph := Vertex → Vertex → Bool
abbrev Coloring := Vertex → Color

def ColoringValid (g : Graph) (c : Coloring) : Prop :=
  ∀ u v, g u v = true → c u ≠ c v

def CorrectColoringSolver
    (solver : Graph → Option Coloring) : Prop :=
  (∀ g c, solver g = some c → ColoringValid g c) ∧
  (∀ g, (∃ c, ColoringValid g c) →
    ∃ c, solver g = some c) ∧
  (∀ g, solver g = none ↔
    ¬∃ c, ColoringValid g c)

def customColoringSolver :
    { solver : Graph → Option Coloring //
      CorrectColoringSolver solver } := by
  lynth

def emptyGraph : Graph := fun _ _ => false
def completeGraph : Graph := fun u v => decide (u ≠ v)

#guard (customColoringSolver.1 emptyGraph).isSome
#guard (customColoringSolver.1 completeGraph).isNone

end FinDomain.Meta
