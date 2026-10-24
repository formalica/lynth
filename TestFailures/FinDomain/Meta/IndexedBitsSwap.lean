-- Expected to fail until the Meta solver handles indexed recursive finite
-- domains in arbitrary relation problems.
import Lynth

namespace FinDomain.Meta

inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {n : Nat} (head : Bool) (tail : Bits n) : Bits (n + 1)

abbrev BitsProblem := Bits 2 → Bits 2 → Bool

def CorrectBitsSolver
    (solver : BitsProblem → Bits 2 → Option (Bits 2)) : Prop :=
  (∀ problem x y, solver problem x = some y → problem x y = true) ∧
  (∀ problem x, (∃ y, problem x y = true) →
    ∃ y, solver problem x = some y) ∧
  (∀ problem x, solver problem x = none ↔
    ¬∃ y, problem x y = true)

def bitsSolver :
    { solver : BitsProblem → Bits 2 → Option (Bits 2) //
      CorrectBitsSolver solver } := by
  lynth

def swapRelation : BitsProblem := fun x y =>
  match x, y with
  | .cons a (.cons b .nil), .cons c (.cons d .nil) =>
      (c == b) && (d == a)

def noBitsRelation : BitsProblem := fun _ _ => false

def sampleBits : Bits 2 :=
  Bits.cons false (Bits.cons true Bits.nil)

#guard (bitsSolver.1 swapRelation sampleBits).isSome
#guard (bitsSolver.1 noBitsRelation sampleBits).isNone

end FinDomain.Meta
