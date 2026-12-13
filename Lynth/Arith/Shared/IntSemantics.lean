module

public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Pow
import Lean.Elab.Tactic.Omega

/-! Exact Euclidean arithmetic reductions into bounded natural arithmetic.
These identities include division and remainder by zero. -/

namespace Lynth.Arith.Shared

@[expose] public def signedMagnitude (a : Int) : Int :=
  if a < 0 then -(a.natAbs : Int) else (a.natAbs : Int)

public theorem signedMagnitude_eq (a : Int) : signedMagnitude a = a := by
  unfold signedMagnitude
  split
  · exact (Int.eq_neg_natAbs_of_nonpos (by omega)).symm
  · exact (Int.eq_natAbs_of_nonneg (by omega)).symm

private theorem successor_ne_zero (n : Nat) : (n : Int) + 1 ≠ 0 := by omega
private theorem successor_not_negative (n : Nat) : ¬((n : Int) + 1 < 0) := by omega
private theorem successor_abs (n : Nat) : ((n : Int) + 1).natAbs = n + 1 := rfl

@[expose] public def edivExpansion (a b : Int) : Int :=
  if b = 0 then 0
  else if a < 0 then
    let magnitude := ((-a - 1).toNat / b.natAbs + 1 : Nat)
    if b < 0 then (magnitude : Int) else -(magnitude : Int)
  else
    let magnitude := a.toNat / b.natAbs
    if b < 0 then -(magnitude : Int) else (magnitude : Int)

public theorem edivExpansion_eq (a b : Int) : edivExpansion a b = a / b := by
  change edivExpansion a b = Int.ediv a b
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases b <;> simp only [edivExpansion, Int.ediv] <;>
        simp [Int.not_ofNat_neg, successor_ne_zero, successor_not_negative, successor_abs]
    | negSucc b => simp only [edivExpansion, Int.ediv]; simp [Int.not_ofNat_neg]
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases b <;> simp only [edivExpansion, Int.ediv] <;>
        simp [Int.negSucc_eq, successor_ne_zero, successor_not_negative, successor_abs]
    | negSucc b =>
      simp only [edivExpansion, Int.ediv]
      simp [Int.negSucc_eq, successor_ne_zero, successor_abs]

@[expose] public def emodExpansion (a b : Int) : Int :=
  if a < 0 then
    (b.natAbs : Int) - (((-a - 1).toNat % b.natAbs + 1 : Nat) : Int)
  else ((a.toNat % b.natAbs : Nat) : Int)

public theorem emodExpansion_eq (a b : Int) : emodExpansion a b = a % b := by
  change emodExpansion a b = Int.emod a b
  cases a with
  | ofNat a => simp only [emodExpansion, Int.emod]; simp [Int.not_ofNat_neg]
  | negSucc a =>
    simp only [emodExpansion, Int.emod]
    simp [Int.negSucc_eq, Int.subNatNat_eq_coe]

@[expose] public def powExpansion (a : Int) (exponent : Nat) : Int :=
  let magnitude := (a.natAbs ^ exponent : Nat)
  if a < 0 then
    if exponent % 2 = 0 then (magnitude : Int) else -(magnitude : Int)
  else (magnitude : Int)

public theorem powExpansion_eq (a : Int) (exponent : Nat) :
    powExpansion a exponent = a ^ exponent := by
  by_cases ha : a < 0
  · have h := Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt ha)
    have hp := (congrArg (fun x : Int => x ^ exponent) h).trans Int.neg_pow
    rw [hp]
    by_cases he : exponent % 2 = 0
    · simp [powExpansion, ha, he, Int.natCast_pow]
    · have ho : exponent % 2 = 1 := by have := Nat.mod_lt exponent (by decide : 0 < 2); omega
      simp [powExpansion, ha, he, ho, Int.natCast_pow]
  · have h := Int.eq_natAbs_of_nonneg (Int.not_lt.mp ha)
    rw [congrArg (fun x : Int => x ^ exponent) h]
    simp [powExpansion, ha, Int.natCast_pow]

end Lynth.Arith.Shared
