module

import Lynth

/-! Native storage experiments; no alternate SAT implementation.
All arrays are built outside the timed region. -/

@[specialize α] def churn {α : Type} [Neg α] (input : Array α) (rounds : Nat) : Array α := Id.run do
  let mut a := input
  for _ in [0:rounds] do
    for i in [0:a.size] do
      a := a.modify i (- ·)
  return a

@[noinline] def runInt (a : Array Int) (rounds : Nat) : IO (Array Int) := pure (churn a rounds)
@[noinline] def run64 (a : Array Int64) (rounds : Nat) : IO (Array Int64) := pure (churn a rounds)
@[noinline] def run32 (a : Array Int32) (rounds : Nat) : IO (Array Int32) := pure (churn a rounds)

@[noinline] def phaseNat (input : Array Nat) (rounds : Nat) : IO (Array Nat) := pure <| Id.run do
  let mut a := input
  for _ in [0:rounds] do
    for i in [0:a.size] do
      a := a.modify i (fun x => (x + 1) % 4)
  return a

@[noinline] def phaseByte (input : ByteArray) (rounds : Nat) : IO ByteArray := pure <| Id.run do
  let mut a := input
  for _ in [0:rounds] do
    for i in [0:a.size] do
      a := a.set! i ((a[i]! + 1) % 4)
  return a

public def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 100000
  let rounds := (args[1]?.bind String.toNat?).getD 16
  for trial in [0:3] do
    let ints := (List.range n).toArray.map fun i => Int.ofNat (i + 1)
    let fixed64 := (List.range n).toArray.map fun i => Int64.ofNat (i + 1)
    let fixed32 := (List.range n).toArray.map fun i => Int32.ofNat (i + 1)
    let naturals := Array.replicate n 0
    let bytes := ByteArray.mk (Array.replicate n 0)
    let t0 ← IO.monoNanosNow
    let a ← runInt ints rounds
    let t1 ← IO.monoNanosNow
    let b ← run64 fixed64 rounds
    let t2 ← IO.monoNanosNow
    let c ← run32 fixed32 rounds
    let t3 ← IO.monoNanosNow
    let d ← phaseNat naturals rounds
    let t4 ← IO.monoNanosNow
    let e ← phaseByte bytes rounds
    let t5 ← IO.monoNanosNow
    IO.println s!"representation,{trial},Int,{(t1-t0)/1000},{a.size}"
    IO.println s!"representation,{trial},Int64,{(t2-t1)/1000},{b.size}"
    IO.println s!"representation,{trial},Int32,{(t3-t2)/1000},{c.size}"
    IO.println s!"representation,{trial},phaseNat,{(t4-t3)/1000},{d.size}"
    IO.println s!"representation,{trial},phaseByte,{(t5-t4)/1000},{e.size}"
