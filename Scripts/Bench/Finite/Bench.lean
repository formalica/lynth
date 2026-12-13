module

import Lynth

/-!
Run with `lake env lean --run Scripts/Bench/Finite/Bench.lean`.
Measure circuit construction/CNF emission separately from SAT search. The
shared XOR chain is intentionally easy; it does not benchmark hard puzzles.
-/

open Lynth.Finite Lynth.Sat

private def chain (count : Nat) : (size : Nat) × (Circuit 2 size × Fin size) :=
  go count 2 Circuit.nil 1
where
  go (remaining size : Nat) (c : Circuit 2 size) (out : Fin size) :
      (size : Nat) × (Circuit 2 size × Fin size) :=
    match remaining with
    | 0 => ⟨size, c, out⟩
    | n + 1 =>
      let first : Fin size := ⟨0, by have := out.isLt; omega⟩
      go n (size + 1) (c.push (.binary Bool.xor first out)) (Fin.last size)

@[noinline] private def buildStage (count : Nat) : IO ((size : Nat) × (Circuit 2 size × Fin size)) := do
  let built := chain count
  if built.1 == 0 then throw (IO.userError "empty circuit")
  return built

@[noinline] private def encodeStage {size : Nat} (c : Circuit 2 size)
    (out : Fin size) : IO (CNF × Nat) := do
  let cnf := c.assertCNF out
  let clauses := cnf.length
  if clauses == 0 then throw (IO.userError "empty encoding")
  return (cnf, clauses)

@[noinline] private def solveStage (cnf : CNF) : IO String := do
  match (Lynth.Sat.Cdcl.cdclSolve cnf 2000000).result with
  | some (.sat _) => return "sat"
  | some .unsat => return "unsat"
  | none => return "unknown"

private def measureCircuit (count : Nat) : IO Unit := do
  let started ← IO.monoMsNow
  let ⟨size, c, out⟩ ← buildStage count
  let built ← IO.monoMsNow
  let (cnf, clauses) ← encodeStage c out
  let encoded ← IO.monoMsNow
  let status ← solveStage cnf
  let solved ← IO.monoMsNow
  IO.println s!"nodes={count} wires={size} clauses={clauses} build_ms={built-started} encode_ms={encoded-built} solve_ms={solved-encoded} result={status}"

public def main : IO Unit := do
  for count in [1024, 4096, 16384, 65536] do
    measureCircuit count
