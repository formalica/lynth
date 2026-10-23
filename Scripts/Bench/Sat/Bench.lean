module

import Lynth

open Lynth.Sat

def verdict : Option SatResult → String
  | some (.sat _) => "SAT"
  | some .unsat => "UNSAT"
  | none => "UNKNOWN"

def readCNF (path : String) : IO CNF := do
  let text ← IO.FS.readFile path
  let mut clauses : CNF := []
  let mut current : Clause := []
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString.replace "\t" " "
    if line.startsWith "%" then break
    if line.startsWith "c" || line.startsWith "p" then continue
    for token in line.splitOn " " do
      if token.isEmpty then continue
      let some l := token.toInt? | throw (IO.userError s!"invalid DIMACS literal: {token}")
      if l == 0 then
        clauses := current.reverse :: clauses
        current := []
      else current := l :: current
  if !current.isEmpty then throw (IO.userError "unterminated DIMACS clause")
  return clauses.reverse

@[noinline] def runSolve (cnf : CNF) (fuel restart : Nat) : IO Cdcl.CdclOut :=
  pure (Cdcl.cdclSolve cnf fuel restart)

def ms (ns : Nat) : String := toString (ns / 1000000) ++ "." ++
  String.ofList (List.replicate (3 - (toString ((ns / 1000) % 1000)).length) '0') ++
  toString ((ns / 1000) % 1000)

def bench (path : String) (fuel : Nat) : IO Unit := do
  let cnf ← readCNF path
  let vars := numVars cnf
  let lits := cnf.foldl (fun n cl => n + cl.length) 0
  for trial in List.range 4 do
    let t0 ← IO.monoNanosNow
    let out ← runSolve cnf fuel 100
    let t1 ← IO.monoNanosNow
    IO.println s!"full,{path},{trial},{vars},{cnf.length},{lits},{verdict out.result},{out.learnt},{out.restarts},{ms (t1-t0)}"

def rng (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def randomCNF (seed nv nc : Nat) : CNF := Id.run do
  let mut s := UInt64.ofNat (seed + 1)
  let mut cs : CNF := []
  for _ in List.range nc do
    s := rng s
    let len := 2 + ((s >>> 32).toNat % 3)
    let mut cl : Clause := []
    for _ in List.range len do
      s := rng s
      let v := 1 + ((s >>> 32).toNat % nv)
      s := rng s
      cl := (if (s >>> 32).toNat % 2 == 0 then (v : Int) else -(v : Int)) :: cl
    cs := cl :: cs
  return cs

def fuzz (count : Nat) : IO Unit := do
  let mut unknown := 0
  let mut longUnknown := 0
  for seed in List.range count do
    let nv := 4 + seed % 5
    let cnf := randomCNF seed nv (nv * 4 + 3)
    let sat := (List.range (2 ^ nv)).any fun mask =>
      checkSat cnf ((List.range nv).map fun i => some ((mask / 2 ^ i) % 2 == 1))
    for fuel in [5, 8, 10, 12, 15, 20, 30, 50, 100, 1000] do
      let out ← runSolve cnf fuel 100
      match out.result with
      | some .unsat =>
        if sat then
          IO.println s!"UNSOUND seed={seed} nv={nv} fuel={fuel} cnf={repr cnf}"
          throw (IO.userError "incorrect SAT solver verdict")
      | some (.sat m) =>
        if !sat || !checkSat cnf m then
          IO.println s!"BAD MODEL seed={seed} fuel={fuel} cnf={repr cnf}"
          throw (IO.userError "incorrect SAT solver verdict")
      | none =>
        unknown := unknown + 1
        if fuel == 1000 then
          longUnknown := longUnknown + 1
          if longUnknown ≤ 3 then
            IO.println s!"UNKNOWN seed={seed} nv={nv} fuel={fuel} sat={sat} cnf={repr cnf}"
    if seed % 1000 == 999 then IO.println s!"checked {seed+1} seeds"
  IO.println s!"fuzz cases={count * 10},incorrect=0,unknown={unknown},unknownAt1000={longUnknown}"
  if longUnknown != 0 then
    throw (IO.userError "small exhaustive fuzz case failed to decide with ample fuel")

public def main (args : List String) : IO Unit := do
  match args with
  | "fuzz" :: count :: _ => fuzz (count.toNat?.getD 1000)
  | "edge" :: _ =>
    for (cnf, fuel, restart) in [(([[1]] : CNF), 0, 100), ([[1, 2]], 100, 0),
        ([[1, 2]], 10000, 0), ([[1, 2]], 100000, 0), ([[1, 2]], 100, 100)] do
      let out ← runSolve cnf fuel restart
      IO.println s!"edge,{repr cnf},fuel={fuel},restart={restart},{verdict out.result},restarts={out.restarts}"
  | fuel :: paths =>
    for path in paths do bench path (fuel.toNat?.getD 1000000)
  | [] => IO.println "Usage: python3 Scripts/Bench/Sat/run.py FUEL FILE..."
