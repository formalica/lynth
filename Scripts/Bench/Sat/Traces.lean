module

import Lynth

open Lynth.Sat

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

public def main (paths : List String) : IO Unit := do
  for path in paths do
    let cnf ← readCNF path
    let out := Cdcl.cdclSolve cnf 1000000 100
    if !Cdcl.checkTraces cnf out.traces then
      throw (IO.userError s!"invalid chronological learning trace: {path}")
    IO.println s!"traces,{path},{out.learnt},valid"
