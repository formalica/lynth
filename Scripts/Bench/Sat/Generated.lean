-- The existing Meta test modules use legacy headers, so their importing
-- benchmark must also use a legacy header. This is not library source.
import Lynth
import Test.FinDomain.Meta.ThreeColoring
import Test.FinDomain.Meta.Sudoku9Inkala

/-! Time the actual synthesized functions, including encoding and decoding.
Their correctness proofs are those checked by the FinDomain Meta tests. -/

@[noinline, nospecialize] def coloring (g : FinDomain.Meta.threeColoring_Graph) : IO Bool :=
  pure (FinDomain.Meta.coloringSolver.1 g).isNone

@[noinline, nospecialize] def sudoku (p : FinDomain.Meta.PartialBoard) : IO Bool :=
  pure (FinDomain.Meta.sudokuInkalaSolver.1 p).isSome

def main : IO Unit := do
  for trial in [0:4] do
    let t0 ← IO.monoNanosNow
    let wheel ← coloring FinDomain.Meta.oddWheel
    let t1 ← IO.monoNanosNow
    let board ← sudoku FinDomain.Meta.example_partial
    let t2 ← IO.monoNanosNow
    if !wheel || !board then throw (IO.userError "generated solver returned an unexpected result")
    IO.println s!"generated,coloring-odd-wheel,{trial},{(t1-t0)/1000}"
    IO.println s!"generated,sudoku-inkala,{trial},{(t2-t1)/1000}"
