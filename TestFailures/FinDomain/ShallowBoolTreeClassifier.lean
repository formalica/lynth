-- Expected to fail until recursive inductive values bounded by a proof are
-- recognized as a finite domain.
import Lynth

inductive BoolTree where
  | leaf : Bool → BoolTree
  | node : BoolTree → BoolTree → BoolTree
deriving DecidableEq

def BoolTree.depth : BoolTree → Nat
  | .leaf _ => 0
  | .node left right => max left.depth right.depth + 1

def BoolTree.containsTrue : BoolTree → Bool
  | .leaf value => value
  | .node left right => left.containsTrue || right.containsTrue

abbrev ShallowTree := { t : BoolTree // t.depth ≤ 1 }

def shallowTreeClassifier :
    { f : ShallowTree → Bool //
      ∀ t, f t = t.val.containsTrue } := by
  lynth
