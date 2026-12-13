module

public import Init.Data.List.Range

/-! A constant-motive natural recursor is a finite state fold. This equation
is independent of the state representation and the recursively composed step. -/

namespace Lynth.Finite

public theorem natRec_eq_fold {State : Type u} (initial : State)
    (step : Nat → State → State) (count : Nat) :
    Nat.rec initial step count =
      (List.range count).foldl (fun state i => step i state) initial := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change step count (Nat.rec initial step count) = _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

end Lynth.Finite
