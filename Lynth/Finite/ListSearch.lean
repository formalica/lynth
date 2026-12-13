module

public import Init.Data.List.Basic
import Init.Data.List.Find
import Init.Data.List.Nat.TakeDrop

/-! Search is the length of the prefix before the first matching row.
The bridge applies to arbitrary predicates, including filtered allocations. -/

namespace Lynth.Finite

public theorem findIdx_eq_prefix (values : List α) (predicate : α → Bool) :
    values.findIdx predicate = (values.takeWhile fun value => !(predicate value)).length := by
  induction values with
  | nil => rfl
  | cons value values induction =>
    cases result : predicate value <;>
      simp [List.findIdx_cons, List.takeWhile_cons, result, induction]

end Lynth.Finite
