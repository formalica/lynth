module

public import Lynth.Finite.Reflection
import Init.Data.List.Perm
import Init.Data.List.Count

/-! Permutation compares multiplicities over the two finite supports. Its
equality callback uses the same structural reflection as other expressions. -/

namespace Lynth.Finite.Reflection

@[expose] public def permutation (left right : List α) (equal : α → α → Bool) : Bool :=
  (left ++ right).all fun value =>
    (left.filter (equal value)).length == (right.filter (equal value)).length

public theorem permutation_correct (left right : List α) (equal : α → α → Bool)
    (correct : ∀ a b, equal a b = true ↔ a = b) :
    permutation left right equal = true ↔ left.Perm right := by
  classical
  have count_filter (values : List α) (value : α) :
      (values.filter (equal value)).length = values.count value := by
    rw [List.count_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro item membership
    apply Bool.eq_iff_iff.mpr
    rw [correct, beq_iff_eq]
    exact eq_comm
  simp only [permutation, List.all_eq_true, beq_iff_eq, count_filter]
  constructor
  · intro counts
    apply List.perm_iff_count.mpr
    intro value
    by_cases member : value ∈ left ++ right
    · exact counts value member
    · have leftAbsent : value ∉ left := fun h => member (List.mem_append_left _ h)
      have rightAbsent : value ∉ right := fun h => member (List.mem_append_right _ h)
      rw [List.count_eq_zero_of_not_mem leftAbsent, List.count_eq_zero_of_not_mem rightAbsent]
  · intro perm value membership
    exact perm.count_eq value

end Lynth.Finite.Reflection
