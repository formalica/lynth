module

public import Lynth.Finite.GuardedRefine
public import Init.Data.List.OfFn
import Init.Data.List.Lemmas

/-! Certified fixed-length list presentations are function tables. Additional
list constraints remain guards; the length implication proves completeness. -/

namespace Lynth.Finite

private theorem ofFn_bounded_get {size : Nat} (values : List α) (length : values.length = size) :
    (List.ofFn fun i : Fin size => values[i.val]'(by simpa only [length] using i.isLt)) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length.symm
  · intro i hi hj
    simp only [List.getElem_ofFn]

@[expose] public def listPredicateEquiv (size : Nat) (predicate : List α → Prop)
    (length : ∀ values, predicate values → values.length = size) :
    { values : Fin size → α // predicate (List.ofFn values) } ≃
      { values : List α // predicate values } where
  toFun values := ⟨List.ofFn values.val, values.property⟩
  invFun values :=
    ⟨fun i => values.val[i.val]'(by rw [length values.val values.property]; exact i.isLt),
      by simpa only [ofFn_bounded_get _ (length values.val values.property)] using values.property⟩
  left_inv values := by
    apply Subtype.ext
    funext i
    simp only [List.getElem_ofFn]
  right_inv values := by
    apply Subtype.ext
    exact ofFn_bounded_get _ (length values.val values.property)

@[expose] public def Guarded.fixedList {size : Nat} (index : Index (Fin size)) (field : Guarded α)
    (predicate : List α → Prop) (length : ∀ values, predicate values → values.length = size) :
    Guarded { values : List α // predicate values } :=
  ((Guarded.function index field).subtype (fun values => predicate (List.ofFn values))).equiv
    (listPredicateEquiv size predicate length)

end Lynth.Finite
