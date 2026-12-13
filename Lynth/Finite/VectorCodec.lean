module

public import Lynth.Finite.WordCodec
public import Init.Data.Vector.OfFn
import Init.Data.Vector.Lemmas

/-! Fixed-length vectors are finite function tables. Their element layout
composes independently of the vector's array implementation. -/

namespace Lynth.Finite

@[expose] public def vectorEquiv (size : Nat) : (Fin size → α) ≃ Vector α size where
  toFun := Vector.ofFn
  invFun vector i := vector[i.val]
  left_inv values := by funext i; simp
  right_inv vector := Vector.ofFn_getElem

public theorem vector_toList {size : Nat} (vector : Vector α size) :
    (List.ofFn fun i : Fin size => vector[i.val]) = vector.toList := by
  rw [← Vector.toList_ofFn, Vector.ofFn_getElem]

public theorem vector_ofFn_toList {size : Nat} (values : Fin size → α) :
    (Vector.ofFn values).toList = List.ofFn values := Vector.toList_ofFn

end Lynth.Finite
