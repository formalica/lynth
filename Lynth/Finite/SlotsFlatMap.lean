module

public import Lynth.Finite.Slots
public import Batteries.Data.Fin.Basic
import Batteries.Data.Fin.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Basic

/-! A finite allocation for list flattening. Each present outer row contributes
an inner allocation; absent rows contribute no values. The inner width is
independent of the synthesized payload, including for filtered inner lists. -/

namespace Lynth.Finite

variable {α β ι : Type}

private theorem flatMap_filterMap (values : List ι) (rows : ι → Option α)
    (next : α → List β) :
    (values.filterMap rows).flatMap next =
      values.flatMap (fun i => (rows i).elim [] next) := by
  induction values with
  | nil => rfl
  | cons head tail ih => cases h : rows head <;> simp [h, ih]

private theorem filterMap_ofFn_product {m n : Nat}
    (rows : Fin (m * n) → Option α) :
    (List.ofFn rows).filterMap id =
      (List.finRange m).flatMap fun i =>
        (List.finRange n).filterMap fun j => rows (Fin.mkDivMod i j) := by
  rw [List.ofFn_mul]
  simp only [List.filterMap_flatten, List.ofFn_eq_map, List.map_map,
    List.filterMap_map, Function.comp_def, Fin.mkDivMod, Nat.mul_comm, id_eq,
    List.flatMap_def]

@[expose] public def Slots.flatMap (width : Nat) (next : α → Fin width → Option β)
    (slots : Slots α) : Slots β where
  size := slots.size * width
  get i := (slots.get i.divNat).bind fun value => next value i.modNat

private theorem flatMap_rows (width : Nat) (next : α → Fin width → Option β)
    (slots : Slots α) :
    (slots.flatMap width next).toList =
      slots.toList.flatMap fun value => (List.finRange width).filterMap (next value) := by
  change (List.finRange (slots.size * width)).filterMap
    (fun i => (slots.get i.divNat).bind fun value => next value i.modNat) = _
  have product := filterMap_ofFn_product
    (fun i : Fin (slots.size * width) =>
      (slots.get i.divNat).bind fun value => next value i.modNat)
  simp only [List.ofFn_eq_map, List.filterMap_map, Function.comp_def, id_eq] at product
  rw [product]
  simp only [Fin.divNat_mkDivMod, Fin.modNat_mkDivMod]
  rw [Slots.toList, flatMap_filterMap]
  apply List.flatMap_congr
  intro i _
  cases slots.get i <;> simp

public theorem Slots.toList_flatMap (width : Nat) (next : α → Fin width → Option β)
    (slots : Slots α) (function : α → List β)
    (correct : ∀ value, (List.finRange width).filterMap (next value) = function value) :
    (slots.flatMap width next).toList = slots.toList.flatMap function := by
  rw [flatMap_rows]
  exact List.flatMap_congr fun value _ => correct value

end Lynth.Finite
