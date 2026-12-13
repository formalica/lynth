module

public import Lynth.Finite.Guarded
import Mathlib.Data.List.Defs

/-! Opaque functions need tables over their complete finite argument support.
Partial decoders enumerate valid rows without choosing an invalid default. -/

namespace Lynth.Finite

@[expose] public def Index.partial (raw : Index ρ) (decode : ρ → Option α)
    (encode : α → ρ) (roundtrip : ∀ value, decode (encode value) = some value) : Index α :=
  let codes := (List.finRange raw.size).filter fun code => (decode (raw.get code)).isSome
  have contains (value : α) : raw.find (encode value) ∈ codes := by
    simp only [codes, List.mem_filter, List.mem_finRange, true_and]
    rw [raw.inverse, roundtrip]
    rfl
  { size := codes.length
    get position :=
      (decode (raw.get codes[position.val])).get (by
        have member := List.getElem_mem position.isLt
        exact (List.mem_filter.mp member).2)
    find value := ⟨codes.idxOf (raw.find (encode value)),
      List.idxOf_lt_length_iff.mpr (contains value)⟩
    inverse value := by
      simp only [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (contains value))]
      simp only [raw.inverse, roundtrip, Option.get_some] }

@[expose] public def Guarded.index (guarded : Guarded α) (raw : Index guarded.Raw)
    [DecidablePred guarded.valid] : Index α :=
  raw.partial
    (fun value => if proof : guarded.valid value then some (guarded.value value proof) else none)
    guarded.encode
    (fun value => by rw [dite_eq_left (guarded.valid_encode value), guarded.roundtrip])

end Lynth.Finite
