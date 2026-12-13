module

public import Lynth.Finite.Guarded

/-! A complete finite index also represents constrained data whose individual
fields have no scalar bounds. A guarded ordinal handles empty source types
without a default value. Duplicate index entries are allowed. -/

namespace Lynth.Finite

@[expose] public def Guarded.byFiniteIndex {α : Type} (index : Index α) : Guarded α where
  Raw := Fin (index.size + 1)
  codec := Codec.finBinary (index.size + 1)
  valid raw := raw.val < index.size
  value raw valid := index.get ⟨raw.val, valid⟩
  encode original := (index.find original).castSucc
  valid_encode original := (index.find original).isLt
  roundtrip original := by
    change index.get (index.find original) = original
    exact index.inverse original

@[expose] public def Index.observe {α β : Type} (index : Index α) (observe : α → β)
    (fallback : β) (raw : Fin (index.size + 1)) : β :=
  if valid : raw.val < index.size then observe (index.get ⟨raw.val, valid⟩) else fallback

private theorem Guarded.fin_eq_byFiniteIndex (bound : Nat) :
    Guarded.fin bound = Guarded.byFiniteIndex (Index.fin bound) := by
  rfl

public theorem Guarded.observe_byFiniteIndex {α β : Type} (index : Index α)
    (observe : α → β) (fallback : β) (raw : Fin (index.size + 1))
    (valid : raw.val < index.size) :
    observe ((Guarded.byFiniteIndex index).value raw valid) =
      index.observe observe fallback raw := by
  change observe (index.get ⟨raw.val, valid⟩) =
    if valid : raw.val < index.size then observe (index.get ⟨raw.val, valid⟩) else fallback
  rw [dite_eq_left valid]

end Lynth.Finite
