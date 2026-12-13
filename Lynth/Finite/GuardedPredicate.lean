module

public import Lynth.Finite.GuardedRefine

/-! Push source predicates through representation constructors before proof
arguments are introduced. Branch guards keep their own typed witnesses. -/

namespace Lynth.Finite

public theorem Guarded.predicate_total (codec : Codec α) (predicate : α → Prop) (raw : α) :
    (Guarded.total codec).predicate predicate raw ↔ predicate raw := by
  constructor
  · rintro ⟨_, proof⟩
    exact proof
  · intro proof
    exact ⟨True.intro, proof⟩

public theorem Guarded.predicate_empty (α : Type) [IsEmpty α]
    (predicate : α → Prop) (raw : Unit) :
    (Guarded.empty α).predicate predicate raw ↔ False := by
  constructor
  · rintro ⟨impossible, _⟩
    exact impossible
  · exact False.elim

public theorem Guarded.predicate_sum (left : Guarded α) (right : Guarded β)
    (predicate : α ⊕ β → Prop) (raw : left.Raw ⊕ right.Raw) :
    (left.sum right).predicate predicate raw ↔
      raw.elim (fun value => left.predicate (fun x => predicate (.inl x)) value)
        (fun value => right.predicate (fun x => predicate (.inr x)) value) := by
  cases raw <;> rfl

public theorem Guarded.predicate_prod (left : Guarded α) (right : Guarded β)
    (predicate : α × β → Prop) (raw : left.Raw × right.Raw) :
    (left.prod right).predicate predicate raw ↔
      left.predicate (fun x => right.predicate (fun y => predicate (x, y)) raw.2) raw.1 := by
  constructor
  · rintro ⟨valid, proof⟩
    exact ⟨valid.1, valid.2, proof⟩
  · rintro ⟨validLeft, validRight, proof⟩
    exact ⟨⟨validLeft, validRight⟩, proof⟩

public theorem Guarded.predicate_equiv (guarded : Guarded α) (equivalence : α ≃ β)
    (predicate : β → Prop) (raw : guarded.Raw) :
    (guarded.equiv equivalence).predicate predicate raw ↔
      guarded.predicate (fun value => predicate (equivalence value)) raw := Iff.rfl

end Lynth.Finite
