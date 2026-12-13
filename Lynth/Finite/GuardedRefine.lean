module

public import Lynth.Finite.Guarded

/-! Constructive proof extraction composes refinements without making
proof fields into SAT inputs or choosing a default source value. -/

namespace Lynth.Finite

@[expose] public def Guarded.equiv (g : Guarded α) (equivalence : α ≃ β) : Guarded β where
  Raw := g.Raw
  codec := g.codec
  valid := g.valid
  value raw proof := equivalence (g.value raw proof)
  encode value := g.encode (equivalence.symm value)
  valid_encode value := g.valid_encode (equivalence.symm value)
  roundtrip value := by rw [g.roundtrip, equivalence.apply_symm_apply]

public theorem Guarded.proofWitness {p : Prop} {q : p → Prop}
    (h : ∃ proof, q proof) : p :=
  h.elim (fun proof _ => proof)

public theorem Guarded.proofRest {p : Prop} {q : p → Prop}
    (h : ∃ proof, q proof) : q (Guarded.proofWitness h) :=
  h.elim (fun _ rest => rest)

@[expose] public def Guarded.subtype (g : Guarded α) (predicate : α → Prop) :
    Guarded { value : α // predicate value } where
  Raw := g.Raw
  codec := g.codec
  valid raw := ∃ proof : g.valid raw, predicate (g.value raw proof)
  value raw proof := ⟨g.value raw (Guarded.proofWitness proof), Guarded.proofRest proof⟩
  encode value := g.encode value.val
  valid_encode value := ⟨g.valid_encode value.val, by simpa only [g.roundtrip] using value.property⟩
  roundtrip value := by
    apply Subtype.ext
    exact g.roundtrip value.val

end Lynth.Finite
