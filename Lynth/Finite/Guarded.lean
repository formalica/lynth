module

public import Lynth.Finite.Codec
public import Lynth.Finite.Index

/-! A finite raw representation may require proof fields before it becomes a
source value. These proofs are supplied by the certified raw solution, without
choosing a default inhabitant of the source type. -/

namespace Lynth.Finite

public structure Guarded (α : Type) where
  Raw : Type
  codec : Codec Raw
  valid : Raw → Prop
  value : (raw : Raw) → valid raw → α
  encode : α → Raw
  valid_encode : ∀ value, valid (encode value)
  roundtrip : ∀ original, value (encode original) (valid_encode original) = original

@[expose] public def Guarded.total (codec : Codec α) : Guarded α where
  Raw := α
  codec := codec
  valid _ := True
  value raw _ := raw
  encode value := value
  valid_encode _ := True.intro
  roundtrip _ := rfl

@[expose] public def Guarded.empty (α : Type) [IsEmpty α] : Guarded α where
  Raw := Unit
  codec := Codec.unit
  valid _ := False
  value _ impossible := impossible.elim
  encode _ := ()
  valid_encode value := IsEmpty.false value
  roundtrip value := (IsEmpty.false value).elim

@[expose] public def Guarded.fin (bound : Nat) : Guarded (Fin bound) where
  Raw := Fin (bound + 1)
  codec := Codec.finBinary (bound + 1)
  valid raw := raw.val < bound
  value raw valid := ⟨raw.val, valid⟩
  encode value := value.castSucc
  valid_encode value := value.isLt
  roundtrip value := by cases value; rfl

@[expose] public def Guarded.boundedSubtype (bound : Nat) (predicate : Nat → Prop)
    (upper : ∀ value, predicate value → value ≤ bound) : Guarded { value : Nat // predicate value } where
  Raw := Fin (bound + 1)
  codec := Codec.finBinary (bound + 1)
  valid raw := predicate raw.val
  value raw valid := ⟨raw.val, valid⟩
  encode value := ⟨value.val, Nat.lt_succ_of_le (upper value.val value.property)⟩
  valid_encode value := value.property
  roundtrip value := by cases value; rfl

@[expose] public def Guarded.prod (a : Guarded α) (b : Guarded β) : Guarded (α × β) where
  Raw := a.Raw × b.Raw
  codec := a.codec.prod b.codec
  valid raw := a.valid raw.1 ∧ b.valid raw.2
  value raw valid := (a.value raw.1 valid.1, b.value raw.2 valid.2)
  encode value := (a.encode value.1, b.encode value.2)
  valid_encode value := ⟨a.valid_encode value.1, b.valid_encode value.2⟩
  roundtrip value := by simp only [a.roundtrip, b.roundtrip]

@[expose] public def Guarded.sum (a : Guarded α) (b : Guarded β) : Guarded (α ⊕ β) where
  Raw := a.Raw ⊕ b.Raw
  codec := a.codec.sum b.codec
  valid raw := raw.elim a.valid b.valid
  value raw := match raw with
    | .inl raw => fun valid => .inl (a.value raw valid)
    | .inr raw => fun valid => .inr (b.value raw valid)
  encode value := value.map a.encode b.encode
  valid_encode value := by
    cases value with
    | inl value => exact a.valid_encode value
    | inr value => exact b.valid_encode value
  roundtrip value := by
    cases value with
    | inl value => exact congrArg Sum.inl (a.roundtrip value)
    | inr value => exact congrArg Sum.inr (b.roundtrip value)

/-- A partial field decoder composes over a finite index without requiring
a default field value, including when the index or the field type is empty. -/
@[expose] public def Codec.byIndexPartial (index : Index ι) (field : Codec α) : Codec (ι → α) where
  width := (Codec.pi index.size (fun _ => α) (fun _ => field)).width
  encode value := (Codec.pi index.size (fun _ => α) (fun _ => field)).encode
    (fun i => value (index.get i))
  decode bits := ((Codec.pi index.size (fun _ => α) (fun _ => field)).decode bits).map
    (fun rows argument => rows (index.find argument))
  roundtrip value := by
    change Option.map _ ((Codec.pi index.size (fun _ => α) (fun _ => field)).decode
      ((Codec.pi index.size (fun _ => α) (fun _ => field)).encode _)) = some value
    rw [Codec.roundtrip, Option.map_some]
    apply congrArg some
    funext argument
    change value (index.get (index.find argument)) = value argument
    rw [index.inverse]

@[expose] public def Guarded.function (index : Index ι) (field : Guarded α) : Guarded (ι → α) where
  Raw := ι → field.Raw
  codec := Codec.byIndexPartial index field.codec
  valid raw := ∀ argument, field.valid (raw argument)
  value raw valid argument := field.value (raw argument) (valid argument)
  encode value argument := field.encode (value argument)
  valid_encode value argument := field.valid_encode (value argument)
  roundtrip value := by funext argument; exact field.roundtrip (value argument)

@[expose] public def Guarded.predicate (g : Guarded α) (p : α → Prop) (raw : g.Raw) : Prop :=
  ∃ h : g.valid raw, p (g.value raw h)

@[expose] public def Guarded.witness (g : Guarded α) {p : α → Prop}
    (raw : { value : g.Raw // g.predicate p value }) : { value : α // p value } := by
  have valid : g.valid raw.val := by
    obtain ⟨h, _⟩ := raw.property
    exact h
  refine ⟨g.value raw.val valid, ?_⟩
  obtain ⟨h, hp⟩ := raw.property
  exact hp

@[expose] public def Guarded.toCodec (g : Guarded α) [DecidablePred g.valid] : Codec α where
  width := g.codec.width
  encode value := g.codec.encode (g.encode value)
  decode bits := do
    let raw ← g.codec.decode bits
    if h : g.valid raw then some (g.value raw h) else none
  roundtrip value := by
    change Option.bind (g.codec.decode (g.codec.encode (g.encode value)))
      (fun raw => if h : g.valid raw then some (g.value raw h) else none) = some value
    rw [g.codec.roundtrip]
    dsimp only [Option.bind_some]
    rw [dite_eq_left (g.valid_encode value), g.roundtrip]

@[expose] public def Guarded.compiled {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (g : (i : I) → Guarded (O i))
    (raw : Compiled I (fun i => (g i).Raw) (fun i => (g i).predicate (P i))) : Compiled I O P where
  encode := raw.encode
  decode i model satisfied := (g i).witness (raw.decode i model satisfied)
  complete i value hp := by
    apply raw.complete i ((g i).encode value)
    refine ⟨(g i).valid_encode value, ?_⟩
    simpa only [(g i).roundtrip] using hp

/-- A finite bound inferred from the relation is valid only with a proof
that it covers every source solution. This implication preserves UNSAT. -/
@[expose] public def Compiled.ofRefinement {I : Type} {O : I → Type}
    {P B : (i : I) → O i → Prop}
    (bounded : ∀ i value, P i value → B i value)
    (refined : Compiled I (fun i => { value : O i // B i value })
      (fun i value => P i value.val)) : Compiled I O P where
  encode := refined.encode
  decode i model satisfied := by
    let result := refined.decode i model satisfied
    exact ⟨result.val.val, result.property⟩
  complete i value hp := refined.complete i ⟨value, bounded i value hp⟩ hp

end Lynth.Finite
