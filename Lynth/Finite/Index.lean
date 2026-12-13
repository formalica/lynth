module

public import Lynth.Finite.WordCodec
import Mathlib.Data.List.Nodup

namespace Lynth.Finite

/-- Finite indexing needs a right inverse. Duplicate entries in a finite
container are allowed; function decoding consistently selects one entry. -/
public structure Index (α : Type) where
  size : Nat
  get : Fin size → α
  find : α → Fin size
  inverse : ∀ value, get (find value) = value

@[expose] public def Index.fin (n : Nat) : Index (Fin n) where
  size := n
  get := id
  find := id
  inverse _ := rfl

@[expose] public def Index.boundedNatLT (bound : Nat) : Index { value : Nat // value < bound } where
  size := bound
  get value := ⟨value.val, value.isLt⟩
  find value := ⟨value.val, value.property⟩
  inverse _ := rfl

@[expose] public def Index.boundedNatLE (bound : Nat) : Index { value : Nat // value ≤ bound } where
  size := bound + 1
  get value := ⟨value.val, Nat.le_of_lt_succ value.isLt⟩
  find value := ⟨value.val, Nat.lt_succ_of_le value.property⟩
  inverse value := Subtype.ext rfl

@[expose] public def Index.prod {α β : Type} (a : Index α) (b : Index β) : Index (α × β) where
  size := a.size * b.size
  get i :=
    let pair := finProdFinEquiv.symm i
    (a.get pair.1, b.get pair.2)
  find value := finProdFinEquiv (a.find value.1, b.find value.2)
  inverse value := by simp only [Equiv.symm_apply_apply, a.inverse, b.inverse]

@[expose] public def Index.sum {α β : Type} (a : Index α) (b : Index β) : Index (α ⊕ β) where
  size := a.size + b.size
  get := Fin.addCases (fun i => .inl (a.get i)) (fun i => .inr (b.get i))
  find value := match value with
    | .inl x => (a.find x).castAdd b.size
    | .inr y => Fin.natAdd a.size (b.find y)
  inverse value := by
    cases value <;> simp only [Fin.addCases_left, Fin.addCases_right, a.inverse, b.inverse]

@[expose] public def Index.transport {α β : Type} (index : Index α) (equivalence : α ≃ β) :
    Index β where
  size := index.size
  get i := equivalence (index.get i)
  find value := index.find (equivalence.symm value)
  inverse value := by
    rw [index.inverse, Equiv.apply_symm_apply]

@[expose] public def Index.ofList {α : Type} [DecidableEq α] (values : List α) :
    Index { value : α // value ∈ values } where
  size := values.length
  get i := ⟨values[i.val], List.getElem_mem i.isLt⟩
  find value := ⟨values.idxOf value.val, List.idxOf_lt_length_iff.mpr value.property⟩
  inverse value := by
    apply Subtype.ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr value.property)

public theorem Index.nonzero {α : Type} (index : Index α) (h : 0 < index.size) : NeZero index.size :=
  ⟨by omega⟩

public theorem Index.eq_iff_find_eq {α : Type} (index : Index α) (a b : α) :
    a = b ↔ index.find a = index.find b := by
  constructor
  · exact congrArg index.find
  · intro h
    simpa only [index.inverse] using congrArg index.get h

@[expose] public def Codec.emptyFunction {ι α : Type} (index : Index ι)
    (empty : index.size = 0) : Codec (ι → α) where
  width := 0
  encode _ := Fin.elim0
  decode _ := some fun i => (empty ▸ index.find i).elim0
  roundtrip value := by
    apply congrArg some
    funext i
    exact (empty ▸ index.find i).elim0

@[expose] public def Codec.byIndex {ι α : Type} (index : Index ι) (c : Codec α)
    (decode : (Fin c.width → Bool) → α)
    (h : ∀ bits, c.decode bits = some (decode bits)) : Codec (ι → α) where
  width := index.size * c.width
  encode value j :=
    let pair := finProdFinEquiv.symm j
    c.encode (value (index.get pair.1)) pair.2
  decode bits := some fun i => decode (fun j => bits (finProdFinEquiv (index.find i, j)))
  roundtrip value := by
    apply congrArg some
    funext i
    have he : (fun j : Fin c.width =>
        let pair := finProdFinEquiv.symm (finProdFinEquiv (index.find i, j))
        c.encode (value (index.get pair.1)) pair.2) = c.encode (value i) := by
      funext j
      simp only [Equiv.symm_apply_apply, index.inverse]
    rw [he]
    exact c.total_roundtrip decode h (value i)

@[expose] public def Codec.index {α : Type} (index : Index α) [NeZero index.size] : Codec α :=
  let finite := Codec.finBinary index.size
  { width := finite.width
    encode value := finite.encode (index.find value)
    decode bits := (finite.decode bits).map index.get
    roundtrip value := by
      rw [finite.roundtrip, Option.map_some, index.inverse] }

namespace Reflection

public theorem indexEq {α : Type} (index : Index α) (a b : α) (value : Bool)
    (h : value = true ↔ index.find a = index.find b) : value = true ↔ a = b :=
  h.trans (index.eq_iff_find_eq a b).symm

public theorem functionEq {α : Type} {β : α → Type} (a b : (x : α) → β x) (value : Bool)
    (h : value = true ↔ ∀ x, a x = b x) : value = true ↔ a = b := by
  rw [h]
  exact ⟨fun h => funext h, fun h x => congrFun h x⟩

public theorem forallIndex {α : Type} (index : Index α) (P : α → Prop) (b : Bool)
    (h : b = true ↔ ∀ i : Fin index.size, P (index.get i)) : b = true ↔ ∀ value, P value := by
  rw [h]
  constructor
  · intro hp value
    simpa only [index.inverse] using hp (index.find value)
  · intro hp i
    exact hp (index.get i)

public theorem existsIndex {α : Type} (index : Index α) (P : α → Prop) (b : Bool)
    (h : b = true ↔ ∃ i : Fin index.size, P (index.get i)) : b = true ↔ ∃ value, P value := by
  rw [h]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨index.get i, hp⟩
  · rintro ⟨value, hp⟩
    exact ⟨index.find value, by simpa only [index.inverse] using hp⟩

end Reflection

end Lynth.Finite
