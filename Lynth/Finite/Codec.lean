module

public import Lynth.Finite.Contract
public import Init.Control.Option
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange

/-!
Compositional finite representations. A code is a collection of Boolean
inputs, not a single enumerated label for an entire structured value.
Invalid codes are explicit; every Lean value has a decoding roundtrip.
-/

namespace Lynth.Finite

/-- A finite representation with a constructive completeness certificate.
The decoder may reject bit patterns, including every pattern for empty types. -/
public structure Codec (α : Type) where
  width : Nat
  encode : α → (Fin width → Bool)
  decode : (Fin width → Bool) → Option α
  roundtrip : ∀ value, decode (encode value) = some value

/-- Transport a representation through a computable equivalence. User
constructors can use this rule without changing the representation compiler. -/
@[expose] public def Codec.equiv {α β : Type} (c : Codec α) (e : α ≃ β) : Codec β where
  width := c.width
  encode value := c.encode (e.symm value)
  decode bits := (c.decode bits).map e
  roundtrip value := by simp only [c.roundtrip, Option.map_some, e.apply_symm_apply]

@[expose] public def Codec.bool : Codec Bool where
  width := 1
  encode b := fun _ => b
  decode bits := some (bits 0)
  roundtrip _ := rfl

/-- A finite Boolean function is already a vector of input wires. -/
@[expose] public def Codec.bits (n : Nat) : Codec (Fin n → Bool) where
  width := n
  encode value := value
  decode bits := some bits
  roundtrip _ := rfl

@[expose] public def Codec.unit : Codec Unit where
  width := 0
  encode _ := Fin.elim0
  decode _ := some ()
  roundtrip value := by cases value; rfl

@[expose] public def Codec.empty : Codec Empty where
  width := 0
  encode value := nomatch value
  decode _ := none
  roundtrip value := nomatch value

/-- Product fields occupy disjoint slices. Their representations compose
without enumerating the Cartesian product of their inhabitants. -/
@[expose] public def Codec.prod {α β : Type} (a : Codec α) (b : Codec β) : Codec (α × β) where
  width := a.width + b.width
  encode value := Fin.append (a.encode value.1) (b.encode value.2)
  decode bits := do
    let x ← a.decode (fun i => bits (Fin.castAdd b.width i))
    let y ← b.decode (fun i => bits (Fin.natAdd a.width i))
    pure (x, y)
  roundtrip value := by
    change Option.bind (a.decode (fun i =>
      Fin.append (a.encode value.1) (b.encode value.2) (Fin.castAdd b.width i)))
      (fun x => Option.bind (b.decode (fun i =>
        Fin.append (a.encode value.1) (b.encode value.2) (Fin.natAdd a.width i)))
        (fun y => some (x, y))) = some value
    simp only [Fin.append_left, Fin.append_right, a.roundtrip, b.roundtrip,
      Option.bind_some]

public theorem Codec.prod_decode {α β : Type} (a : Codec α) (b : Codec β)
    (bits : Fin (a.width + b.width) → Bool) :
    (a.prod b).decode bits =
      Option.bind (a.decode (fun i => bits (Fin.castAdd b.width i))) (fun x =>
        Option.bind (b.decode (fun i => bits (Fin.natAdd a.width i))) (fun y => some (x, y))) := rfl

/-- Sum fields retain their own layouts and add a constructor tag. The
inactive payload is ignored, so decoding does not require it to be inhabited. -/
@[expose] public def Codec.sum {α β : Type} (a : Codec α) (b : Codec β) : Codec (α ⊕ β) where
  width := a.width + b.width + 1
  encode value := match value with
    | .inl x => Fin.snoc (Fin.append (a.encode x) (fun _ => false)) false
    | .inr y => Fin.snoc (Fin.append (fun _ => false) (b.encode y)) true
  decode bits :=
    if bits (Fin.last (a.width + b.width)) then
      (b.decode (fun i => bits (Fin.natAdd a.width i).castSucc)).map Sum.inr
    else
      (a.decode (fun i => bits (Fin.castAdd b.width i).castSucc)).map Sum.inl
  roundtrip value := by
    cases value <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true, ↓reduceIte,
        Fin.append_left, Fin.append_right, a.roundtrip, b.roundtrip, Option.map_some]

/-- Refinements retain the data layout and enforce their proof fields at
decoding. This includes dependent bounds once their parameters are supplied. -/
@[expose] public def Codec.subtype {α : Type} (c : Codec α) (p : α → Prop)
    [DecidablePred p] : Codec { value : α // p value } where
  width := c.width
  encode value := c.encode value.val
  decode bits := do
    let value ← c.decode bits
    if h : p value then some ⟨value, h⟩ else none
  roundtrip value := by
    change Option.bind (c.decode (c.encode value.val))
      (fun x => if h : p x then some ⟨x, h⟩ else none) = some value
    simp only [c.roundtrip, Option.bind_some, value.property, ↓reduceDIte]

public theorem Codec.find_eq {α : Type} [DecidableEq α] (xs : List α) (value : α)
    (h : value ∈ xs) : xs.find? (fun x => decide (x = value)) = some value := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at h
  | cons x xs ih =>
    by_cases hx : x = value
    · subst x
      simp only [List.find?_cons, decide_true]
    · have hm : value ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
      simp only [List.find?_cons, hx, decide_false, ih hm]

/-- A finite scalar uses a one-hot slice. `Fin 0` is represented by a
zero-width slice whose decoder always rejects, with no artificial default. -/
@[expose] public def Codec.fin (n : Nat) : Codec (Fin n) where
  width := n
  encode value := fun i => decide (i = value)
  decode bits := (List.finRange n).find? bits
  roundtrip value := Codec.find_eq _ value (List.mem_finRange value)

/-- Widen a field layout with ignored padding, given a proved width bound. -/
@[expose] public def Codec.pad {α : Type} (c : Codec α) (width : Nat)
    (bound : c.width ≤ width) : Codec α where
  width := width
  encode value := fun i => if h : i.val < c.width then c.encode value ⟨i.val, h⟩ else false
  decode bits := c.decode (fun i => bits (i.castLE bound))
  roundtrip value := by
    have he : (fun i : Fin c.width =>
        if h : (i.castLE bound).val < c.width then
          c.encode value ⟨(i.castLE bound).val, h⟩ else false) = c.encode value := by
      funext i
      simp only [Fin.val_castLE, i.isLt, ↓reduceDIte]
    change c.decode _ = some value
    rw [he, c.roundtrip]

/-- Dependent constructor fields share a proved upper bound on payload
width. The first field selects the correct payload decoder and its type. -/
@[expose] public def Codec.sigma {α : Type} {β : α → Type} (a : Codec α)
    (width : Nat) (fields : (x : α) → Codec (β x))
    (bound : ∀ x, (fields x).width ≤ width) : Codec ((x : α) × β x) where
  width := a.width + width
  encode value := Fin.append (a.encode value.1)
    (fun i : Fin width => if h : i.val < (fields value.1).width then
      (fields value.1).encode value.2 ⟨i.val, h⟩ else false)
  decode bits := do
    let x ← a.decode (fun i => bits (Fin.castAdd width i))
    let y ← (fields x).decode (fun i => bits (Fin.natAdd a.width (i.castLE (bound x))))
    pure ⟨x, y⟩
  roundtrip value := by
    change Option.bind (a.decode (fun i => Fin.append (a.encode value.1)
      (fun i : Fin width => if h : i.val < (fields value.1).width then
        (fields value.1).encode value.2 ⟨i.val, h⟩ else false) (Fin.castAdd width i)))
      (fun x => Option.bind ((fields x).decode (fun i =>
        Fin.append (a.encode value.1)
          (fun i : Fin width => if h : i.val < (fields value.1).width then
            (fields value.1).encode value.2 ⟨i.val, h⟩ else false)
          (Fin.natAdd a.width (i.castLE (bound x)))))
        (fun y => some ⟨x, y⟩)) = some value
    simp only [Fin.append_left, a.roundtrip, Option.bind_some, Fin.append_right,
      Fin.val_castLE, Fin.isLt, ↓reduceDIte]
    change Option.bind ((fields value.1).decode ((fields value.1).encode value.2))
      (fun y => some ⟨value.1, y⟩) = some value
    rw [Codec.roundtrip]
    rfl

/-- The inverse of splitting a dependent tuple into its prefix and last field. -/
@[expose] public def tupleEquiv {n : Nat} (α : Fin (n + 1) → Type) :
    ((i : Fin n) → α i.castSucc) × α (Fin.last n) ≃ ((i : Fin (n + 1)) → α i) where
  toFun pair := Fin.snoc pair.1 pair.2
  invFun value := (fun i => value i.castSucc, value (Fin.last n))
  left_inv _ := by simp only [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv value := by
    funext i
    exact Fin.lastCases (by simp only [Fin.snoc_last])
      (fun j => by simp only [Fin.snoc_castSucc]) i

/-- Finite dependent function tables compose their field codecs. Width is
the sum of field widths, rather than the number of whole function values. -/
@[expose] public def Codec.pi : (n : Nat) → (α : Fin n → Type) →
    ((i : Fin n) → Codec (α i)) → Codec ((i : Fin n) → α i)
  | 0, α, _ => Codec.unit.equiv
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ()
        left_inv := fun x => by cases x; rfl
        right_inv := fun f => by funext i; exact Fin.elim0 i }
  | n + 1, α, fields =>
      ((Codec.pi n (fun i => α i.castSucc) (fun i => fields i.castSucc)).prod
        (fields (Fin.last n))).equiv (tupleEquiv α)

end Lynth.Finite
