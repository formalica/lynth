module

public import Lynth.Finite.BVInput
public import Lynth.Arith.Shared.NatWord
public import Mathlib.Logic.Equiv.Fin.Basic

namespace Lynth.Finite

@[expose] public def productIndex {α β : Type} {n m : Nat}
    (a : Fin n ≃ α) (b : Fin m ≃ β) : Fin (n * m) ≃ (α × β) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr a b)

@[expose] public def functionIndex {ι α : Type} {n : Nat}
    (index : Fin n ≃ ι) : (Fin n → α) ≃ (ι → α) where
  toFun value i := value (index.symm i)
  invFun value i := value (index i)
  left_inv value := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv value := by funext i; simp only [Equiv.apply_symm_apply]

public theorem Codec.equiv_total {α β : Type} (c : Codec α) (e : α ≃ β)
    (decode : (Fin c.width → Bool) → α)
    (h : ∀ bits, c.decode bits = some (decode bits)) (bits : Fin c.width → Bool) :
    (c.equiv e).decode bits = some (e (decode bits)) := by
  simp only [Codec.equiv, h, Option.map_some]

public theorem BVInput.pack_roundtrip {n : Nat} (value : BitVec n) :
    pack (fun i : Fin n => value.getLsbD i.val) = value := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, get_pack, dite_eq_left hi]
  exact BitVec.getLsbD_eq_getElem hi

@[expose] public def Codec.bitvec (n : Nat) : Codec (BitVec n) where
  width := n
  encode value i := value.getLsbD i.val
  decode bits := some (BVInput.pack bits)
  roundtrip value := congrArg some (BVInput.pack_roundtrip value)

/-- Binary finite scalars, with a total modulo decoder. The roundtrip
ensures that the extra bit patterns cannot remove any genuine value. -/
@[expose] public def Codec.finBinary (n : Nat) [NeZero n] : Codec (Fin n) where
  width := Lynth.Arith.Shared.NatWord.finWidth n
  encode value i :=
    (BitVec.ofNat (Lynth.Arith.Shared.NatWord.finWidth n) value.val).getLsbD i.val
  decode bits := some ⟨(BVInput.pack bits).toNat % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  roundtrip value := by
    apply congrArg some
    apply Fin.ext
    change (BVInput.pack (fun i : Fin (Lynth.Arith.Shared.NatWord.finWidth n) =>
      (BitVec.ofNat (Lynth.Arith.Shared.NatWord.finWidth n) value.val).getLsbD i.val)).toNat % n = value.val
    rw [BVInput.pack_roundtrip (BitVec.ofNat (Lynth.Arith.Shared.NatWord.finWidth n) value.val)]
    change (Lynth.Arith.Shared.NatWord.ofFin value).value % n = value.val
    rw [Lynth.Arith.Shared.NatWord.value_ofFin, Nat.mod_eq_of_lt value.isLt]

public theorem Codec.total_roundtrip {α : Type} (c : Codec α)
    (decode : (Fin c.width → Bool) → α)
    (h : ∀ bits, c.decode bits = some (decode bits)) (value : α) :
    decode (c.encode value) = value :=
  Option.some.inj ((h (c.encode value)).symm.trans (c.roundtrip value))

/-- Tabulation allocates a slice per argument, including empty index types
and zero-width fields. It does not enumerate complete functions. -/
@[expose] public def Codec.tabulate {α : Type} (n : Nat) (c : Codec α)
    (decode : (Fin c.width → Bool) → α)
    (h : ∀ bits, c.decode bits = some (decode bits)) : Codec (Fin n → α) where
  width := n * c.width
  encode value j :=
    let indices := finProdFinEquiv.symm j
    c.encode (value indices.1) indices.2
  decode bits := some fun i => decode (fun j => bits (finProdFinEquiv (i, j)))
  roundtrip value := by
    apply congrArg some
    funext i
    have he : (fun j : Fin c.width =>
        let indices := finProdFinEquiv.symm (finProdFinEquiv (i, j))
        c.encode (value indices.1) indices.2) = c.encode (value i) := by
      funext j
      simp only [Equiv.symm_apply_apply]
    rw [he]
    exact c.total_roundtrip decode h (value i)

public theorem Codec.prod_total {α β : Type} (a : Codec α) (b : Codec β)
    (da : (Fin a.width → Bool) → α) (db : (Fin b.width → Bool) → β)
    (ha : ∀ bits, a.decode bits = some (da bits))
    (hb : ∀ bits, b.decode bits = some (db bits)) (bits : Fin (a.width + b.width) → Bool) :
    (a.prod b).decode bits = some
      (da (fun i => bits (Fin.castAdd b.width i)), db (fun i => bits (Fin.natAdd a.width i))) := by
  rw [Codec.prod_decode, ha, hb]
  rfl

@[expose] public def decodeSum {α β : Type} {wa wb : Nat}
    (left : (Fin wa → Bool) → α) (right : (Fin wb → Bool) → β)
    (bits : Fin (wa + wb + 1) → Bool) : α ⊕ β :=
  if bits (Fin.last (wa + wb)) then
    .inr (right (fun i => bits (Fin.natAdd wa i).castSucc))
  else .inl (left (fun i => bits (Fin.castAdd wb i).castSucc))

public theorem Codec.sum_total {α β : Type} (a : Codec α) (b : Codec β)
    (da : (Fin a.width → Bool) → α) (db : (Fin b.width → Bool) → β)
    (ha : ∀ bits, a.decode bits = some (da bits))
    (hb : ∀ bits, b.decode bits = some (db bits)) (bits : Fin (a.width + b.width + 1) → Bool) :
    (a.sum b).decode bits = some (decodeSum da db bits) := by
  simp only [Codec.sum, decodeSum]
  split <;> simp only [ha, hb, Option.map_some]

@[expose] public def Codec.piEmpty (family : Fin 0 → Type) : Codec ((i : Fin 0) → family i) where
  width := 0
  encode _ := Fin.elim0
  decode _ := some fun i => Fin.elim0 i
  roundtrip value := by
    apply congrArg some
    funext i
    exact Fin.elim0 i

@[expose] public def optionSum {α : Type} : (Unit ⊕ α) ≃ Option α where
  toFun value := match value with
    | .inl _ => none
    | .inr a => some a
  invFun value := match value with
    | none => .inl ()
    | some a => .inr a
  left_inv value := by cases value with | inl a => cases a; rfl | inr a => rfl
  right_inv value := by cases value <;> rfl

end Lynth.Finite
