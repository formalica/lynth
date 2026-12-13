module

public import Lynth.Finite.Codec
public import Lynth.Finite.Circuit

/-!
Assembling a typed representation and a reflected circuit into an executable
certified solver. The same assembly handles closed instances, parameterized
relations, dependent outputs, refinements, and empty output types.
-/

namespace Lynth.Finite

open Lynth.Sat

/-- A circuit together with its semantic connection to the original Lean
predicate. This is the obligation discharged compositionally by a frontend. -/
public structure Reified (α : Type) (P : α → Prop) where
  codec : Codec α
  size : Nat
  circuit : Circuit codec.width size
  output : Fin size
  correct : ∀ bits, circuit.eval bits output = true ↔
    ∃ value, codec.decode bits = some value ∧ P value

/-- Assemble reflection when every bit pattern decodes to a value. The
frontend only supplies a denotation bridge; representation plumbing is shared. -/
@[expose] public def Reified.ofTotal {α : Type} {P : α → Prop}
    (codec : Codec α) (decode : (Fin codec.width → Bool) → α)
    (hdecode : ∀ bits, codec.decode bits = some (decode bits))
    (size : Nat) (circuit : Circuit codec.width size) (output : Fin size)
    (correct : ∀ bits, circuit.eval bits output = true ↔ P (decode bits)) : Reified α P where
  codec := codec
  size := size
  circuit := circuit
  output := output
  correct bits := by
    rw [correct bits, hdecode bits]
    constructor
    · intro h
      exact ⟨decode bits, rfl, h⟩
    · rintro ⟨value, he, h⟩
      cases Option.some.inj he
      exact h

/-- Every runtime input can determine a different representation, circuit
size, and result type. No global output inhabitant or fixed-size board is needed. -/
@[expose] public def Reified.compiled {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (r : (i : I) → Reified (O i) (P i)) : Compiled I O P where
  encode i := (r i).circuit.assertCNF (r i).output
  decode i m h := by
    let bits : Fin (r i).codec.width → Bool := fun j => readWire m j.val
    have hc := (r i).circuit.assert_sound (r i).output m h
    have hs : ((r i).codec.decode bits).isSome := by
      obtain ⟨value, hdecode, _⟩ := ((r i).correct bits).mp hc
      rw [hdecode]
      rfl
    refine ⟨((r i).codec.decode bits).get hs, ?_⟩
    obtain ⟨value, hdecode, hvalid⟩ := ((r i).correct bits).mp hc
    simpa only [hdecode, Option.get_some] using hvalid
  complete i value hvalid := by
    let bits := (r i).codec.encode value
    have htrue : (r i).circuit.eval bits (r i).output = true :=
      ((r i).correct bits).mpr ⟨value, (r i).codec.roundtrip value, hvalid⟩
    exact ⟨modelOfBits ((r i).circuit.eval bits),
      (r i).circuit.assert_complete (r i).output bits htrue⟩

/-- A circuit on raw Boolean inputs needs no additional representation
proof: its semantics itself is the reflected predicate. -/
@[expose] public def Circuit.reified {inputs size : Nat} (c : Circuit inputs size)
    (output : Fin size) : Reified (Fin inputs → Bool) (fun bits => c.eval bits output = true) where
  codec := Codec.bits inputs
  size := size
  circuit := c
  output := output
  correct bits := by
    change c.eval bits output = true ↔ ∃ value, some bits = some value ∧ c.eval value output = true
    constructor
    · intro h
      exact ⟨bits, rfl, h⟩
    · rintro ⟨value, hvalue, h⟩
      cases Option.some.inj hvalue
      exact h

end Lynth.Finite
