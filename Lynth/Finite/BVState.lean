module

public import Lynth.Finite.BVScalar
public import Lynth.Finite.WordCodec

/-! Finite accumulator states reuse their compositional codecs. A state word
denotes a decoded value; compiling its encoder preserves that value exactly. -/

namespace Lynth.Finite

open Std.Tactic.BVDecide

@[expose] public def Codec.observeWord {α : Type} (codec : Codec α)
    (decode : (Fin codec.width → Bool) → α) (assign : BVExpr.Assignment)
    (word : BVExpr codec.width) : α :=
  decode (fun i => (word.eval assign).getLsbD i.val)

public theorem Codec.observe_encode {α : Type} (codec : Codec α)
    (decode : (Fin codec.width → Bool) → α)
    (total : ∀ bits, codec.decode bits = some (decode bits))
    (assign : BVExpr.Assignment) (rows : Fin codec.width → BVExpr 1) (value : α)
    (h : ∀ i, (rows i).eval assign = BitVec.ofBool (codec.encode value i)) :
    codec.observeWord decode assign (BVWord.assemble codec.width rows) = value := by
  rw [Codec.observeWord, BVWord.assemble_correct assign rows (codec.encode value) h]
  have he : (fun i : Fin codec.width =>
      (BVInput.pack (codec.encode value)).getLsbD i.val) = codec.encode value := by
    funext i
    simp only [BVInput.get_pack, dite_eq_left i.isLt]
  rw [he]
  exact codec.total_roundtrip decode total value

end Lynth.Finite
