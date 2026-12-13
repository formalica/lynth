module

public import Lynth.Finite.Index
public import Mathlib.Algebra.BigOperators.Fin

/-! A complete finite function support is needed when the function itself is
an opaque table argument. Synthesized functions continue to use field codecs.
The source ordinal is a list sum so existing compositional lowering applies. -/

namespace Lynth.Finite

@[expose] public def functionOrdinal {size bound : Nat} (rows : Fin size → Fin bound) : Nat :=
  (List.ofFn fun i => (rows i).val * bound ^ i.val).sum

private theorem functionOrdinal_eq {size bound : Nat} (rows : Fin size → Fin bound) :
    functionOrdinal rows = (finFunctionFinEquiv rows).val := by
  simp only [functionOrdinal, Fin.sum_ofFn, finFunctionFinEquiv_apply]

@[expose] public def Index.function (input : Index ι) (output : Index α) : Index (ι → α) where
  size := output.size ^ input.size
  get code argument := output.get (finFunctionFinEquiv.symm code (input.find argument))
  find value :=
    ⟨functionOrdinal (fun i => output.find (value (input.get i))), by
      rw [functionOrdinal_eq]
      exact (finFunctionFinEquiv _).isLt⟩
  inverse value := by
    funext argument
    have code (proof : functionOrdinal (fun i => output.find (value (input.get i))) <
        output.size ^ input.size) :
        (⟨functionOrdinal (fun i => output.find (value (input.get i))), proof⟩ :
        Fin (output.size ^ input.size)) =
        finFunctionFinEquiv (fun i => output.find (value (input.get i))) :=
      Fin.ext (functionOrdinal_eq _)
    change output.get (finFunctionFinEquiv.symm _ (input.find argument)) = value argument
    rw [code, Equiv.symm_apply_apply, output.inverse, input.inverse]

end Lynth.Finite
