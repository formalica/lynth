module

public import Lynth

namespace ExportedSolverTest

public def complement (size : Nat) (input : Fin size → Bool) :
    { output : Fin size → Bool // ∀ i, output i = !input i } ⊕'
    (∀ output : Fin size → Bool, ¬∀ i, output i = !input i) := by
  lynth

end ExportedSolverTest
