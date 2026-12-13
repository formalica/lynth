module

public import Lynth.Sat.Solver
import all Lynth.Sat.Gates

/-!
The native checker uses an Array converted from the model list. This shared
compatibility theorem lets generated certificates quote a balanced model
function and avoid rebuilding Array/list lookup proofs for every gate.
Neither the checker nor its native implementation changes.
-/

namespace Lynth.Finite

open Lynth.Sat

public theorem checkSat_ofFn {size : Nat} (cnf : CNF) (values : Fin size → Option Bool) :
    checkSat cnf (List.ofFn values) =
      cnf.all (fun clause => clause.any fun lit =>
        if h : 0 < varOf lit ∧ varOf lit ≤ size then
          match values ⟨varOf lit - 1, by omega⟩ with
          | none => false
          | some b => if 0 < lit then b else !b
        else false) := by
  unfold checkSat
  dsimp only
  apply congrArg (List.all cnf)
  funext clause
  apply congrArg (List.any clause)
  funext lit
  have hs : (List.ofFn values).toArray.size = size := by simp
  by_cases h : 0 < varOf lit ∧ varOf lit ≤ size
  · have hz : varOf lit ≠ 0 := by omega
    have hi : varOf lit - 1 < size := by omega
    have hbeq : (varOf lit == 0) = false := beq_false_of_ne hz
    simp only [hs, Nat.not_le.mpr hi, hbeq, decide_false,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, h, and_self, ↓reduceDIte]
    rw [getElem!_pos _ _ (by simpa only [hs] using hi)]
    simp only [List.getElem_toArray, List.getElem_ofFn]
    rfl
  · have hb : varOf lit = 0 ∨ size ≤ varOf lit - 1 := by omega
    rcases hb with hz | hi
    · simp [hz]
    · simp [hi, h]

end Lynth.Finite
