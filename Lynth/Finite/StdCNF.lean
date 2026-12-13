module

public import Std.Sat.AIG.CNF
public import Lynth.Finite.Codec
public import Lynth.Finite.Circuit
import all Std.Sat.AIG.CNF
import all Lynth.Finite.Circuit
import all Lynth.Sat.Gates
import all Lynth.Sat.Proof.NormalizeSound

/-! Connect Std's verified AIG/Tseitin implementation to Lynth's existing
verified SAT solver. Neither computational checker is changed. -/

namespace Lynth.Finite.StdCNF

open Lynth.Sat
open Lynth.Sat.Gates
open Std.Sat.AIG

@[expose] public def encode (f : Std.Sat.CNF Nat) : CNF :=
  f.clauses.toList.map fun clause => clause.map fun (i, sign) => wireLit i sign

public theorem sound (f : Std.Sat.CNF Nat) (m : Assignment)
    (h : checkSat (encode f) m = true) : f.eval (readWire m) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have hc : (f.clauses[i].map fun (j, sign) => wireLit j sign) ∈ encode f :=
    List.mem_map.mpr ⟨f.clauses[i], by simp, rfl⟩
  have hs := checkSat_mem m _ _ hc h
  obtain ⟨lit, hlit, ht⟩ := atLeastOne_correct m _ hs
  obtain ⟨⟨j, sign⟩, hj, rfl⟩ := List.mem_map.mp hlit
  apply List.any_eq_true.mpr
  exact ⟨(j, sign), hj, by simp [read_of_literal m j sign ht]⟩

private theorem variable_bound (f : Std.Sat.CNF Nat) (cl : Std.Sat.CNF.Clause Nat)
    (hc : cl ∈ f.clauses) (j : Nat) (sign : Bool) (hj : (j, sign) ∈ cl) :
    j < numVars (encode f) := by
  have hc' : (cl.map fun (i, sign) => wireLit i sign) ∈ encode f :=
    List.mem_map.mpr ⟨cl, by simpa using hc, rfl⟩
  have hj' : wireLit j sign ∈ cl.map (fun (i, sign) => wireLit i sign) :=
    List.mem_map.mpr ⟨(j, sign), hj, rfl⟩
  have hb := Proof.varOf_le_numVars hc' hj'
  have he : varOf (wireLit j sign) = j + 1 := by
    cases sign <;> simp only [wireLit, Bool.false_eq_true, ↓reduceIte, varOf,
      Int.natAbs_neg, Int.ofNat_eq_natCast, Int.natAbs_natCast]
  rw [he] at hb
  omega

public theorem complete (f : Std.Sat.CNF Nat) (assign : Nat → Bool)
    (h : f.eval assign = true) : ∃ m, checkSat (encode f) m = true := by
  let values : Fin (numVars (encode f)) → Bool := fun i => assign i.val
  refine ⟨modelOfBits values, ?_⟩
  apply checkSat_of_all_single
  intro clause hc
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
  have hcl' : cl ∈ f.clauses := by simpa using hcl
  obtain ⟨idx, hidx, he⟩ := Array.mem_iff_getElem.mp hcl'
  have hs := Array.all_eq_true.mp h idx hidx
  rw [he] at hs
  obtain ⟨⟨j, sign⟩, hj, ht⟩ := List.any_eq_true.mp hs
  have hb := variable_bound f cl hcl' j sign hj
  have hl := lookup_model values ⟨j, hb⟩
  have hv := eval_wire (modelOfBits values) j sign (assign j) hl
  apply atLeastOne_of_true _ _ (wireLit j sign)
    (List.mem_map.mpr ⟨(j, sign), hj, rfl⟩)
  simpa only [ht] using hv

public theorem aig_sound (entry : Entrypoint Nat) (m : Assignment)
    (h : checkSat (encode (toCNF entry)) m = true) :
    ⟦entry, fun j => readWire m (j + entry.aig.decls.size)⟧ = true := by
  have hs := sound (toCNF entry) m h
  by_cases he : ⟦entry, fun j => readWire m (j + entry.aig.decls.size)⟧ = true
  · exact he
  · have hf : ⟦entry.aig, entry.ref, toCNF.projectLeftAssign entry.aig (readWire m)⟧ = false := by
      have hp : toCNF.projectLeftAssign entry.aig (readWire m) =
          fun j => readWire m (j + entry.aig.decls.size) := by
        funext j
        exact toCNF.projectLeftAssign_property
      rw [hp]
      exact Bool.eq_false_iff.mpr he
    have hc := toCNF.denote_as_go hf
    change (toCNF entry).eval (readWire m) = false at hc
    rw [hs] at hc
    contradiction

public theorem aig_complete (entry : Entrypoint Nat) (assign : Nat → Bool)
    (h : ⟦entry, assign⟧ = true) :
    ∃ m, checkSat (encode (toCNF entry)) m = true := by
  apply complete (toCNF entry) (toCNF.cnfSatAssignment entry.aig assign)
  have hs := toCNF.go_sat entry.aig entry.ref.gate entry.ref.hgate assign
    (toCNF.State.empty entry.aig)
  change (toCNF.go entry.aig entry.ref.gate entry.ref.hgate
    (toCNF.State.empty entry.aig)).val.cnf.eval _ = true at hs
  simp only [Std.Sat.AIG.toCNF, Std.Sat.CNF.eval_add, hs, Bool.and_true]
  simp only [Std.Sat.CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
  change (toCNF.cnfSatAssignment entry.aig assign entry.ref.gate == !entry.ref.invert) = true
  rw [toCNF.satAssignment_inr (h := entry.ref.hgate)]
  cases hi : entry.ref.invert <;> simpa [denote, hi] using h

end Lynth.Finite.StdCNF

namespace Lynth.Finite

open Std.Sat.AIG

/-- AIG reflection uses arbitrary total atom assignments. This lets a
decoder read the represented inputs without an unproved atom-support or
bitvector-assignment reconstruction assumption. -/
public structure ReifiedAIG (α : Type) (P : α → Prop) where
  codec : Codec α
  entry : Entrypoint Nat
  correct : ∀ assign, ⟦entry, assign⟧ = true ↔
    ∃ value, codec.decode (fun j => assign j.val) = some value ∧ P value

@[expose] public def ReifiedAIG.compiled {I : Type} {O : I → Type}
    {P : (i : I) → O i → Prop} (r : (i : I) → ReifiedAIG (O i) (P i)) : Compiled I O P where
  encode i := StdCNF.encode (toCNF (r i).entry)
  decode i m h := by
    let reified := r i
    let offset := reified.entry.aig.decls.size
    let assign := fun j => readWire m (j + offset)
    have hc := StdCNF.aig_sound reified.entry m h
    have hs : (reified.codec.decode (fun j => assign j.val)).isSome := by
      obtain ⟨value, hdecode, _⟩ := (reified.correct assign).mp hc
      rw [hdecode]
      rfl
    refine ⟨(reified.codec.decode (fun j => assign j.val)).get hs, ?_⟩
    obtain ⟨value, hdecode, hp⟩ := (reified.correct assign).mp hc
    simpa only [hdecode, Option.get_some] using hp
  complete i value hp := by
    let bits := (r i).codec.encode value
    let assign := fun j => if h : j < (r i).codec.width then bits ⟨j, h⟩ else false
    have he : (fun j : Fin (r i).codec.width => assign j.val) = bits := by
      funext j
      exact dite_eq_left j.isLt
    have ht : ⟦(r i).entry, assign⟧ = true :=
      ((r i).correct assign).mpr ⟨value, by rw [he]; exact (r i).codec.roundtrip value, hp⟩
    exact StdCNF.aig_complete (r i).entry assign ht

end Lynth.Finite
