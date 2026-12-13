module

import Lynth
public meta import Lean.Util.CollectAxioms

/-! Consumer checks for the checked CNF traversal and transport interface. -/

namespace CNFInterfaceTest

open Std.Sat Std.Sat.AIG Lynth.Finite.CNFReduction

private def emptyGraph : AIG Nat := AIG.empty
private def zero : Fin emptyGraph.decls.size := ⟨0, by decide⟩
private theorem zero_false : emptyGraph.decls[zero.val] = .false := rfl

-- Closed CNFs must be provable through the ordinary facade, including the
-- asserted output polarity. The traversal's private state is inaccessible.
private theorem falseCNF :
    (toCNF ⟨emptyGraph, emptyGraph.mkConstCached false⟩).clauses.toList =
      [[(0, false)], [(0, true)]] := by
  rw [toCNF_eq, go_eq]
  simp only [state_empty_marked, Bool.false_eq_true, ↓reduceIte]
  change (((State.empty emptyGraph).addFalse zero zero_false).cnf.add
    [(0, true)]).clauses.toList = _
  rw [state_addFalse_cnf, state_empty_cnf]
  rfl

private theorem trueCNF :
    (toCNF ⟨emptyGraph, emptyGraph.mkConstCached true⟩).clauses.toList =
      [[(0, false)], [(0, false)]] := by
  rw [toCNF_eq, go_eq]
  simp only [state_empty_marked, Bool.false_eq_true, ↓reduceIte]
  change (((State.empty emptyGraph).addFalse zero zero_false).cnf.add
    [(0, false)]).clauses.toList = _
  rw [state_addFalse_cnf, state_empty_cnf]
  rfl

private def atomEntry : Entrypoint Nat := emptyGraph.mkAtom 3
private def atomNode : Fin atomEntry.aig.decls.size := ⟨1, by decide⟩
private theorem atom_decl : atomEntry.aig.decls[atomNode.val] = .atom 3 := rfl

-- The external atom index includes the graph-size offset; it is distinct
-- from the declaration index used by the Tseitin clauses.
private theorem atomCNF : (toCNF atomEntry).clauses.toList =
    [[(1, true), (5, false)], [(1, false), (5, true)], [(1, true)]] := by
  rw [toCNF_eq, go_eq]
  simp only [state_empty_marked, Bool.false_eq_true, ↓reduceIte]
  change (((State.empty atomEntry.aig).addAtom atomNode atom_decl).cnf.add
    [(1, true)]).clauses.toList = _
  rw [state_addAtom_cnf, state_empty_cnf]
  rfl

private abbrev sharedAtom : Entrypoint Nat := (AIG.empty : AIG Nat).mkAtom 3
private abbrev sharedEntry : Entrypoint Nat :=
  sharedAtom.aig.mkGate ⟨sharedAtom.ref, sharedAtom.ref⟩
private abbrev sharedGraph : AIG Nat := sharedEntry.aig
private abbrev sharedPin : Fanin := Fanin.mk 1 false
private abbrev sharedLeaf : Fin sharedGraph.decls.size := ⟨sharedPin.gate, by decide⟩
private abbrev sharedRoot : Fin sharedGraph.decls.size :=
  ⟨sharedEntry.ref.gate, sharedEntry.ref.hgate⟩
private theorem sharedLeafDecl : sharedGraph.decls[sharedLeaf.val] = .atom 3 := rfl
private theorem sharedRootDecl :
    sharedGraph.decls[sharedRoot.val] = .gate sharedPin sharedPin := rfl

private theorem sharedGateCNF : (toCNF sharedEntry).clauses.toList =
    [[(1, true), (6, false)], [(1, false), (6, true)],
      [(2, false), (1, true)], [(2, false), (1, true)],
      [(2, true), (1, false), (1, false)], [(2, true)]] := by
  let initial := State.empty sharedGraph
  let afterLeaf := initial.addAtom sharedLeaf sharedLeafDecl
  have first : go sharedGraph sharedLeaf initial = afterLeaf :=
    go_atom sharedGraph sharedLeaf initial 3
      (state_empty_marked sharedGraph sharedLeaf) sharedLeafDecl
  have marked : afterLeaf.marked sharedLeaf = true := by
    dsimp only [afterLeaf]
    rw [state_addAtom_marked]
    simp only [↓reduceIte]
  have second : go sharedGraph sharedLeaf afterLeaf = afterLeaf :=
    go_of_marked sharedGraph sharedLeaf afterLeaf marked
  let finished := afterLeaf.addGate sharedRoot sharedRootDecl marked marked
  have finalStep : go sharedGraph sharedRoot initial = finished := by
    rw [go_gate sharedGraph sharedRoot initial sharedPin sharedPin
      (state_empty_marked sharedGraph sharedRoot) sharedRootDecl]
    dsimp only
    simp only [first, second]
    rfl
  rw [toCNF_eq]
  change ((go sharedGraph sharedRoot initial).cnf.add [(2, true)]).clauses.toList = _
  rw [finalStep]
  dsimp only [finished, afterLeaf]
  rw [state_addGate_cnf, state_addAtom_cnf, state_empty_cnf]
  rfl

private theorem vectorObservation (n m : Nat) (values : Vector Nat n) (same : n = m) :
    (Eq.rec (motive := fun width _ => Vector Nat width) values same).toList.headD 0 =
      values.toList.headD 0 := by
  exact Lynth.Finite.Reduction.observe_transport Nat n m
    (fun width _ => Vector Nat width) Nat
    (fun _ _ values => values.toList.headD 0) values same

private theorem transportedFunction (n m : Nat) (values : Vector Nat n) (same : n = m) :
    (Eq.rec (motive := fun width _ => Vector Nat width → Nat)
      (fun values => values.toList.headD 0) same)
      (Eq.rec (motive := fun width _ => Vector Nat width) values same) =
      values.toList.headD 0 := by
  have applied := Lynth.Finite.Reduction.apply_transport Nat n m
    (fun width _ => Vector Nat width) Nat (fun values => values.toList.headD 0) same
    (Eq.rec (motive := fun width _ => Vector Nat width) values same)
  simpa only [Lynth.Finite.Reduction.back_forward] using applied

private theorem constantBit (width : Nat) (graph : AIG Nat) (value : BitVec width)
    (index : Nat) (valid : index < width) :
    (Std.Tactic.BVDecide.BVExpr.bitblast.blastConst graph value).get index valid =
      graph.mkConstCached (value.getLsbD index) := by
  exact Lynth.Finite.BitblastReduction.constant_get graph value index valid

private theorem arbitraryNode (graph : AIG Nat) (node : Fin graph.decls.size)
    (value : Decl Nat) (found : declarationAt graph node.val = some value) :
    declaration graph node = value := by
  exact declaration_of_lookup graph node value found

private theorem boundedArrayRead {α : Type} (values : Array α) (index : Nat)
    (valid : index < values.size) (value : α) (found : values[index]? = some value) :
    values[index] = value := by
  exact Lynth.Finite.Reduction.array_get_of_lookup values index valid value found

private theorem pushedBit (width : Nat) (graph : AIG Nat) (values : AIG.RefVec graph width)
    (last : AIG.Ref graph) (index : Nat) (valid : index < width + 1) :
    (values.push last).get index valid =
      if before : index < width then values.get index before else last := by
  exact Lynth.Finite.BitblastReduction.push_get values last index valid

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "CNF proofs must use the ordinary facade"
  for name in [``falseCNF, ``trueCNF, ``atomCNF, ``sharedGateCNF,
      ``vectorObservation, ``transportedFunction, ``constantBit, ``arbitraryNode,
      ``boundedArrayRead, ``pushedBit] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected CNF proof axiom {axiomName}"

end CNFInterfaceTest
