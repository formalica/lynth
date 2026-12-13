module

public import Std.Sat.AIG.CNF
public import Std.Sat.AIG.CachedGates
public import Std.Sat.AIG.Relabel
import all Std.Sat.AIG.CNF
import Lean
meta import Lean.Meta.Eqns
import Init.Omega

/-! A proof interface for the existing Tseitin compiler. Its private state
stays behind public wrappers; only checked reduction equations are exported.
No computational checker or native implementation is replaced. -/

namespace Lynth.Finite.CNFReduction

open Std.Sat Std.Sat.AIG

public theorem const_gate {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (value : Bool) : (aig.mkConstCached value).gate = 0 := rfl

public theorem const_invert {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (value : Bool) : (aig.mkConstCached value).invert = value := rfl

public theorem cast_invert {α : Type} [DecidableEq α] [Hashable α]
    {first second : AIG α} (ref : Ref first) (bound : first.decls.size ≤ second.decls.size) :
    (ref.cast bound).invert = ref.invert := rfl

public theorem not_aig {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) : (aig.mkNotCached ref).aig = aig := rfl

public theorem not_gate {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) : (aig.mkNotCached ref).ref.gate = ref.gate := rfl

public theorem not_invert {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) :
    (aig.mkNotCached ref).ref.invert = (true ^^ ref.invert) := rfl

public theorem relabel_decls {α β : Type} [DecidableEq α] [Hashable α]
    [DecidableEq β] [Hashable β] (aig : AIG α) (function : α → β) :
    (aig.relabel function).decls = aig.decls.map (Decl.relabel function) := rfl

public theorem relabel_cache_lookup {α β : Type} [DecidableEq α] [Hashable α]
    [DecidableEq β] [Hashable β] (aig : AIG α) (function : α → β) (key : Decl β) :
    (aig.relabel function).cache.val[key]? = none := by
  simp only [AIG.relabel, AIG.Cache.empty, Std.HashMap.getElem?_emptyWithCapacity,
    Std.HashMap.getElem?_empty]

public theorem relabel_gate {α β : Type} [DecidableEq α] [Hashable α]
    [DecidableEq β] [Hashable β] (entry : Entrypoint α) (function : α → β) :
    (entry.relabel function).ref.gate = entry.ref.gate := rfl

public theorem relabel_invert {α β : Type} [DecidableEq α] [Hashable α]
    [DecidableEq β] [Hashable β] (entry : Entrypoint α) (function : α → β) :
    (entry.relabel function).ref.invert = entry.ref.invert := rfl

@[expose] public def referenceDeclaration {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) : Decl α := aig.decls[ref.gate]'ref.hgate

public theorem getConstant_zero {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) (zero : ref.gate = 0) :
    aig.getConstant ref = some ref.invert := by
  rcases ref with ⟨gate, invert, bound⟩
  dsimp only at zero
  subst gate
  simp only [AIG.getConstant, aig.hconst]

public theorem getConstant_false {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) (decl : aig.decls[ref.gate]'ref.hgate = .false) :
    aig.getConstant ref = some ref.invert := by
  rcases ref with ⟨gate, invert, bound⟩
  simp only [AIG.getConstant, decl]

public theorem getConstant_atom {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) (atom : α)
    (decl : aig.decls[ref.gate]'ref.hgate = .atom atom) :
    aig.getConstant ref = none := by
  rcases ref with ⟨gate, invert, bound⟩
  simp only [AIG.getConstant, decl]

public theorem getConstant_gate {α : Type} [DecidableEq α] [Hashable α]
    (aig : AIG α) (ref : Ref aig) (left right : Fanin)
    (decl : aig.decls[ref.gate]'ref.hgate = .gate left right) : aig.getConstant ref = none := by
  rcases ref with ⟨gate, invert, bound⟩
  simp only [AIG.getConstant, decl]

public structure State (aig : AIG Nat) where
  private mk ::
    private raw : Std.Sat.AIG.toCNF.State aig

variable {aig : AIG Nat}

@[expose] public def declaration (aig : AIG Nat) (node : Fin aig.decls.size) : Decl Nat :=
  aig.decls[node.val]

@[expose] public def declarationAt (aig : AIG Nat) (index : Nat) : Option (Decl Nat) :=
  aig.decls[index]?

public theorem declaration_of_lookup (aig : AIG Nat) (node : Fin aig.decls.size)
    (value : Decl Nat) (found : declarationAt aig node.val = some value) :
    declaration aig node = value := by
  simpa only [declaration, declarationAt, Array.getElem?_eq_getElem node.isLt, Option.some.injEq]
    using found

public theorem declaration_zero (aig : AIG Nat) (node : Fin aig.decls.size)
    (zero : node.val = 0) : declaration aig node = .false := by
  unfold declaration
  simpa only [zero] using aig.hconst

public def State.empty (aig : AIG Nat) : State aig := ⟨Std.Sat.AIG.toCNF.State.empty aig⟩

public def State.cnf (state : State aig) : CNF Nat := Std.Sat.AIG.toCNF.State.cnf state.raw

public def State.marked (state : State aig) (node : Fin aig.decls.size) : Bool :=
  state.raw.cache.marks[node.val]'(by have := state.raw.cache.hmarks; omega)

public def go (aig : AIG Nat) (node : Fin aig.decls.size) (state : State aig) : State aig :=
  ⟨(Std.Sat.AIG.toCNF.go aig node.val node.isLt state.raw).val⟩

public def State.addFalse (state : State aig) (node : Fin aig.decls.size)
    (decl : aig.decls[node.val] = .false) : State aig :=
  ⟨(Std.Sat.AIG.toCNF.State.addFalse state.raw node.val node.isLt decl).val⟩

public def State.addAtom (state : State aig) (node : Fin aig.decls.size) {atom : Nat}
    (decl : aig.decls[node.val] = .atom atom) : State aig :=
  ⟨(Std.Sat.AIG.toCNF.State.addAtom state.raw node.val node.isLt decl).val⟩

public def State.addGate (state : State aig) (node : Fin aig.decls.size)
    {left right : Fanin} (decl : aig.decls[node.val] = .gate left right)
    (hl : state.marked ⟨left.gate, by have := aig.hdag node.isLt decl; omega⟩ = true)
    (hr : state.marked ⟨right.gate, by have := aig.hdag node.isLt decl; omega⟩ = true) : State aig :=
  ⟨(Std.Sat.AIG.toCNF.State.addGate state.raw node.val node.isLt decl hl hr).val⟩

public theorem toCNF_eq (entry : Entrypoint Nat) :
    toCNF entry =
      (go entry.aig ⟨entry.ref.gate, entry.ref.hgate⟩ (State.empty entry.aig)).cnf.add
        [(entry.ref.gate, !entry.ref.invert)] := by
  rfl

public theorem go_marked (aig : AIG Nat) (node : Fin aig.decls.size) (state : State aig) :
    (go aig node state).marked node = true := by
  exact Std.Sat.AIG.toCNF.go_marks

public theorem go_preserves (aig : AIG Nat) (node other : Fin aig.decls.size)
    (state : State aig) (marked : state.marked other = true) :
    (go aig node state).marked other = true := by
  exact (Std.Sat.AIG.toCNF.go aig node.val node.isLt state.raw).property.extension
    other.val (by have := state.raw.cache.hmarks; omega) marked

public theorem state_empty_cnf (aig : AIG Nat) : (State.empty aig).cnf = .empty := by
  rfl

public theorem state_empty_marked (aig : AIG Nat) (node : Fin aig.decls.size) :
    (State.empty aig).marked node = false := by
  simp [State.marked, State.empty, Std.Sat.AIG.toCNF.State.empty,
    Std.Sat.AIG.toCNF.Cache.init]

public theorem state_addFalse_cnf (state : State aig) (node : Fin aig.decls.size)
    (decl : aig.decls[node.val] = .false) :
    (state.addFalse node decl).cnf = state.cnf ++ (CNF.empty.add [(node.val, false)]) := by
  rfl

public theorem state_addAtom_cnf (state : State aig) (node : Fin aig.decls.size) {atom : Nat}
    (decl : aig.decls[node.val] = .atom atom) :
    (state.addAtom node decl).cnf = state.cnf ++
      ((CNF.empty.add [(node.val, true), (atom + aig.decls.size, false)]).add
        [(node.val, false), (atom + aig.decls.size, true)]) := by
  rfl

public theorem state_addGate_cnf (state : State aig) (node : Fin aig.decls.size)
    {left right : Fanin} (decl : aig.decls[node.val] = .gate left right)
    (hl : state.marked ⟨left.gate, by have := aig.hdag node.isLt decl; omega⟩ = true)
    (hr : state.marked ⟨right.gate, by have := aig.hdag node.isLt decl; omega⟩ = true) :
    (state.addGate node decl hl hr).cnf = state.cnf ++
      (((CNF.empty.add [(node.val, false), (left.gate, !left.invert)]).add
        [(node.val, false), (right.gate, !right.invert)]).add
        [(node.val, true), (left.gate, left.invert), (right.gate, right.invert)]) := by
  rfl

public theorem state_addFalse_marked (state : State aig) (node other : Fin aig.decls.size)
    (decl : aig.decls[node.val] = .false) :
    (state.addFalse node decl).marked other =
      if other = node then true else state.marked other := by
  simp [State.marked, State.addFalse, Std.Sat.AIG.toCNF.State.addFalse,
    Std.Sat.AIG.toCNF.Cache.addFalse, Array.getElem_set, Fin.ext_iff, eq_comm]

public theorem state_addAtom_marked (state : State aig) (node other : Fin aig.decls.size)
    {atom : Nat} (decl : aig.decls[node.val] = .atom atom) :
    (state.addAtom node decl).marked other =
      if other = node then true else state.marked other := by
  simp [State.marked, State.addAtom, Std.Sat.AIG.toCNF.State.addAtom,
    Std.Sat.AIG.toCNF.Cache.addAtom, Array.getElem_set, Fin.ext_iff, eq_comm]

public theorem state_addGate_marked (state : State aig) (node other : Fin aig.decls.size)
    {left right : Fanin} (decl : aig.decls[node.val] = .gate left right)
    (hl : state.marked ⟨left.gate, by have := aig.hdag node.isLt decl; omega⟩ = true)
    (hr : state.marked ⟨right.gate, by have := aig.hdag node.isLt decl; omega⟩ = true) :
    (state.addGate node decl hl hr).marked other =
      if other = node then true else state.marked other := by
  simp [State.marked, State.addGate, Std.Sat.AIG.toCNF.State.addGate,
    Std.Sat.AIG.toCNF.Cache.addGate, Array.getElem_set, Fin.ext_iff, eq_comm]

run_meta do
  discard <| Lean.Meta.getEqnsFor? ``Std.Sat.AIG.toCNF.go

public theorem go_eq (aig : AIG Nat) (node : Fin aig.decls.size) (state : State aig) :
    go aig node state =
      if state.marked node then state else
        match decl : aig.decls[node.val] with
        | .false => state.addFalse node decl
        | .atom atom => state.addAtom node decl
        | .gate left right =>
          let l : Fin aig.decls.size := ⟨left.gate, by have := aig.hdag node.isLt decl; omega⟩
          let r : Fin aig.decls.size := ⟨right.gate, by have := aig.hdag node.isLt decl; omega⟩
          let ls := go aig l state
          let rs := go aig r ls
          rs.addGate node decl (go_preserves aig r l ls (go_marked aig l state))
            (go_marked aig r ls) := by
  conv => lhs; unfold go
  rw [Std.Sat.AIG.toCNF.go.eq_1]
  split <;> simp_all only [State.marked, Bool.false_eq_true, ↓reduceIte]
  all_goals split <;> try simp_all [State.addFalse, State.addAtom, State.addGate]
  all_goals split <;> try simp_all [State.addFalse, State.addAtom, State.addGate]
  all_goals try grind
  all_goals
    rename_i lhs rhs first marked left right second
    have same : Decl.gate lhs rhs = Decl.gate left right := first.symm.trans second
    obtain ⟨rfl, rfl⟩ := Decl.gate.inj same
    rfl

public theorem go_of_marked (aig : AIG Nat) (node : Fin aig.decls.size)
    (state : State aig) (marked : state.marked node = true) : go aig node state = state := by
  rw [go_eq]
  simp only [marked, ↓reduceIte]

public theorem go_false (aig : AIG Nat) (node : Fin aig.decls.size) (state : State aig)
    (unmarked : state.marked node = false) (decl : aig.decls[node.val] = .false) :
    go aig node state = state.addFalse node decl := by
  rw [go_eq]
  simp only [unmarked, Bool.false_eq_true, ↓reduceIte]
  split
  next found => rfl
  next atom found => cases found.symm.trans decl
  next left right found => cases found.symm.trans decl

public theorem go_atom (aig : AIG Nat) (node : Fin aig.decls.size) (state : State aig)
    (atom : Nat) (unmarked : state.marked node = false)
    (decl : aig.decls[node.val] = .atom atom) :
    go aig node state = state.addAtom node decl := by
  rw [go_eq]
  simp only [unmarked, Bool.false_eq_true, ↓reduceIte]
  split
  next found => cases found.symm.trans decl
  next other found =>
    have same : Decl.atom other = Decl.atom atom := found.symm.trans decl
    have := Decl.atom.inj same
    subst other
    rfl
  next left right found => cases found.symm.trans decl

public theorem go_gate (aig : AIG Nat) (node : Fin aig.decls.size) (state : State aig)
    (left right : Fanin) (unmarked : state.marked node = false)
    (decl : aig.decls[node.val] = .gate left right) :
    go aig node state =
      let l : Fin aig.decls.size := ⟨left.gate, by have := aig.hdag node.isLt decl; omega⟩
      let r : Fin aig.decls.size := ⟨right.gate, by have := aig.hdag node.isLt decl; omega⟩
      let ls := go aig l state
      let rs := go aig r ls
      rs.addGate node decl (go_preserves aig r l ls (go_marked aig l state))
        (go_marked aig r ls) := by
  rw [go_eq]
  simp only [unmarked, Bool.false_eq_true, ↓reduceIte]
  split
  next found => cases found.symm.trans decl
  next atom found => cases found.symm.trans decl
  next lhs rhs found =>
    have same : Decl.gate lhs rhs = Decl.gate left right := found.symm.trans decl
    obtain ⟨rfl, rfl⟩ := Decl.gate.inj same
    rfl

end Lynth.Finite.CNFReduction
