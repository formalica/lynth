module

public import Lynth.Finite.Contract
public import Mathlib.Data.Fin.Tuple.Basic
import all Lynth.Sat.Gates

/-!
A shared, typed circuit language. Every node refers only to earlier wires;
the types rule out dangling references and cycles. Binary primitives are
arbitrary Boolean operations, uniformly compiled by their four-entry truth
table. This is local primitive tabulation, not enumeration of whole inputs.
-/

namespace Lynth.Finite

open Lynth.Sat
open Lynth.Sat.Gates

/-- A wire index is zero-based; SAT literals remain one-based. -/
@[expose] public def wireLit (wire : Nat) (positive : Bool) : Lit :=
  if positive then Int.ofNat (wire + 1) else -Int.ofNat (wire + 1)

/-- Missing model entries have a fixed value. Satisfied clauses remain
satisfied when a partial assignment is completed this way. -/
@[expose] public def readWire (m : Assignment) (wire : Nat) : Bool :=
  (lookup m (wire + 1)).getD false

private theorem eval_wire_lookup (m : Assignment) (wire : Nat) (sign : Bool) :
    evalLit m (wireLit wire sign) =
      (lookup m (wire + 1)).map (fun value => value == sign) := by
  have hp : (0 : Int) < ((wire + 1 : Nat) : Int) := by omega
  have hn : ¬(0 : Int) < -((wire + 1 : Nat) : Int) := by omega
  cases sign <;>
    simp only [wireLit, Bool.false_eq_true, ↓reduceIte, evalLit, varOf,
      Int.natAbs_neg, Int.ofNat_eq_natCast, Int.natAbs_natCast, hp, hn,
      Option.map]
  all_goals cases lookup m (wire + 1) with
  | none => rfl
  | some b => cases b <;> rfl

private theorem eval_wire (m : Assignment) (wire : Nat) (sign value : Bool)
    (h : lookup m (wire + 1) = some value) :
    evalLit m (wireLit wire sign) = some (value == sign) := by
  rw [eval_wire_lookup, h]
  rfl

private theorem read_of_literal (m : Assignment) (wire : Nat) (sign : Bool)
    (h : evalLit m (wireLit wire sign) = some true) : readWire m wire = sign := by
  unfold readWire
  cases hv : lookup m (wire + 1) with
  | none =>
    rw [eval_wire_lookup, hv] at h
    contradiction
  | some value =>
    rw [eval_wire m wire sign value hv] at h
    simpa using h

/-- The four clauses of an arbitrary binary Boolean primitive. At the
actual argument values, exactly the corresponding clause forces its result. -/
@[expose] public def binaryCNF (op : Bool → Bool → Bool) (out left right : Nat) : CNF :=
  [ [wireLit left true, wireLit right true, wireLit out (op false false)],
    [wireLit left true, wireLit right false, wireLit out (op false true)],
    [wireLit left false, wireLit right true, wireLit out (op true false)],
    [wireLit left false, wireLit right false, wireLit out (op true true)] ]

private theorem binary_clause (op : Bool → Bool → Bool) (out left right : Nat)
    (a b : Bool) :
    [wireLit left (!a), wireLit right (!b), wireLit out (op a b)] ∈
      binaryCNF op out left right := by
  cases a <;> cases b <;> simp [binaryCNF]

private theorem bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

/-- Soundness applies to partial SAT assignments as well as complete ones. -/
private theorem binaryCNF_sound (op : Bool → Bool → Bool) (out left right : Nat)
    (m : Assignment) (h : checkSat (binaryCNF op out left right) m = true) :
    readWire m out = op (readWire m left) (readWire m right) := by
  have hc := checkSat_mem m _ _
    (binary_clause op out left right (readWire m left) (readWire m right)) h
  obtain ⟨lit, hlit, htrue⟩ := atLeastOne_correct m _ hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
  rcases hlit with rfl | rfl | rfl
  · have hh := read_of_literal m left _ htrue
    exact False.elim (bool_ne_not _ hh)
  · have hh := read_of_literal m right _ htrue
    exact False.elim (bool_ne_not _ hh)
  · exact read_of_literal m out _ htrue

private theorem clause_of_member (m : Assignment) (cl : Clause) (lit : Lit)
    (hm : lit ∈ cl) (ht : evalLit m lit = some true) : checkSat [cl] m = true :=
  atLeastOne_of_true m cl lit hm ht

private theorem binary_clause_complete (op : Bool → Bool → Bool) (out left right : Nat)
    (m : Assignment) (a b x y : Bool)
    (ha : lookup m (left + 1) = some a)
    (hb : lookup m (right + 1) = some b)
    (ho : lookup m (out + 1) = some (op a b)) :
    checkSat [[wireLit left (!x), wireLit right (!y), wireLit out (op x y)]] m = true := by
  by_cases hx : a = x
  · by_cases hy : b = y
    · subst x; subst y
      apply clause_of_member m _ (wireLit out (op a b)) (by simp)
      simpa only [beq_self_eq_true] using eval_wire m out (op a b) (op a b) ho
    · have he : b = !y := by cases b <;> cases y <;> simp_all
      apply clause_of_member m _ (wireLit right (!y)) (by simp)
      simpa only [he, beq_self_eq_true] using eval_wire m right (!y) b hb
  · have he : a = !x := by cases a <;> cases x <;> simp_all
    apply clause_of_member m _ (wireLit left (!x)) (by simp)
    simpa only [he, beq_self_eq_true] using eval_wire m left (!x) a ha

/-- Completeness of the same primitive translation, uniformly in its truth
table. Aliased input wires and outputs require no special cases. -/
private theorem binaryCNF_complete (op : Bool → Bool → Bool) (out left right : Nat)
    (m : Assignment) (a b : Bool)
    (ha : lookup m (left + 1) = some a)
    (hb : lookup m (right + 1) = some b)
    (ho : lookup m (out + 1) = some (op a b)) :
    checkSat (binaryCNF op out left right) m = true := by
  apply checkSat_of_all_single
  intro cl hcl
  simp only [binaryCNF, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl
  · exact binary_clause_complete op out left right m a b false false ha hb ho
  · exact binary_clause_complete op out left right m a b false true ha hb ho
  · exact binary_clause_complete op out left right m a b true false ha hb ho
  · exact binary_clause_complete op out left right m a b true true ha hb ho

/-- All valuations of one primitive's arguments. This is used for small
Boolean primitives; large arithmetic operations should compose small gates. -/
@[expose] public def boolRows : (arity : Nat) → List (Fin arity → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (boolRows n).flatMap fun row => [Fin.snoc row false, Fin.snoc row true]

private theorem mem_boolRows {arity : Nat} (values : Fin arity → Bool) :
    values ∈ boolRows arity := by
  induction arity with
  | zero =>
    have he : values = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [he]
    exact List.mem_cons_self
  | succ n ih =>
    let earlier := fun i : Fin n => values i.castSucc
    apply List.mem_flatMap.mpr
    refine ⟨earlier, ih earlier, ?_⟩
    have he : Fin.snoc earlier (values (Fin.last n)) = values := Fin.snoc_init_self values
    cases hv : values (Fin.last n) with
    | false => exact List.mem_cons.mpr (Or.inl (by simpa only [hv] using he.symm))
    | true => exact List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inl (by simpa only [hv] using he.symm))))

/-- Uniform truth-table compilation for a Boolean primitive of any arity. -/
@[expose] public def primitiveCNF {arity : Nat} (op : (Fin arity → Bool) → Bool)
    (out : Nat) (args : Fin arity → Nat) : CNF :=
  (boolRows arity).map fun row =>
    ((List.finRange arity).map fun i => wireLit (args i) (!(row i))) ++ [wireLit out (op row)]

private theorem primitive_sound {arity : Nat} (op : (Fin arity → Bool) → Bool)
    (out : Nat) (args : Fin arity → Nat) (m : Assignment)
    (h : checkSat (primitiveCNF op out args) m = true) :
    readWire m out = op (fun i => readWire m (args i)) := by
  let actual := fun i => readWire m (args i)
  have hc := checkSat_mem m _ _
    (List.mem_map.mpr ⟨actual, mem_boolRows actual, rfl⟩) h
  obtain ⟨lit, hlit, htrue⟩ := atLeastOne_correct m _ hc
  rcases List.mem_append.mp hlit with hm | hm
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact False.elim (bool_ne_not _ (read_of_literal m (args i) _ htrue))
  · have he : lit = wireLit out (op actual) := by simpa using hm
    rw [he] at htrue
    exact read_of_literal m out _ htrue

private theorem primitive_complete {arity : Nat} (op : (Fin arity → Bool) → Bool)
    (out : Nat) (args : Fin arity → Nat) (m : Assignment) (values : Fin arity → Bool)
    (hargs : ∀ i, lookup m (args i + 1) = some (values i))
    (hout : lookup m (out + 1) = some (op values)) :
    checkSat (primitiveCNF op out args) m = true := by
  classical
  apply checkSat_of_all_single
  intro clause hcl
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hcl
  by_cases he : values = row
  · subst row
    apply clause_of_member m _ (wireLit out (op values))
      (List.mem_append.mpr (Or.inr List.mem_cons_self))
    simpa only [beq_self_eq_true] using eval_wire m out (op values) (op values) hout
  · have hex : ∃ i, values i ≠ row i := by
      by_contra hn
      apply he
      funext i
      exact not_not.mp (fun hne => hn ⟨i, hne⟩)
    obtain ⟨i, hi⟩ := hex
    have hb : values i = !(row i) := by
      cases hv : values i <;> cases hr : row i <;> simp_all
    apply clause_of_member m _ (wireLit (args i) (!(row i)))
      (List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
    simpa only [hb, beq_self_eq_true] using eval_wire m (args i) (!(row i)) (values i) (hargs i)

/-- Constants and arbitrary binary operations form a functionally complete
primitive set. Operands point to existing wires, allowing arbitrary sharing. -/
public inductive Node (size : Nat) where
  | constant : Bool → Node size
  | binary : (Bool → Bool → Bool) → Fin size → Fin size → Node size
  | primitive (arity : Nat) : ((Fin arity → Bool) → Bool) →
      (Fin arity → Fin size) → Node size

@[expose] public def Node.eval {size : Nat} (node : Node size)
    (values : Fin size → Bool) : Bool :=
  match node with
  | .constant b => b
  | .binary op a b => op (values a) (values b)
  | .primitive _ op args => op (fun i => values (args i))

@[expose] public def Node.encode {size : Nat} (node : Node size) : CNF :=
  match node with
  | .constant b => [[wireLit size b]]
  | .binary op a b => binaryCNF op size a.val b.val
  | .primitive _ op args => primitiveCNF op size (fun i => (args i).val)

private theorem node_sound {size : Nat} (node : Node size) (m : Assignment)
    (h : checkSat node.encode m = true) :
    readWire m size = node.eval (fun i => readWire m i.val) := by
  cases node with
  | constant b =>
    exact read_of_literal m size b ((checkSat_single m _).mp h)
  | binary op a b => exact binaryCNF_sound op size a.val b.val m h
  | primitive arity op args => exact primitive_sound op size (fun i => (args i).val) m h

private theorem node_complete {size : Nat} (node : Node size)
    (values : Fin size → Bool) (m : Assignment)
    (h : ∀ i : Fin size, lookup m (i.val + 1) = some (values i))
    (hout : lookup m (size + 1) = some (node.eval values)) :
    checkSat node.encode m = true := by
  cases node with
  | constant b =>
    apply (checkSat_single m _).mpr
    simpa only [beq_self_eq_true] using eval_wire m size b b hout
  | binary op a b =>
    exact binaryCNF_complete op size a.val b.val m (values a) (values b) (h a) (h b) hout
  | primitive arity op args =>
    exact primitive_complete op size (fun i => (args i).val) m
      (fun i => values (args i)) (fun i => h (args i)) hout

/-- Typed acyclic circuits. A new node can consume any earlier result;
compiling a composition emits one local gate per node. -/
public inductive Circuit (inputs : Nat) : Nat → Type where
  | nil : Circuit inputs inputs
  | push {size : Nat} : Circuit inputs size → Node size → Circuit inputs (size + 1)

@[expose] public def Circuit.eval {inputs size : Nat} (c : Circuit inputs size)
    (values : Fin inputs → Bool) : Fin size → Bool :=
  match c with
  | .nil => values
  | .push prev node =>
    let earlier := prev.eval values
    Fin.snoc earlier (node.eval earlier)

/-- Frontends extend a denotation certificate locally. Generated proofs
apply this lemma instead of unfolding the semantics of the whole circuit. -/
public theorem Circuit.denote_push {inputs size : Nat} (c : Circuit inputs size)
    (node : Node size) (values : Fin inputs → Bool) (earlier : Fin size → Bool)
    (value : Bool) (hprev : c.eval values = earlier) (hnode : node.eval earlier = value) :
    (c.push node).eval values = Fin.snoc (α := fun _ => Bool) earlier value := by
  change Fin.snoc (α := fun _ => Bool) (c.eval values) (node.eval (c.eval values)) =
    Fin.snoc (α := fun _ => Bool) earlier value
  rw [hprev, hnode]

/-- One shared compiler stage packages data and its denotation certificate.
Keeping these together avoids three nested proof/data lets per emitted node. -/
public structure Stage (inputs size : Nat) where
  circuit : Circuit inputs size
  values : (Fin inputs → Bool) → Fin size → Bool
  correct : ∀ bits, circuit.eval bits = values bits

@[inline, expose] public def Stage.initial (inputs : Nat) : Stage inputs inputs where
  circuit := .nil
  values bits := bits
  correct _ := rfl

@[inline, expose] public def Stage.push {inputs size : Nat} (stage : Stage inputs size)
    (node : Node size) (value : (Fin inputs → Bool) → Bool)
    (correct : ∀ bits, node.eval (stage.values bits) = value bits) : Stage inputs (size + 1) where
  circuit := stage.circuit.push node
  values bits := Fin.snoc (stage.values bits) (value bits)
  correct bits := stage.circuit.denote_push node bits (stage.values bits) (value bits)
    (stage.correct bits) (correct bits)

@[expose] public def Circuit.encodeAux {inputs size : Nat}
    (c : Circuit inputs size) (tail : CNF) : CNF :=
  match c with
  | .nil => tail
  | .push prev node => prev.encodeAux (node.encode ++ tail)

/-- Tail accumulation emits every gate once without copying the growing
prefix at each node. The computational SAT checker remains unchanged. -/
@[expose] public def Circuit.encode {inputs size : Nat} (c : Circuit inputs size) : CNF :=
  c.encodeAux []

private theorem encode_aux_append {inputs size : Nat} (c : Circuit inputs size)
    (a b : CNF) : c.encodeAux (a ++ b) = c.encodeAux a ++ b := by
  induction c generalizing a b with
  | nil => rfl
  | push prev node ih =>
    change prev.encodeAux (node.encode ++ (a ++ b)) = prev.encodeAux (node.encode ++ a) ++ b
    rw [← List.append_assoc, ih]

private theorem encode_aux {inputs size : Nat} (c : Circuit inputs size) (tail : CNF) :
    c.encodeAux tail = c.encode ++ tail :=
  encode_aux_append c [] tail

private theorem encode_push {inputs size : Nat} (c : Circuit inputs size) (node : Node size) :
    (c.push node).encode = c.encode ++ node.encode := by
  change c.encodeAux (node.encode ++ []) = c.encodeAux [] ++ node.encode
  rw [List.append_nil]
  exact encode_aux c node.encode

/-- Aggregate separately checked local gates without reducing one large
conjunction of clauses in a generated proof. -/
public theorem Circuit.check_push {inputs size : Nat} (c : Circuit inputs size)
    (node : Node size) (m : Assignment)
    (hprev : checkSat c.encode m = true) (hnode : checkSat node.encode m = true) :
    checkSat (c.push node).encode m = true := by
  rw [encode_push]
  exact appendHeld _ _ m hprev hnode

/-- End-to-end soundness for every typed circuit and every composition of
its primitives. Inputs are completed consistently from the SAT model. -/
public theorem Circuit.encode_sound {inputs size : Nat} (c : Circuit inputs size)
    (m : Assignment) (h : checkSat c.encode m = true) :
    ∀ i : Fin size,
      readWire m i.val = c.eval (fun j => readWire m j.val) i := by
  induction c with
  | nil => intro i; rfl
  | @push size prev node ih =>
    rw [encode_push] at h
    obtain ⟨hp, hn⟩ := checkSat_appendHeld _ _ m h
    have he : (fun i : Fin size => readWire m i.val) =
        prev.eval (fun j => readWire m j.val) := funext (ih hp)
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Circuit.eval, Fin.snoc_last, Fin.val_last, ← he] using node_sound node m hn
    · simpa only [Circuit.eval, Fin.snoc_castSucc, Fin.val_castSucc] using ih hp j

/-- A complete SAT assignment for all wires in a finite environment. -/
@[expose] public def modelOfBits {size : Nat} (values : Fin size → Bool) : Assignment :=
  List.ofFn (fun i => some (values i))

private theorem lookup_model {size : Nat} (values : Fin size → Bool) (i : Fin size) :
    lookup (modelOfBits values) (i.val + 1) = some (values i) := by
  have hpos : 0 < i.val + 1 := by omega
  have hle : i.val + 1 ≤ size := i.isLt
  simp only [lookup, modelOfBits, List.length_ofFn, hpos, hle, and_self,
    ↓reduceDIte, Nat.add_sub_cancel, List.getElem_ofFn]

private theorem encode_complete_aux {inputs size : Nat} (c : Circuit inputs size)
    (values : Fin inputs → Bool) (m : Assignment)
    (h : ∀ i : Fin size, lookup m (i.val + 1) = some (c.eval values i)) :
    checkSat c.encode m = true := by
  induction c with
  | nil => rfl
  | @push size prev node ih =>
    rw [encode_push]
    apply appendHeld
    · apply ih
      intro i
      simpa only [Circuit.eval, Fin.snoc_castSucc, Fin.val_castSucc] using h i.castSucc
    · apply node_complete node (prev.eval values) m
      · intro i
        simpa only [Circuit.eval, Fin.snoc_castSucc, Fin.val_castSucc] using h i.castSucc
      · simpa only [Circuit.eval, Fin.snoc_last, Fin.val_last] using h (Fin.last size)

/-- Every input valuation extends to a satisfying assignment of the gate
definitions. There is no whole-input truth-table enumeration. -/
public theorem Circuit.encode_complete {inputs size : Nat} (c : Circuit inputs size)
    (values : Fin inputs → Bool) :
    checkSat c.encode (modelOfBits (c.eval values)) = true :=
  encode_complete_aux c values _ (lookup_model _)

/-- Assert any earlier wire as the output of the compiled relation. -/
@[expose] public def Circuit.assertCNF {inputs size : Nat} (c : Circuit inputs size)
    (out : Fin size) : CNF :=
  c.encode ++ [[wireLit out.val true]]

public theorem Circuit.check_assert {inputs size : Nat} (c : Circuit inputs size)
    (out : Fin size) (m : Assignment) (hc : checkSat c.encode m = true)
    (hout : checkSat [[wireLit out.val true]] m = true) :
    checkSat (c.assertCNF out) m = true := appendHeld _ _ m hc hout

public theorem Circuit.assert_sound {inputs size : Nat} (c : Circuit inputs size)
    (out : Fin size) (m : Assignment) (h : checkSat (c.assertCNF out) m = true) :
    c.eval (fun j => readWire m j.val) out = true := by
  obtain ⟨hc, ho⟩ := checkSat_appendHeld _ _ m h
  have he := c.encode_sound m hc out
  have ht := read_of_literal m out.val true ((checkSat_single m _).mp ho)
  exact he.symm.trans ht

public theorem Circuit.assert_complete {inputs size : Nat} (c : Circuit inputs size)
    (out : Fin size) (values : Fin inputs → Bool) (h : c.eval values out = true) :
    checkSat (c.assertCNF out) (modelOfBits (c.eval values)) = true := by
  apply appendHeld
  · exact c.encode_complete values
  · apply (checkSat_single _ _).mpr
    have hl := eval_wire _ out.val true _ (lookup_model (c.eval values) out)
    simpa only [h, beq_self_eq_true] using hl

/-- Package a circuit as a certified relation compiler. Both SAT decoding
and UNSAT refutation follow from the same compositional compiler proofs. -/
@[expose] public def Circuit.compiled {inputs size : Nat} (c : Circuit inputs size)
    (out : Fin size) :
    Compiled Unit (fun _ => Fin inputs → Bool) (fun _ values => c.eval values out = true) where
  encode _ := c.assertCNF out
  decode _ m h := ⟨fun j => readWire m j.val, c.assert_sound out m h⟩
  complete _ values h := ⟨modelOfBits (c.eval values), c.assert_complete out values h⟩

end Lynth.Finite
