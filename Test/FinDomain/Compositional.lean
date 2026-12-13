module

import Lynth
public meta import Lean.Util.CollectAxioms

/-! Consumer tests for the shared finite compiler and its composition laws. -/

namespace FiniteCompilerTest

open Lynth.Finite Lynth.Sat

private def mixedCodec : Codec ((Bool ⊕ Fin 3) × ((i : Fin 2) → { j : Fin 3 // j.val ≤ i.val + 1 })) :=
  (Codec.bool.sum (Codec.fin 3)).prod
    (Codec.pi 2 (fun i => { j : Fin 3 // j.val ≤ i.val + 1 })
      (fun i => (Codec.fin 3).subtype (fun j => j.val ≤ i.val + 1)))

private def mixedValue : (Bool ⊕ Fin 3) × ((i : Fin 2) → { j : Fin 3 // j.val ≤ i.val + 1 }) :=
  (.inl true, fun i => ⟨⟨i.val + 1, by omega⟩, by change i.val + 1 ≤ i.val + 1; rfl⟩)

#guard (mixedCodec.decode (mixedCodec.encode mixedValue)).isSome
#guard match mixedCodec.decode (mixedCodec.encode mixedValue) with
  | some value => value.1 = .inl true ∧ (value.2 0).val = 1 ∧ (value.2 1).val = 2
  | none => False

private def dependentPair : Codec ((i : Fin 3) × Fin (i.val + 1)) :=
  (Codec.fin 3).sigma 3 (fun i => Codec.fin (i.val + 1)) (fun i => by
    change i.val + 1 ≤ 3
    omega)

#guard dependentPair.decode (dependentPair.encode ⟨2, 2⟩) = some ⟨2, 2⟩

private def emptyAndRefinementChecks : Bool :=
  decide (((Codec.empty.sum Codec.unit).decode (fun _ => true)) = some (.inr ())) &&
  ((Codec.fin 0).decode Fin.elim0).isNone &&
  ((Codec.fin 4).subtype (fun i => i.val < 2) |>.decode (fun i => decide (i.val = 3))).isNone

#guard emptyAndRefinementChecks

/-- A runtime input changes a primitive's truth table, not a precomputed
table of complete solver functions. The compiler proof is uniform in input. -/
private def equalityProblem (input : Bool) : Reified Bool (fun output => output = input) where
  codec := Codec.bool
  size := 2
  circuit := (Circuit.nil : Circuit 1 1).push (.binary (fun a _ => a == input) 0 0)
  output := 1
  correct bits := by
    change (bits (0 : Fin 1) == input) = true ↔
      ∃ value, some (bits (0 : Fin 1)) = some value ∧ value = input
    constructor
    · intro h
      exact ⟨bits (0 : Fin 1), rfl, beq_iff_eq.mp h⟩
    · rintro ⟨value, hvalue, h⟩
      cases Option.some.inj hvalue
      exact beq_iff_eq.mpr h

private def equalitySolver : Bool → Option Bool :=
  (Reified.compiled equalityProblem).solve 100 100

#guard equalitySolver false = some false
#guard equalitySolver true = some true

private theorem equalitySolver_sound (input output : Bool)
    (h : equalitySolver input = some output) : output = input :=
  (Reified.compiled equalityProblem).solve_sound 100 100 input output h

/-- The result type itself can be empty for one input and inhabited for
another. Decoding needs neither a default nor a classical choice of data. -/
private def dependentProblem : (input : Bool) →
    Reified (if input then Fin 0 else Bool) (fun _ => True)
  | false =>
    { codec := Codec.bool
      size := 2
      circuit := Circuit.nil.push (.constant true)
      output := 1
      correct := by
        intro bits
        change true = true ↔ ∃ value, some (bits (0 : Fin 1)) = some value ∧ True
        constructor
        · intro _
          exact ⟨bits (0 : Fin 1), rfl, trivial⟩
        · intro _
          rfl }
  | true =>
    { codec := Codec.fin 0
      size := 1
      circuit := Circuit.nil.push (.constant false)
      output := 0
      correct := by
        intro bits
        change false = true ↔ ∃ value : Fin 0, (List.finRange 0).find? bits = some value ∧ True
        constructor
        · intro h
          contradiction
        · rintro ⟨value, _⟩
          exact Fin.elim0 value }

private def dependentSolver : (input : Bool) → Option (if input then Fin 0 else Bool) :=
  (Reified.compiled dependentProblem).solve 100 100

#guard (dependentSolver false).isSome
#guard (dependentSolver true).isNone

private theorem dependentSolver_none (input : Bool) :
    dependentSolver input = none ↔ ¬∃ _ : (if input then Fin 0 else Bool), True :=
  (Reified.compiled dependentProblem).solve_none_iff 100 100 input

/-- An intentionally nonstandard primitive: every one of its sixteen
possible binary truth tables uses the same compilation rule. -/
private def truthTable (mask : Nat) (a b : Bool) : Bool :=
  (mask / 2 ^ ((if a then 2 else 0) + (if b then 1 else 0))) % 2 == 1

private def generated : (count : Nat) → (seed : Nat) → (size : Nat) × Circuit 4 size
  | 0, _ => ⟨4, .nil⟩
  | count + 1, seed =>
    let ⟨size, c⟩ := generated count (seed * 1664525 + 1013904223)
    if h : 0 < size then
      ⟨size + 1, c.push (.binary (truthTable (seed % 16))
        ⟨seed % size, Nat.mod_lt _ h⟩
        ⟨(seed / 16) % size, Nat.mod_lt _ h⟩)⟩
    else ⟨size + 1, c.push (.constant false)⟩

/-- Compare SAT results to all sixteen primary inputs on circuits with
shared earlier wires and mixed arbitrary primitives. -/
private def differential (seed : Nat) : Bool :=
  let ⟨size, c⟩ := generated 12 seed
  if h : 0 < size then
    let output : Fin size := ⟨size - 1, by omega⟩
    let expected := (List.range 16).any fun mask =>
      c.eval (fun i => mask / 2 ^ i.val % 2 == 1) output
    match (Lynth.Sat.Cdcl.cdclSolve (c.assertCNF output) 10000).result with
    | some (.sat model) => expected && checkSat (c.assertCNF output) model
    | some .unsat => !expected
    | none => false
  else false

#guard (List.range 64).all differential

private def sharedPrimitive : Circuit 2 3 :=
  Circuit.nil.push (.primitive 3
    (fun args => if args 0 then args 1 else !(args 2))
    (fun i => if i.val = 0 then 0 else 1))

private def nullaryPrimitive : Circuit 0 1 :=
  Circuit.nil.push (.primitive 0 (fun _ => true) Fin.elim0)

private def primitiveChecks : Bool :=
  checkSat (sharedPrimitive.assertCNF 2) [some true, some true, some true] &&
  checkSat (sharedPrimitive.assertCNF 2) [some false, some false, some true] &&
  !(checkSat (sharedPrimitive.assertCNF 2) [some true, some false, some true]) &&
  checkSat (nullaryPrimitive.assertCNF 0) [some true]

#guard primitiveChecks

/-- A partial SAT assignment may omit irrelevant primary inputs. The
compiler's general soundness theorem must handle it consistently. -/
private def partialCircuit : Circuit 2 3 :=
  Circuit.nil.push (.binary (fun _ _ => true) 0 1)

example : checkSat partialCircuit.encode [none, none, some true] = true := by decide

example : ∀ i : Fin 3,
    readWire [none, none, some true] i.val =
      partialCircuit.eval (fun j => readWire [none, none, some true] j.val) i :=
  partialCircuit.encode_sound _ (by decide)

run_meta do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Circuit.encode_sound, ``Circuit.encode_complete,
      ``equalitySolver_sound, ``dependentSolver_none] do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.filter fun ax => !standard.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected compiler axioms in {name}: {unexpected}"

end FiniteCompilerTest
