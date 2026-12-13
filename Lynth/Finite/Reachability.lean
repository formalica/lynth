module

public import Lynth.Finite.Index
public import Mathlib.Logic.Relation
import Lynth.Finite.ReifiedFold
import Init.Data.Vector.OfFn

/-! Finite relational closure. Vertex elimination uses a certified complete
index; its correctness does not require an injective enumeration or a default
vertex. All intermediate relations use the same finite Boolean state. -/

namespace Lynth.Finite.Reachability

private inductive Within {α : Type} (edges : α → α → Prop) (vertices : List α) :
    α → α → Prop
  | edge {a b} : edges a b → Within edges vertices a b
  | via {a b c} : c ∈ vertices →
      Within edges vertices a c → Within edges vertices c b → Within edges vertices a b

private theorem Within.mono {α : Type} {edges : α → α → Prop} {xs ys : List α}
    (subset : ∀ x ∈ xs, x ∈ ys) {a b : α} (path : Within edges xs a b) :
    Within edges ys a b := by
  induction path with
  | edge h => exact .edge h
  | via h _ _ left right => exact .via (subset _ h) left right

private theorem within_cons {α : Type} (edges : α → α → Prop) (vertices : List α)
    (middle a b : α) :
    Within edges (middle :: vertices) a b ↔
      Within edges vertices a b ∨
        Within edges vertices a middle ∧ Within edges vertices middle b := by
  constructor
  · intro path
    induction path with
    | edge h => exact .inl (.edge h)
    | @via a b c member _ _ left right =>
      rcases List.mem_cons.mp member with equal | member
      · subst c
        exact .inr ⟨left.elim id And.left, right.elim id And.right⟩
      · rcases left with left | ⟨left, _⟩ <;>
          rcases right with right | ⟨_, right⟩
        · exact .inl (.via member left right)
        · exact .inr ⟨.via member left ‹_›, right⟩
        · exact .inr ⟨left, .via member ‹_› right⟩
        · exact .inr ⟨left, right⟩
  · intro path
    have lift {x y} (h : Within edges vertices x y) :
        Within edges (middle :: vertices) x y :=
      h.mono (fun _ member => List.mem_cons_of_mem _ member)
    rcases path with direct | ⟨left, right⟩
    · exact lift direct
    · exact .via (List.mem_cons_self ..) (lift left) (lift right)

private def observe {α : Type} (index : Index α)
    (table : Vector Bool (index.size * index.size)) (pair : α × α) : Bool :=
  table[(finProdFinEquiv (index.find pair.1, index.find pair.2)).val]

private def tabulate {α : Type} (index : Index α) (values : α × α → Bool) :
    Vector Bool (index.size * index.size) :=
  Vector.ofFn fun i =>
    let pair := finProdFinEquiv.symm i
    values (index.get pair.1, index.get pair.2)

private theorem observe_tabulate {α : Type} (index : Index α) (values : α × α → Bool) :
    observe index (tabulate index values) = values := by
  funext pair
  simp only [observe, tabulate, Vector.getElem_ofFn, Fin.eta,
    Equiv.symm_apply_apply, index.inverse, Prod.mk.eta]

/-- Positive transitive closure, with each intermediate relation materialized
as a finite table. Canonical observations also handle duplicate index entries. -/
public def positive {α : Type} (index : Index α) (edges : α → α → Bool) :
    α × α → Bool :=
  let initial := tabulate index (fun pair => edges pair.1 pair.2)
  let final := ((List.finRange index.size).map index.get).foldl
    (fun table middle => tabulate index (fun pair =>
      observe index table pair ||
        (observe index table (pair.1, middle) && observe index table (middle, pair.2))))
    initial
  observe index final

/-- The symbolic compiler uses a represented finite function accumulator;
native metadata evaluation uses the materialized table implementation. -/
public theorem positive_eq_fold {α : Type} (index : Index α) (edges : α → α → Bool) :
    positive index edges = ((List.finRange index.size).map index.get).foldl
    (fun previous middle pair =>
      previous pair || (previous (pair.1, middle) && previous (middle, pair.2)))
    (fun pair => edges pair.1 pair.2) := by
  exact ReifiedFold.correct
    ((List.finRange index.size).map index.get)
    (fun middle table => tabulate index (fun pair =>
      observe index table pair ||
        (observe index table (pair.1, middle) && observe index table (middle, pair.2))))
    (observe index)
    (fun previous middle pair =>
      previous pair || (previous (pair.1, middle) && previous (middle, pair.2)))
    (tabulate index (fun pair => edges pair.1 pair.2))
    (fun pair => edges pair.1 pair.2)
    (fun _ _ => observe_tabulate index _) (observe_tabulate index _)

/-- Reflexive transitive closure uses the same computation with identity edges. -/
@[expose] public def reflexive {α : Type} (index : Index α) (edges : α → α → Bool) :
    α × α → Bool :=
  positive index (fun a b => decide (index.find a = index.find b) || edges a b)

public theorem reflexive_eq_fold {α : Type} (index : Index α) (edges : α → α → Bool) :
    reflexive index edges = ((List.finRange index.size).map index.get).foldl
      (fun previous middle pair =>
        previous pair || (previous (pair.1, middle) && previous (middle, pair.2)))
      (fun pair => decide (index.find pair.1 = index.find pair.2) || edges pair.1 pair.2) :=
  positive_eq_fold index _

private theorem fold_correct {α : Type} (edges : α → α → Prop)
    (vertices processed : List α) (initial : α × α → Bool)
    (correct : ∀ a b, initial (a, b) = true ↔ Within edges processed a b) :
    ∀ a b,
      (vertices.foldl
        (fun previous middle pair =>
          previous pair || (previous (pair.1, middle) && previous (middle, pair.2)))
        initial) (a, b) = true ↔ Within edges (vertices.reverse ++ processed) a b := by
  induction vertices generalizing processed initial with
  | nil => simpa using correct
  | cons middle rest ih =>
    intro a b
    rw [List.foldl_cons]
    have next : ∀ a b,
        (initial (a, b) || (initial (a, middle) && initial (middle, b))) = true ↔
          Within edges (middle :: processed) a b := by
      intro a b
      simp only [Bool.or_eq_true, Bool.and_eq_true, correct, within_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (middle :: processed) _ next a b

private theorem mem_vertices {α : Type} (index : Index α) (a : α) :
    a ∈ (List.finRange index.size).map index.get := by
  exact List.mem_map.mpr ⟨index.find a, List.mem_finRange _, index.inverse a⟩

public theorem positive_correct {α : Type} (index : Index α)
    (relation : α → α → Prop) (edges : α → α → Bool)
    (correct : ∀ a b, edges a b = true ↔ relation a b) (a b : α) :
    positive index edges (a, b) = true ↔ Relation.TransGen relation a b := by
  have initial : ∀ a b, edges a b = true ↔ Within relation [] a b := by
    intro a b
    rw [correct]
    constructor
    · exact Within.edge
    · intro path
      cases path with
      | edge h => exact h
      | via h => exact False.elim (List.not_mem_nil h)
  rw [positive_eq_fold, fold_correct relation _ [] _ initial]
  simp only [List.append_nil]
  constructor
  · intro path
    induction path with
    | edge h => exact .single h
    | via _ _ _ left right => exact left.trans right
  · intro path
    induction path with
    | single h => exact .edge h
    | @tail b c _ edge ih =>
      exact .via (List.mem_reverse.mpr (mem_vertices index b)) ih (.edge edge)

public theorem reflexive_correct {α : Type} (index : Index α)
    (relation : α → α → Prop) (edges : α → α → Bool)
    (correct : ∀ a b, edges a b = true ↔ relation a b) (a b : α) :
    reflexive index edges (a, b) = true ↔ Relation.ReflTransGen relation a b := by
  have connected : ∀ a b,
      (decide (index.find a = index.find b) || edges a b) = true ↔
        a = b ∨ relation a b := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq, correct, ← index.eq_iff_find_eq]
  rw [reflexive, positive_correct index (fun a b => a = b ∨ relation a b) _ connected]
  constructor
  · intro path
    induction path with
    | single h =>
      rcases h with rfl | h
      · exact .refl
      · exact .single h
    | tail _ h ih =>
      rcases h with rfl | h
      · exact ih
      · exact .tail ih h
  · intro path
    induction path with
    | refl => exact .single (.inl rfl)
    | tail _ h ih => exact .tail ih (.inr h)

end Lynth.Finite.Reachability
