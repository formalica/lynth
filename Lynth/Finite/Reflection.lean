module

public import Lynth.Finite.Compile
public import Lynth.Finite.Model

/-! Shared logical bridges used by the proof-producing expression frontend. -/

namespace Lynth.Finite.Reflection

universe u v

/-- Prefix preservation for persistent symbolic environments. Frontends
compose these summaries instead of reducing long chains of tuple lookups. -/
@[expose] public def Prefix {small large : Nat} (bound : small ≤ large)
    (before : Fin small → Bool) (after : Fin large → Bool) : Prop :=
  ∀ i, after (i.castLE bound) = before i

public theorem Prefix.step {size : Nat} (values : Fin size → Bool) (value : Bool) :
    Prefix (Nat.le_succ size) values (Fin.snoc (α := fun _ => Bool) values value) := by
  intro i
  exact Fin.snoc_castSucc ..

public theorem Prefix.trans {a b c : Nat} {hab : a ≤ b} {hbc : b ≤ c}
    {x : Fin a → Bool} {y : Fin b → Bool} {z : Fin c → Bool}
    (hxy : Prefix hab x y) (hyz : Prefix hbc y z) : Prefix (Nat.le_trans hab hbc) x z := by
  intro i
  exact (hyz (i.castLE hab)).trans (hxy i)

public theorem Prefix.at {small large : Nat} {bound : small ≤ large}
    {before : Fin small → Bool} {after : Fin large → Bool}
    (h : Prefix bound before after) (i : Fin small) : after (i.castLE bound) = before i := h i

public theorem ternaryCongr (op : (Fin 3 → Bool) → Bool) (f g : Fin 3 → Bool)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : op f = op g := by
  apply congrArg op
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h2
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · exact h1
    · have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
      subst k
      exact h0

public theorem fromDenotation {n : Nat} {f g : Fin n → Bool} {P : Prop}
    (h : f = g) (i : Fin n) (a : Bool) (ha : g i = a) (hp : a = true ↔ P) :
    f i = true ↔ P := by
  rw [h, ha]
  exact hp

public theorem truth : true = true ↔ True := by simp
public theorem falsity : false = true ↔ False := by simp

public theorem conjunction {P Q : Prop} (a b : Bool)
    (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    (a && b) = true ↔ P ∧ Q := Bool.and_eq_true_iff.trans (and_congr ha hb)

public theorem disjunction {P Q : Prop} (a b : Bool)
    (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    (a || b) = true ↔ P ∨ Q := Bool.or_eq_true_iff.trans (or_congr ha hb)

public theorem implication {P Q : Prop} (a b : Bool)
    (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    ((!a) || b) = true ↔ (P → Q) := by
  rw [← ha, ← hb]
  cases a <;> cases b <;> decide

public theorem equivalence {P Q : Prop} (a b : Bool)
    (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    (a == b) = true ↔ (P ↔ Q) := by
  rw [← ha, ← hb]
  cases a <;> cases b <;> decide

public theorem booleanEq (a b : Bool) : (a == b) = true ↔ a = b := beq_iff_eq

public theorem decision (P : Prop) [Decidable P] : decide P = true ↔ P := by simp

public theorem decision_equal (P : Prop) [Decidable P] (value : Bool)
    (correct : value = true ↔ P) : value = decide P := by
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using correct

public theorem conditionalProp (condition a b : Bool) (P yes no : Prop) [Decidable P]
    (hc : condition = true ↔ P) (ha : a = true ↔ yes) (hb : b = true ↔ no) :
    cond condition a b = true ↔ (if P then yes else no) := by
  cases condition <;> simp_all

public theorem forallList {α : Type u} (values : List α) (P : α → Prop) (f : α → Bool)
    (h : ∀ x, f x = true ↔ P x) : values.all f = true ↔ ∀ x ∈ values, P x := by
  rw [List.all_eq_true]
  constructor
  · intro hall x hx
    exact (h x).mp (hall x hx)
  · intro hall x hx
    exact (h x).mpr (hall x hx)

/-- A proof-dependent bounded quantifier is a quantifier over its refinement.
The guard proof can occur inside subsequent computational subtype values. -/
public theorem forallGuard {α : Type u} (guard : α → Prop) (P : ∀ a, guard a → Prop)
    (b : Bool) (h : b = true ↔ ∀ a : Subtype guard, P a.val a.property) :
    b = true ↔ ∀ a ha, P a ha := by
  rw [h]
  exact ⟨fun f a ha => f ⟨a, ha⟩, fun f a => f a.val a.property⟩

public theorem existsList {α : Type u} (values : List α) (P : α → Prop) (f : α → Bool)
    (h : ∀ x, f x = true ↔ P x) : values.any f = true ↔ ∃ x ∈ values, P x := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hf⟩
    exact ⟨x, hx, (h x).mp hf⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (h x).mpr hp⟩

public theorem forallTable {n : Nat} (P : Fin n → Prop) (f : Fin n → Bool)
    (h : ∀ i, f i = true ↔ P i) : (List.finRange n).all f = true ↔ ∀ i, P i := by
  rw [forallList _ P f h]
  exact ⟨fun hall i => hall i (List.mem_finRange i), fun hall i _ => hall i⟩

public theorem existsTable {n : Nat} (P : Fin n → Prop) (f : Fin n → Bool)
    (h : ∀ i, f i = true ↔ P i) : (List.finRange n).any f = true ↔ ∃ i, P i := by
  rw [existsList _ P f h]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

@[expose] public def pairwise (values : List α) (relation : α → α → Bool) : Bool :=
  match values with
  | [] => true
  | value :: rest => rest.all (relation value) && pairwise rest relation

public theorem pairwise_correct {α : Type u} (values : List α)
    (R : α → α → Prop) (relation : α → α → Bool)
    (h : ∀ a b, relation a b = true ↔ R a b) :
    pairwise values relation = true ↔ values.Pairwise R := by
  induction values with
  | nil => simp [pairwise]
  | cons value rest ih =>
    rw [pairwise, Bool.and_eq_true, List.pairwise_cons]
    exact and_congr (forallList rest (R value) (relation value) (h value)) ih

public theorem forallSingleton {α : Type u} (a : α) (guard P : α → Prop)
    (hguard : ∀ x, guard x ↔ x = a) (b : Bool) (h : b = true ↔ P a) :
    b = true ↔ ∀ x, guard x → P x := by
  rw [h]
  constructor
  · intro hp x hx
    simpa only [(hguard x).mp hx] using hp
  · intro hp
    exact hp a ((hguard a).mpr rfl)

public theorem conditional (condition : Bool) (P : Prop) [Decidable P] (yes no : Bool)
    (h : condition = true ↔ P) : cond condition yes no = (if P then yes else no) := by
  cases condition <;> simp_all

/-- Application distributes over a primitive conditional, independently of
the argument's datatype and the function's implementation. -/
public theorem applyConditional {α : Sort u} {β : Sort v} (f : α → β)
    (P : Prop) [Decidable P] (yes no : α) :
    (if P then f yes else f no) = f (if P then yes else no) := by
  by_cases h : P <;> simp only [h, ↓reduceIte]

public theorem forallZero (P : Fin 0 → Prop) : true = true ↔ ∀ i, P i := by
  constructor
  · intro _ i
    exact Fin.elim0 i
  · intro _
    rfl

public theorem forallOne (P : Fin 1 → Prop) (a : Bool) (ha : a = true ↔ P 0) :
    a = true ↔ ∀ i, P i := by
  constructor
  · intro h i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    cases hi
    exact ha.mp h
  · intro h
    exact ha.mpr (h 0)

/-- Balanced finite quantification keeps both reflected syntax and proof
depth logarithmic in domain size, rather than nesting one step per value. -/
public theorem forallSplit {n m : Nat} (P : Fin (n + m) → Prop) (a b : Bool)
    (ha : a = true ↔ ∀ i : Fin n, P (Fin.castAdd m i))
    (hb : b = true ↔ ∀ i : Fin m, P (Fin.natAdd n i)) :
    (a && b) = true ↔ ∀ i, P i := by
  constructor
  · intro h i
    have hh := Bool.and_eq_true_iff.mp h
    exact Fin.addCases (ha.mp hh.1) (hb.mp hh.2) i
  · intro h
    exact Bool.and_eq_true_iff.mpr
      ⟨ha.mpr (fun i => h (Fin.castAdd m i)), hb.mpr (fun i => h (Fin.natAdd n i))⟩

public theorem forallBool (P : Bool → Prop) (a b : Bool)
    (ha : a = true ↔ P false) (hb : b = true ↔ P true) :
    (a && b) = true ↔ ∀ i, P i := by
  constructor
  · intro h i
    have hh := Bool.and_eq_true_iff.mp h
    cases i
    · exact ha.mp hh.1
    · exact hb.mp hh.2
  · intro h
    exact Bool.and_eq_true_iff.mpr ⟨ha.mpr (h false), hb.mpr (h true)⟩

public theorem existsZero (P : Fin 0 → Prop) : false = true ↔ ∃ i, P i := by
  constructor
  · intro h
    contradiction
  · rintro ⟨i, _⟩
    exact Fin.elim0 i

public theorem existsOne (P : Fin 1 → Prop) (a : Bool) (ha : a = true ↔ P 0) :
    a = true ↔ ∃ i, P i := by
  constructor
  · intro h
    exact ⟨0, ha.mp h⟩
  · rintro ⟨i, hi⟩
    have he : i = 0 := Fin.ext (by have := i.isLt; omega)
    cases he
    exact ha.mpr hi

public theorem existsSplit {n m : Nat} (P : Fin (n + m) → Prop) (a b : Bool)
    (ha : a = true ↔ ∃ i : Fin n, P (Fin.castAdd m i))
    (hb : b = true ↔ ∃ i : Fin m, P (Fin.natAdd n i)) :
    (a || b) = true ↔ ∃ i, P i := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨i, hi⟩ := ha.mp h
      exact ⟨Fin.castAdd m i, hi⟩
    · obtain ⟨i, hi⟩ := hb.mp h
      exact ⟨Fin.natAdd n i, hi⟩
  · rintro ⟨i, hi⟩
    have hsplit : (∃ i : Fin n, P (Fin.castAdd m i)) ∨
        (∃ i : Fin m, P (Fin.natAdd n i)) :=
      Fin.addCases (fun i h => Or.inl ⟨i, h⟩) (fun i h => Or.inr ⟨i, h⟩) i hi
    exact Bool.or_eq_true_iff.mpr (hsplit.imp ha.mpr hb.mpr)

public theorem existsBool (P : Bool → Prop) (a b : Bool)
    (ha : a = true ↔ P false) (hb : b = true ↔ P true) :
    (a || b) = true ↔ ∃ i, P i := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨false, ha.mp h⟩
    · exact ⟨true, hb.mp h⟩
  · rintro ⟨i, hi⟩
    cases i
    · exact Bool.or_eq_true_iff.mpr (Or.inl (ha.mpr hi))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (hb.mpr hi))

end Lynth.Finite.Reflection
