module

public import Lynth.Finite.Reachability

/-! Positive paths over a relation with finitely supported edges can be
lifted to the subtype of its support. Reflexivity still holds outside it. -/

namespace Lynth.Finite.SupportedClosure

open Relation

private theorem lift_positive {α : Type} (edges : α → α → Prop) (support : List α)
    (bounded : ∀ x y, edges x y → x ∈ support ∧ y ∈ support) {a b : α}
    (path : TransGen edges a b) :
    ∃ (ha : a ∈ support) (hb : b ∈ support),
      TransGen (fun x y : {x // x ∈ support} => edges x.val y.val) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction path with
  | single edge =>
      obtain ⟨ha, hb⟩ := bounded _ _ edge
      exact ⟨ha, hb, .single edge⟩
  | tail _ edge ih =>
      obtain ⟨ha, _, liftedPath⟩ := ih
      obtain ⟨_, hb⟩ := bounded _ _ edge
      exact ⟨ha, hb, .tail liftedPath edge⟩

public theorem positive {α : Type} (edges : α → α → Prop) (support : List α)
    (bounded : ∀ a b, edges a b → a ∈ support ∧ b ∈ support) (a b : α) :
    TransGen edges a b ↔ ∃ (ha : a ∈ support) (hb : b ∈ support),
      TransGen (fun x y : {x // x ∈ support} => edges x.val y.val) ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine ⟨lift_positive edges support bounded, ?_⟩
  rintro ⟨ha, hb, path⟩
  exact path.lift Subtype.val (fun _ _ h => h)

public theorem reflexive {α : Type} (edges : α → α → Prop) (support : List α)
    (bounded : ∀ a b, edges a b → a ∈ support ∧ b ∈ support) (a b : α) :
    ReflTransGen edges a b ↔ b = a ∨ ∃ (ha : a ∈ support) (hb : b ∈ support),
      TransGen (fun x y : {x // x ∈ support} => edges x.val y.val) ⟨a, ha⟩ ⟨b, hb⟩ :=
  reflTransGen_iff_eq_or_transGen.trans (or_congr Iff.rfl (positive edges support bounded a b))

end Lynth.Finite.SupportedClosure
