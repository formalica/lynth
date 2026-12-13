module

public import Lynth.Finite.SlotsEqual

/-! Indexed reads from a filtered allocation. Prefix ranks identify sequence
positions, and absent or out-of-range positions retain the supplied default. -/

namespace Lynth.Finite

private theorem rank_zero {n : Nat} (rows : Fin (n + 1) → Option α) :
    (Slots.mk (n + 1) rows).rank 0 = 0 := by
  simp [Slots.rank]

private theorem rank_succ {n : Nat} (rows : Fin (n + 1) → Option α) (i : Fin n) :
    (Slots.mk (n + 1) rows).rank i.succ =
      (rows 0).isSome.toNat + (Slots.mk n fun j => rows j.succ).rank i := by
  simp only [Slots.rank, Fin.val_succ, List.finRange_succ, List.map_cons,
    List.map_map, List.sum_cons]
  rfl

private def Slots.lookup (slots : Slots α) (ordinal : Nat) (fallback : α) : α :=
  (List.finRange slots.size).foldr (fun i rest =>
    (slots.get i).elim rest (fun value =>
      if slots.rank i = ordinal then value else rest)) fallback

private theorem Slots.lookup_toList (slots : Slots α) (ordinal : Nat) (fallback : α) :
    slots.lookup ordinal fallback = slots.toList.getD ordinal fallback := by
  rcases slots with ⟨size, rows⟩
  induction size generalizing ordinal with
  | zero => simp [Slots.lookup, Slots.toList]
  | succ n ih =>
    simp only [Slots.lookup, Slots.toList, List.finRange_succ,
      List.foldr_cons, List.foldr_map, List.filterMap_cons, List.filterMap_map,
      Function.comp_def] at *
    cases h : rows 0 with
    | none =>
      simp only [h, Option.elim_none, rank_succ, Option.isSome_none,
        Bool.toNat_false, Nat.zero_add]
      exact ih (rows := fun i => rows i.succ) (ordinal := ordinal)
    | some value =>
      cases ordinal with
      | zero => simp [rank_zero]
      | succ ordinal =>
        simp only [h, Option.elim_some, rank_zero, Nat.zero_ne_add_one,
          ↓reduceIte, rank_succ, Option.isSome_some, Bool.toNat_true,
          Nat.add_comm 1, Nat.add_left_inj, List.getD_cons_succ]
        exact ih (rows := fun i => rows i.succ) (ordinal := ordinal)

public theorem Slots.getD_toList (slots : Slots α) (ordinal : Nat) (fallback unused : α) :
    (List.finRange slots.size).foldr (fun i rest =>
      bif (slots.get i).isSome && (slots.rank i == ordinal)
        then (slots.get i).getD unused else rest) fallback =
      slots.toList.getD ordinal fallback := by
  rw [← Slots.lookup_toList]
  unfold Slots.lookup
  congr 1
  funext i rest
  cases h : slots.get i <;> simp

end Lynth.Finite
