/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Const
import all Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr
import Std.Data.DHashMap.Lemmas
import Init.Omega

/-! Checked operational equations for Std's existing bitvector compiler.
The complete primitive match below is the unchanged implementation from
`Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr`. Generated certificates
apply the library equations; their proof bodies remain hidden. -/

namespace Lynth.Finite.BitblastReduction

open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr
open BVExpr.bitblast

private theorem constant_step {α : Type} {w : Nat} [Hashable α] [DecidableEq α]
    (aig : AIG α) (value : BitVec w) (curr : Nat) (hcurr : curr ≤ w)
    (accumulator : AIG.RefVec aig curr) :
    blastConst.go aig value curr accumulator hcurr =
      if next : curr < w then
        blastConst.go aig value (curr + 1)
          (accumulator.push (aig.mkConstCached (value.getLsbD curr))) (by omega)
      else (show curr = w by omega) ▸ accumulator := by
  conv => lhs; unfold blastConst.go

private theorem constant_go_get {α : Type} {w : Nat} [Hashable α] [DecidableEq α]
    (aig : AIG α) (value : BitVec w) (curr : Nat) (hcurr : curr ≤ w)
    (accumulator : AIG.RefVec aig curr) (idx : Nat) (hidx : idx < w)
    (remaining : curr ≤ idx) :
    (blastConst.go aig value curr accumulator hcurr).get idx hidx =
      aig.mkConstCached (value.getLsbD idx) := by
  generalize hgo : blastConst.go aig value curr accumulator hcurr = result
  rw [constant_step] at hgo
  split at hgo
  · cases Nat.eq_or_lt_of_le remaining with
    | inl same =>
      rw [← hgo]
      rw [blastConst.go_get]; case hidx => omega
      rw [AIG.RefVec.get_push_ref_eq' (hidx := same.symm)]
      rw [same]
    | inr later =>
      rw [← hgo]
      exact constant_go_get aig value (curr + 1) _ _ idx hidx (by omega)
  · omega
termination_by w - curr

-- A data-level accessor for every constant width and bit. Its proof is built
-- once; certificate reduction never unfolds the vector loop's termination proof.
public theorem constant_get {α : Type} {w : Nat} [Hashable α] [DecidableEq α]
    (aig : AIG α) (value : BitVec w) (idx : Nat) (hidx : idx < w) :
    (blastConst aig value).get idx hidx = aig.mkConstCached (value.getLsbD idx) := by
  exact constant_go_get aig value 0 (by omega) _ idx hidx (by omega)

public theorem push_get {α : Type} [Hashable α] [DecidableEq α]
    {aig : AIG α} {length : Nat} (values : AIG.RefVec aig length) (last : AIG.Ref aig)
    (index : Nat) (valid : index < length + 1) :
    (values.push last).get index valid =
      if before : index < length then values.get index before else last := by
  by_cases before : index < length
  · rw [dite_eq_left before]
    exact AIG.RefVec.get_push_ref_lt values last index before
  · rw [dite_eq_right before]
    exact AIG.RefVec.get_push_ref_eq' values last index (by omega)

public theorem bitblast_eq {w : Nat} (aig : AIG BVBit)
    (input : BVExpr.WithCache (BVExpr w) aig) :
    BVExpr.bitblast aig input = goCache aig input.val input.cache := by
  cases input
  rfl

public theorem cache_empty_get {w : Nat} (aig : AIG BVBit) (expression : BVExpr w) :
    (BVExpr.Cache.empty : BVExpr.Cache aig).get? expression = none := by
  have missing : (BVExpr.Cache.empty : BVExpr.Cache aig).map.get?
      ⟨w, expression⟩ = none := by
    change (∅ : Std.DHashMap BVExpr.Cache.Key
      (fun key => Vector AIG.Fanin key.w)).get? ⟨w, expression⟩ = none
    exact Std.DHashMap.get?_empty
  unfold BVExpr.Cache.get?
  split
  next refs found => cases found.symm.trans missing
  next found => rfl

public theorem cache_eq {w : Nat} (aig : AIG BVBit) (expression : BVExpr w) (cache : BVExpr.Cache aig) :
    goCache aig expression cache =
      match cache.get? expression with
      | some vector => ⟨⟨⟨aig, vector⟩, Nat.le_refl ..⟩, cache⟩
      | none =>
        let ⟨result, updated⟩ := go aig expression cache
        ⟨result, updated.insert expression result.val.vec⟩ := by
  unfold goCache
  rfl


public theorem expr_eq {w : Nat} (aig : AIG BVBit) (expr : BVExpr w) (cache : BVExpr.Cache aig) :
    go aig expr cache =
    match expr with
    | .var a =>
      let res := bitblast.blastVar aig ⟨a⟩
      have := AIG.LawfulVecOperator.le_size (f := bitblast.blastVar) ..
      let cache := cache.cast this
      ⟨⟨res, this⟩, cache⟩
    | .const val =>
      let res := bitblast.blastConst aig val
      ⟨⟨⟨aig, res⟩, by simp⟩, cache⟩
    | .bin lhsExpr op rhsExpr =>
      let ⟨⟨⟨aig, lhs⟩, hlaig⟩, cache⟩ := goCache aig lhsExpr cache
      let ⟨⟨⟨aig, rhs⟩, hraig⟩, cache⟩ := goCache aig rhsExpr cache
      let lhs := lhs.cast <| by
        dsimp only at hlaig hraig
        omega
      match op with
      | .and =>
         let res := AIG.RefVec.zip aig ⟨lhs, rhs⟩ AIG.mkAndCached
         have := by
           apply AIG.RefVec.zip_le_size_of_le_aig_size
           dsimp only at hlaig hraig
           omega
         ⟨⟨res, this⟩, cache.cast (AIG.RefVec.zip_le_size ..)⟩
      | .or =>
         let res := AIG.RefVec.zip aig ⟨lhs, rhs⟩ AIG.mkOrCached
         have := by
           apply AIG.RefVec.zip_le_size_of_le_aig_size
           dsimp only at hlaig hraig
           omega
         ⟨⟨res, this⟩, cache.cast (AIG.RefVec.zip_le_size ..)⟩
      | .xor =>
         let res := AIG.RefVec.zip aig ⟨lhs, rhs⟩ AIG.mkXorCached
         have := by
           apply AIG.RefVec.zip_le_size_of_le_aig_size
           dsimp only at hlaig hraig
           omega
         ⟨⟨res, this⟩, cache.cast (AIG.RefVec.zip_le_size ..)⟩
      | .add =>
        let res := bitblast.blastAdd aig ⟨lhs, rhs⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastAdd)
          dsimp only at hlaig hraig
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastAdd) ..)⟩
      | .mul =>
        let res := bitblast.blastMul aig ⟨lhs, rhs⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastMul)
          dsimp only at hlaig hraig
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastMul) ..)⟩
      | .udiv =>
        let res := bitblast.blastUdiv aig ⟨lhs, rhs⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastUdiv)
          dsimp only at hlaig hraig
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastUdiv) ..)⟩
      | .umod =>
        let res := bitblast.blastUmod aig ⟨lhs, rhs⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastUmod)
          dsimp only at hlaig hraig
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastUmod) ..)⟩
    | .un op expr =>
      let ⟨⟨⟨eaig, evec⟩, heaig⟩, cache⟩ := goCache aig expr cache
      match op with
      | .not =>
        let res := bitblast.blastNot eaig evec
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastNot)
          dsimp only at heaig
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastNot) ..)⟩
      | .rotateLeft distance =>
        let res := bitblast.blastRotateLeft eaig ⟨evec, distance⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastRotateLeft)
          dsimp only at heaig
          assumption
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastRotateLeft) ..)⟩
      | .rotateRight distance =>
        let res := bitblast.blastRotateRight eaig ⟨evec, distance⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastRotateRight)
          dsimp only at heaig
          assumption
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastRotateRight) ..)⟩
      | .arithShiftRightConst distance =>
        let res := bitblast.blastArithShiftRightConst eaig ⟨evec, distance⟩
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastArithShiftRightConst)
          dsimp only at heaig
          assumption
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastArithShiftRightConst) ..)⟩
      | .reverse =>
        let res := bitblast.blastReverse eaig evec
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastReverse)
          dsimp only at heaig
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastReverse) ..)⟩
      | .clz =>
        let res := bitblast.blastClz eaig evec
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastClz)
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastClz) ..)⟩
      | .cpop =>
        let res := bitblast.blastCpop eaig evec
        have := by
          apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastCpop)
          omega
        ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastCpop) ..)⟩
    | .append lhs rhs h =>
      let ⟨⟨⟨aig, lhs⟩, hlaig⟩, cache⟩ := goCache aig lhs cache
      let ⟨⟨⟨aig, rhs⟩, hraig⟩, cache⟩ := goCache aig rhs cache
      let lhs := lhs.cast <| by
        dsimp only at hlaig hraig
        omega
      let res := bitblast.blastAppend aig ⟨lhs, rhs, by rw [Nat.add_comm, h]⟩
      have := by
        apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastAppend)
        dsimp only at hlaig hraig
        omega
      ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastAppend) ..)⟩
    | .replicate n expr h =>
      let ⟨⟨⟨aig, expr⟩, haig⟩, cache⟩ := goCache aig expr cache
      let res := bitblast.blastReplicate aig ⟨n, expr, h⟩
      have := by
        apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastReplicate)
        dsimp only at haig
        assumption
      ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastReplicate) ..)⟩
    | .extract start len expr =>
      let ⟨⟨⟨eaig, evec⟩, heaig⟩, cache⟩ := goCache aig expr cache
      let res := bitblast.blastExtract eaig ⟨evec, start⟩
      have := by
        apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastExtract)
        dsimp only at heaig
        exact heaig
      ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastExtract) ..)⟩
    | .shiftLeft lhs rhs =>
      let ⟨⟨⟨aig, lhs⟩, hlaig⟩, cache⟩ := goCache aig lhs cache
      let ⟨⟨⟨aig, rhs⟩, hraig⟩, cache⟩ := goCache aig rhs cache
      let lhs := lhs.cast <| by
        dsimp only at hlaig hraig
        omega
      let res := bitblast.blastShiftLeft aig ⟨_, lhs, rhs⟩
      have := by
        apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastShiftLeft)
        dsimp only at hlaig hraig
        omega
      ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastShiftLeft) ..)⟩
    | .shiftRight lhs rhs =>
      let ⟨⟨⟨aig, lhs⟩, hlaig⟩, cache⟩ := goCache aig lhs cache
      let ⟨⟨⟨aig, rhs⟩, hraig⟩, cache⟩ := goCache aig rhs cache
      let lhs := lhs.cast <| by
        dsimp only at hlaig hraig
        omega
      let res := bitblast.blastShiftRight aig ⟨_, lhs, rhs⟩
      have := by
        apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastShiftRight)
        dsimp only at hlaig hraig
        omega
      ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastShiftRight) ..)⟩
    | .arithShiftRight lhs rhs =>
      let ⟨⟨⟨aig, lhs⟩, hlaig⟩, cache⟩ := goCache aig lhs cache
      let ⟨⟨⟨aig, rhs⟩, hraig⟩, cache⟩ := goCache aig rhs cache
      let lhs := lhs.cast <| by
        dsimp only at hlaig hraig
        omega
      let res := bitblast.blastArithShiftRight aig ⟨_, lhs, rhs⟩
      have := by
        apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := bitblast.blastArithShiftRight)
        dsimp only at hlaig hraig
        omega
      ⟨⟨res, this⟩, cache.cast (AIG.LawfulVecOperator.le_size (f := bitblast.blastArithShiftRight) ..)⟩ := by
  unfold go
  rfl

end Lynth.Finite.BitblastReduction
