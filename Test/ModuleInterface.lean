module

import Lynth
public meta import Lean.Util.CollectAxioms

/-! Consumer checks use the ordinary facade, without implementation imports. -/

#check_failure Lynth.Frontend.dispatch
#check_failure Lynth.Finite.Procedure.run
#check_failure Lynth.Finite.WordProcedure.run
#check_failure Lynth.Finite.WordProcedure.guardedDomain
#check_failure Lynth.Finite.WordProcedure.finiteIndex
#check_failure Lynth.Finite.WordProcedure.finiteIndexCore
#check_failure Lynth.Finite.WordProcedure.domainCore
#check_failure Lynth.Finite.WordProcedure.sourcePresentation
#check_failure Lynth.Finite.WordProcedure.guardedDecision
#check_failure Lynth.Finite.WordProcedure.noncomputableData
#check_failure Lynth.Finite.WordProcedure.compileShape
#check_failure Lynth.Finite.WordProcedure.decoderPresentations
#check_failure Lynth.Finite.IndexMeta.derive
#check_failure Lynth.Finite.StructureMeta.derive
#check_failure Lynth.Finite.BoundsMeta.derive
#check_failure Lynth.Finite.ConstraintMeta.derive
#check_failure Lynth.Finite.GuardedNormalizeMeta.derive
#check_failure Lynth.Finite.GuardedNormalizeMeta.normalize?
#check_failure Lynth.Finite.DatatypeMeta.derive
#check_failure Lynth.Finite.CaseMeta.translate
#check_failure Lynth.Finite.SlotsMeta.reify
#check_failure Lynth.Finite.TransportMeta.normalize?
#check_failure Lynth.Finite.FiniteSetMeta.normalize?
#check_failure Lynth.Finite.Index.nodup_elements
#check_failure Lynth.Finite.Index.decide_mem_selectFinset
#check_failure Lynth.Finite.BVInt.signed_order
#check_failure Lynth.Finite.rowRank
#check_failure Lynth.Finite.Slots.lookup
#check_failure Lynth.Finite.BVNatFold.width_le_fold
#check_failure Lynth.Finite.BVTable.eval_condition
#check_failure Lynth.Finite.BVTable.lookup_fold
#check_failure Lynth.Finite.BVEncodedTable.word_injective
#check_failure Lynth.Finite.BVEncodedTable.select_value
#check_failure Lynth.Finite.BVEncodedTable.lookup
#check_failure Lynth.Finite.CNFReduction.State.raw
#check_failure Lynth.Finite.CNFReduction.State.mk
#check_failure Lynth.Finite.ReduceMeta.reduce
#check_failure Lynth.Finite.BVInt.eval_ifZero
#check_failure Lynth.Finite.BVInt.eval_ifNegative
#check_failure Lynth.Finite.BVInt.eval_naturalIfNegative
#check_failure Lynth.Finite.Arith.reify
#check_failure Lynth.Arith.Shared.pow_bound
#check_failure Lynth.Finite.binaryCNF_sound
#check_failure Lynth.Interval.Procedure.run
#check_failure Lynth.Interval.Ival.mem_add
#check_failure Lynth.Interval.Fns.mem_monoNIval
#check_failure Lynth.Interval.Ty.asyHolds_top
#check_failure Lynth.Interval.CheckReduction.derive
#check_failure Lynth.Interval.kernelEvidence

set_option lynth.interval.trust "kernel" in
private theorem kernelPoint : Real.sqrt 2 < (3 : ℝ) / 2 := by lynth

set_option lynth.interval.trust "kernel" in
private theorem kernelComplex : (Complex.exp (1 : ℂ)).re < 3 := by lynth

set_option lynth.interval.trust "kernel" in
private theorem kernelIntegral : (∫ x in (0 : ℝ)..1, x ^ 2) < 1 := by lynth

-- Independent certificates use the same shared compatibility theorems.
set_option lynth.interval.trust "kernel" in
private theorem kernelIntegralAgain : (∫ x in (0 : ℝ)..1, x ^ 2) < 2 := by lynth

set_option lynth.interval.trust "kernel" in
private theorem kernelNestedIntegral :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, y) < 1 := by lynth

set_option lynth.interval.trust "kernel" in
private def kernelQuadrature :
    {q : ℚ // |(∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)) - (q : ℝ)| < 1 / 100} := by
  lynth

set_option lynth.interval.trust "native" in
private theorem nativeIntegral : (∫ x in (0 : ℝ)..1, x ^ 2) < 1 := by lynth

run_meta do
  unless (← Lean.getEnv).header.importAllModules.isEmpty do
    throwError "Ordinary Lynth imports must not enable private-module name searches"
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in [``kernelPoint, ``kernelComplex, ``kernelIntegral, ``kernelIntegralAgain,
      ``kernelNestedIntegral, ``kernelQuadrature] do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.filter fun ax => !standard.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {name}: {unexpected}"
  -- The generic Array/Range proofs belong to the library theorem bodies.
  -- Certificates from independent goals must apply the same shared theorem.
  let sharedLemmas := [
    (``Lynth.Interval.Integral.integralCheck, ``Lynth.Interval.CheckReduction.integralCheck),
    (``Lynth.Interval.Integral.Nested.check, ``Lynth.Interval.CheckReduction.nestedCheck),
    (``Lynth.Interval.Composition.integralCheck, ``Lynth.Interval.CheckReduction.compositionCheck),
    (``Lynth.Interval.Integral.divergenceCheck, ``Lynth.Interval.CheckReduction.divergenceCheck)]
  let mut sharedCertificates : Nat := 0
  for ci in (← (← Lean.getEnv).getLocalConstantInfos) do
    let .thmInfo info := ci.toConstantInfo | continue
    unless info.name.toString.contains "lynth_interval_cert" do continue
    let some (_, lhs, _) := info.type.eq? | continue
    for (checker, theoremName) in sharedLemmas do
      unless lhs.isAppOf checker do continue
      unless info.value.getAppFn.isConstOf theoremName do
        throwError "Certificate {info.name} did not use the shared kernel lemma"
      sharedCertificates := sharedCertificates + 1
  unless sharedCertificates ≥ 4 do
    throwError "Expected independent certificates using the shared kernel lemmas"
