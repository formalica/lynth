# Internal CDCL proofs

These modules port the supporting lemmas supplied in
`730EE9CC-58A4-4D1B-854C-BD53C92733A9.zip`. The supplied complete proof checked
with Lean and Mathlib 4.34 before the port.

The 41 modules follow the supplied proof order. Each imports its predecessor
with private package access, preserving the original available lemmas and
instances. All supporting declarations remain private. `Lynth.Sat.Verified`
imports `Correctness` and proves the original `cdcl_correct` and
`cdcl_fuel_suffices` statements. Consumers continue to use `import Lynth`.

The module port required explicit uses of `Watch.scanGo.eq_def` in the two
scan induction proofs and explicit implicit parameters in four helper
statements to satisfy the project's `relaxedAutoImplicit = false` setting.
The supplied SAT-soundness helper was made private.

`Syntax.lean`, `Solver.lean`, `Watch.lean`, and `Cdcl.lean` are byte-for-byte
unchanged. In `Verified.lean`, only the two axiom declarations, their proofs,
the private proof import, and explanatory comments changed. Its executable
definitions and both target statements are unchanged.

Compilation completed with:

```sh
lake build Lynth.Sat.Compile Lynth.FinSearch.Procedure \
  Lynth.FinSearch.ListInfer Lynth.Meta.Procedure Lynth.Frontend Lynth
```

Tests and benchmarks were not run for this port.
