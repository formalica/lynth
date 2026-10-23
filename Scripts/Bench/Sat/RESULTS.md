Native measurements on Lean 4.34.0, AMD EPYC-Genoa x86-64. Baseline commit: `68167b7f471d15d7588e70661cddfeb36b35992d`.

The original native library was frozen before editing. Both versions use the same current benchmark harness, dependencies, inputs, fuel 1,000,000, restart interval 100, and empty branching preference. Four solves run per case; the table uses the median of the last three. Versions ran sequentially without a concurrent test build. Raw measurements are in [results](results/). Host load and allocation effects still cause variation; these are exploratory measurements, not CI time limits.

| Core case | Before (ms) | After (ms) | Before / after |
|---|---:|---:|---:|
| units-16000 | 7.988 | 8.687 | 0.9× |
| fanout-16000 | 264.500 | 16.435 | 16.1× |
| chain-16000 | 150.605 | 17.961 | 8.4× |
| long-16000 | 913.339 | 9.614 | 95.0× |
| php-7-6 | 171.767 | 20.010 | 8.6× |
| php-8-7 | 7654.794 | 496.204 | 15.4× |
| sudoku9 | 5.276 | 4.937 | 1.1× |
| sudoku9-hard | 11.994 | 12.818 | 0.9× |

The unit-only and small Sudoku cases are approximately flat; the changes target pathological preprocessing and larger conflict-heavy searches. Learned clauses on PHP(8,7) fell from 9,903 to 4,446 after the VMTF and learned-watch ordering fixes.

The generated-function benchmark compiles the existing FinDomain Meta definitions and applies their synthesized functions to the same inputs in both versions. It includes encoding, search, and construction of the decoded output function; it does not enumerate every cell of that returned function. The Meta objects call the stable `runSolver` entry point, which is provided by the selected native library.

| Generated function | Before (ms) | After (ms) | Before / after |
|---|---:|---:|---:|
| coloring-odd-wheel | 0.454 | 0.167 | 2.7× |
| sudoku-inkala | 647.135 | 14.015 | 46.2× |

The total wrapper now retains the first deciding result. Its existence bound appears only in erased proofs, so native execution neither evaluates `Nat.find` nor reruns the successful SAT call. The recursive search step is specialized; generated C calls the fuel schedule directly without a per-level function closure.

The representation experiment updates 100,000 literals for 16 rounds. Warm median microseconds were:

| Storage experiment | Microseconds |
|---|---:|
| Int | 9954 |
| Int64 | 23734 |
| Int32 | 7694 |
| phaseNat | 8000 |
| phaseByte | 9610 |

`Array Int64` was about twice as slow as `Array Int` in this update test because fixed-width values require heap boxes in polymorphic arrays. `Int32` gave a smaller scalar-loop improvement, without evidence justifying a solver-wide bounded representation and conversion layer. The solver therefore retains one implementation with arbitrary-precision `Int` literals and `Nat` indices/counters, which already have efficient small-value representations. No size cutoff or separate solver/proof was added.

Assignments and saved phases use `ByteArray` values 0–3: one byte per variable instead of one machine-word slot. The phase microbenchmark is noisy and does not establish a universal speedup by itself. Packed storage was retained alongside direct Boolean literal predicates after checking native solver workloads. Other counters remain `Nat`, avoiding overflow assumptions in generated functions over unrestricted inputs.

Validation: `lake build Test`, including FinDomain and its Meta generated-function tests, passed with the existing heartbeat limits. Native fuzzing checked 200,000 solver runs across ten fuel budgets per small formula against exhaustive enumeration: zero incorrect verdicts; all 20,000 formulas decided at fuel 1,000. The 53,960 unknown answers occurred at smaller budgets. All 5,100 recorded learning events across the eight core benchmark cases passed chronological trace checking. This validates learning events, not a complete UNSAT certificate.

The solver correctness and eventual-decision axioms remain explicit pending the formal proof campaign. These optimizations add no solver axioms and do not establish full CDCL correctness. No standalone solver package was created.
