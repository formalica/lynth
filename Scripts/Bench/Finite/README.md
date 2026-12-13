Run `lake env lean --run Scripts/Bench/Finite/Bench.lean` after building
`Lynth`. The benchmark constructs a shared XOR chain, emits its CNF, and
solves it with the existing CDCL engine. Each gate refers to an earlier wire
and the same primary input. Construction, encoding, and solving use separate
non-inlined IO stages so pure computation cannot move across the timers.

One run on 2026-10-24, in milliseconds:

| Nodes | Clauses | Construction | Encoding | SAT solving |
|---:|---:|---:|---:|---:|
| 1,024 | 4,097 | 0 | 3 | 70 |
| 4,096 | 16,385 | 1 | 12 | 305 |
| 16,384 | 65,537 | 15 | 50 | 1,323 |
| 65,536 | 262,145 | 28 | 225 | 5,770 |

All four instances returned SAT. Clauses are exactly `4 * nodes + 1` for
this benchmark. Times include interpreter overhead in the benchmark driver
and vary with machine load; sub-millisecond results round down to zero.

This is an easy SAT family measuring graph storage and clause emission. It
does not measure hard puzzle search, Lean expression reification, generated
proof checking, arithmetic bit-blasting, large quantifier expansions, or
reachability. Those require separate measurements on the unchanged corpus.

`Compositions.py` generates fresh scalar expressions from a seed, then compares
the generated solvers with an independent exhaustive Python interpretation.
It combines metadata lookups, arithmetic, conditionals, powers, and natural
bit operations. Signed division uses Lean's Euclidean remainder convention.
Each expression is checked with two metadata tables, all their attainable
targets, and an unattainable target. Generated Lean files use ordinary
`import Lynth` and the default heartbeat budget.

For example, run
`python3 Scripts/Bench/Finite/Compositions.py --seed 19 --count 16 --depth 3 --output /tmp/compositions.lean`,
then `lake env lean /tmp/compositions.lean`. Change the seed and depth to
exercise different compositions. This is a bounded sample of scalar syntax;
it does not establish completeness for all finite Lean programs.

After `lake build Lynth`, run
`python3 Scripts/Bench/Finite/MetaCorpus.py --output /tmp/lynth-meta-corpus`
to check the Meta corpus. Its default root is `TestFailures/FinDomain/Meta`;
the scan is recursive and includes `Meta/Grilops`. The report includes an
overall count and separate directory counts, source hashes, and complete
Lean logs. Each file runs without additional Lean flags, preserving its own
heartbeat and recursion settings. The default external timeout is 60 seconds
with four workers; timed-out process groups are stopped together.
The runner exits nonzero if any fixture fails or times out.
