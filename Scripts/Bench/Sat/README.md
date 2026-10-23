Native SAT benchmarks use the existing `Lynth` library and ordinary `import Lynth`.
They do not extract the solver or add another implementation.

Build the library, then run:

```sh
lake build Lynth
python3 Scripts/Bench/Sat/run.py --json /tmp/sat-results.json
python3 Scripts/Bench/Sat/run.py --case php-8-7 --fuzz 10000
python3 Scripts/Bench/Sat/run.py --file /path/to/instance.cnf
python3 Scripts/Bench/Sat/run.py --generated
python3 Scripts/Bench/Sat/run.py --representations
python3 Scripts/Bench/Sat/run.py --case php-7-6 --traces
```

The runner compiles `Bench.lean` to a native executable in a temporary directory
and links the project's native libraries. It generates unit, high-fanout,
implication-chain, long-clause, and pigeonhole inputs. No external dataset or
network access is required. `--file` accepts additional DIMACS inputs.
`--case sudoku9` and `--case sudoku9-hard` use standard pairwise Sudoku CNFs.

Each case runs four times. The first run warms allocations and caches; the
reported median uses the remaining three. Timings include preprocessing, search,
SAT model checking, and trace construction. Input parsing, imports, compilation,
printing, and destruction of the returned result are outside the timed region.
The default fuel is 1,000,000 and the restart interval is 100. Unknown is printed
explicitly and must not be interpreted as UNSAT. Timings are exploratory, not
wall-clock assertions in the unit tests.

`--fuzz N` compares ten fuel budgets per formula against exhaustive model
enumeration over 4–8 variables. It uses high PRNG bits for variable and polarity
choices. An incorrect verdict exits with an error; insufficient fuel is counted
separately. This oracle does not rely on Lynth's correctness axioms or DPLL.
`--traces` separately checks every learning event against input clauses and
earlier validated events. Trace-checking time is excluded from solve timings.

`--representations` compares specialized updates over `Array Int`, `Array Int64`,
and `Array Int32`, plus phase updates over `Array Nat` and `ByteArray`. Its output
uses microseconds. It is a storage experiment, not another solver.

`--generated` compiles the two existing FinDomain Meta test modules to native
objects and times their actual synthesized coloring and Sudoku functions.
These timings include encoding, solving, and decoding, and use microseconds.
For function-valued answers, decoding here constructs the returned function;
the benchmark does not enumerate all its cells. `--json` also supports the
generated-function and representation modes.

The recorded comparison and representation choice are in [RESULTS.md](RESULTS.md).

For before/after measurements, preserve the original native library before
rebuilding and pass its path with `--library`. The benchmark uses stable public
solver entry points rather than solver-state internals. Both versions must have
compatible Lean toolchains and dependencies. Run versions sequentially on the
same machine. Keep the resulting JSON with the compiler version and machine
description when comparing changes.

The FinDomain tests, including `Test.FinDomain.Meta`, additionally exercise the
encoder, decoder, generated solver functions, and correctness-proof interface.
They should pass with their existing heartbeat limits after solver changes.
