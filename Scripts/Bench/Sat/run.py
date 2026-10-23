#!/usr/bin/env python3
"""Build a native SAT benchmark against Lynth and generate reproducible inputs."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]


def fixtures(directory):
    def write(name, n, clauses):
        path = directory / f"{name}.cnf"
        path.write_text(f"p cnf {n} {len(clauses)}\n" + "".join(
            " ".join(map(str, clause)) + " 0\n" for clause in clauses))
        return path

    paths = {}
    for n in (4000, 8000, 16000):
        paths[f"units-{n}"] = write(f"units-{n}", n, [[i] for i in range(1, n + 1)])
        paths[f"fanout-{n}"] = write(f"fanout-{n}", n + 1, [[1, i] for i in range(2, n + 2)])
        paths[f"chain-{n}"] = write(f"chain-{n}", n, [[1]] + [[-i, i + 1] for i in range(1, n)])
        paths[f"long-{n}"] = write(f"long-{n}", n, [list(range(1, n + 1))])
    for holes in (5, 6, 7):
        var = lambda p, h: p * holes + h + 1
        clauses = [[var(p, h) for h in range(holes)] for p in range(holes + 1)]
        clauses += [[-var(p, h), -var(q, h)] for h in range(holes)
                    for p in range(holes + 1) for q in range(p + 1, holes + 1)]
        name = f"php-{holes + 1}-{holes}"
        paths[name] = write(name, (holes + 1) * holes, clauses)
    def sudoku(name, grid):
        var = lambda r, c, d: (r * 9 + c) * 9 + d + 1
        groups = [[var(r, c, d) for d in range(9)] for r in range(9) for c in range(9)]
        groups += [[var(r, c, d) for c in range(9)] for r in range(9) for d in range(9)]
        groups += [[var(r, c, d) for r in range(9)] for c in range(9) for d in range(9)]
        groups += [[var(br * 3 + r, bc * 3 + c, d) for r in range(3) for c in range(3)]
                   for br in range(3) for bc in range(3) for d in range(9)]
        clauses = []
        for group in groups:
            clauses.append(group)
            clauses += [[-x, -y] for i, x in enumerate(group) for y in group[i + 1:]]
        clauses += [[var(r, c, int(grid[r][c]) - 1)] for r in range(9) for c in range(9)
                    if grid[r][c] != "0"]
        paths[name] = write(name, 729, clauses)
    sudoku("sudoku9", ["530070000", "600195000", "098000060", "800060003", "400803001",
                       "700020006", "060000280", "000419005", "000080079"])
    sudoku("sudoku9-hard", ["800000000", "003600000", "070090200", "050007000", "000045700",
                            "000100030", "001000068", "008500010", "090000400"])
    return paths


def build(directory, library, representations=False, generated=False, traces=False):
    source_name = ("Traces.lean" if traces else "Generated.lean" if generated
                   else "Representations.lean" if representations else "Bench.lean")
    source = ROOT / "Scripts/Bench/Sat" / source_name
    objects = []
    if generated:
        modules = ["Test.FinDomain.Meta.ThreeColoring", "Test.FinDomain.Meta.Sudoku9Inkala"]
        subprocess.run(["lake", "build"] + [m + ":c.o" for m in modules], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
        for module in modules:
            stem = ROOT / ".lake/build/ir" / (module.replace(".", "/") + ".c.o")
            objects.append(stem if stem.exists() else Path(str(stem) + ".export"))
    cfile = directory / "Bench.c"
    binary = directory / "satbench"
    subprocess.run(["lake", "env", "lean", "-c", str(cfile), str(source)], cwd=ROOT, check=True)
    libs = [library] + sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lib*.so"))
    subprocess.run(["lake", "env", "leanc", "-O3", "-o", str(binary), str(cfile)]
                   + [str(p) for p in objects + libs]
                   + ["-Wl,-rpath," + str(p.parent) for p in libs], cwd=ROOT, check=True)
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", action="append", help="Generated case name, repeatable")
    parser.add_argument("--file", type=Path, action="append", default=[], help="Additional DIMACS input")
    parser.add_argument("--fuel", type=int, default=1000000)
    parser.add_argument("--timeout", type=float, default=120)
    parser.add_argument("--fuzz", type=int, help="Exhaustively check this many small random formulas")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--representations", action="store_true", help="Compare native numeric storage")
    mode.add_argument("--generated", action="store_true", help="Time synthesized FinDomain solver functions")
    parser.add_argument("--traces", action="store_true", help="Also check learning traces chronologically")
    parser.add_argument("--library", type=Path, default=ROOT / ".lake/build/lib/liblynth_Lynth.so",
                        help="Use a frozen pre-change native library for comparisons")
    parser.add_argument("--json", type=Path, help="Save raw timings and warm-run medians")
    args = parser.parse_args()
    if args.fuel < 0:
        parser.error("fuel must be nonnegative")
    with tempfile.TemporaryDirectory(prefix="lynth-sat-bench-") as tmp:
        directory = Path(tmp)
        paths = fixtures(directory)
        selected = args.case or ["units-16000", "fanout-16000", "chain-16000", "long-16000", "php-7-6"]
        unknown = set(selected) - paths.keys()
        if unknown:
            parser.error(f"Unknown cases {sorted(unknown)}; available: {sorted(paths)}")
        binary = build(directory, args.library.resolve(), args.representations, args.generated)
        if args.representations or args.generated:
            result = subprocess.run(["lake", "env", str(binary)], cwd=ROOT, check=True,
                                    capture_output=True, text=True, timeout=args.timeout)
            print(result.stdout, end="", flush=True)
            if args.json:
                groups = {}
                for line in result.stdout.splitlines():
                    row = line.split(",")
                    if args.generated and row[0] == "generated":
                        groups.setdefault(row[1], []).append(int(row[3]))
                    elif args.representations and row[0] == "representation":
                        groups.setdefault(row[2], []).append(int(row[3]))
                args.json.write_text(json.dumps({"units": "microseconds", "results": [
                    {"case": name, "microseconds": times,
                     "warm_median_us": statistics.median(times[1:])}
                    for name, times in groups.items()]}, indent=2) + "\n")
            return
        results = []
        commands = [(name, [str(args.fuel), str(paths[name])]) for name in selected]
        commands += [(p.name, [str(args.fuel), str(p.resolve())]) for p in args.file]
        if args.fuzz:
            commands.append(("fuzz", ["fuzz", str(args.fuzz)]))
        for name, arguments in commands:
            result = subprocess.run(["lake", "env", str(binary)] + arguments,
                                    cwd=ROOT, capture_output=True, text=True, timeout=args.timeout, check=True)
            print(result.stdout, end="", flush=True)
            rows = [line.split(",") for line in result.stdout.splitlines() if line.startswith("full,")]
            if rows:
                times = [float(row[-1]) for row in rows]
                entry = {"case": name, "variables": int(rows[-1][3]), "clauses": int(rows[-1][4]),
                         "verdict": rows[-1][6], "learnt": int(rows[-1][7]), "restarts": int(rows[-1][8]),
                         "milliseconds": times, "warm_median_ms": statistics.median(times[1:])}
                expected = "UNSAT" if name.startswith("php-") else "SAT"
                if name in paths and entry["verdict"] not in (expected, "UNKNOWN"):
                    raise RuntimeError(f"{name}: expected {expected}, got {entry['verdict']}")
                results.append(entry)
                print(f"median,{name},{entry['warm_median_ms']:.3f} ms", flush=True)
        if args.traces:
            inputs = [str(paths[name]) for name in selected] + [str(p.resolve()) for p in args.file]
            trace_binary = build(directory, args.library.resolve(), traces=True)
            subprocess.run(["lake", "env", str(trace_binary)] + inputs,
                           cwd=ROOT, check=True, timeout=args.timeout)
        if args.json:
            args.json.write_text(json.dumps({"fuel": args.fuel, "results": results}, indent=2) + "\n")


if __name__ == "__main__":
    main()
