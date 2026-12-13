#!/usr/bin/env python3
"""Run every Meta fixture recursively, including Meta/Grilops."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


PROJECT = Path(__file__).resolve().parents[3]
LEAN_ERROR = re.compile(r": error(?:\([^)]*\))?:")


def run(path: Path, root: Path, output: Path, limit: float) -> dict:
    relative = path.relative_to(root)
    group = "/".join((root.name, *relative.parent.parts))
    log = output / "logs" / (str(relative).replace("/", "__") + ".log")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    start = time.monotonic()
    timed_out = False
    with log.open("w") as stream:
        process = subprocess.Popen(
            ["lake", "env", "lean", str(path)], cwd=PROJECT,
            stdout=stream, stderr=subprocess.STDOUT, start_new_session=True,
        )
        try:
            code = process.wait(timeout=limit)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            code = process.wait()
    text = log.read_text(errors="replace")
    admitted = "declaration uses `sorry`" in text or "declaration uses 'sorry'" in text
    changed = hashlib.sha256(path.read_bytes()).hexdigest() != digest
    status = "timeout" if timed_out else "pass" if code == 0 and not admitted and not changed else "fail"
    return {
        "path": str(path), "group": group, "status": status,
        "returncode": code, "seconds": round(time.monotonic() - start, 3),
        "source_sha256": digest, "fixture_changed": changed,
        "sorry_warning": admitted, "log": str(log),
        "errors": [line for line in text.splitlines() if LEAN_ERROR.search(line)][:4],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=PROJECT / "TestFailures/FinDomain/Meta")
    parser.add_argument("--output", type=Path, default=Path("/tmp/lynth-meta-corpus"))
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    if args.workers < 1 or not 0 < args.timeout < float("inf"):
        parser.error("workers and timeout must be positive and finite")
    root = args.root.resolve()
    files = sorted(root.rglob("*.lean"))
    if not files:
        parser.error(f"no Lean fixtures below {root}")
    output = args.output.resolve()
    (output / "logs").mkdir(parents=True, exist_ok=True)
    print(json.dumps({"root": str(root), "files": len(files), "workers": args.workers,
                      "external_timeout": args.timeout}), flush=True)
    results = []
    with (output / "results.jsonl").open("w") as journal:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = [pool.submit(run, path, root, output, args.timeout) for path in files]
            for future in as_completed(futures):
                result = future.result()
                results.append(result)
                journal.write(json.dumps(result) + "\n")
                journal.flush()
                print(json.dumps({key: result[key] for key in ["path", "status", "seconds"]}), flush=True)
    results.sort(key=lambda result: result["path"])
    statuses = ["pass", "fail", "timeout"]
    summary = {"overall": {status: sum(r["status"] == status for r in results) for status in statuses}}
    for group in sorted({result["group"] for result in results}):
        summary[group] = {status: sum(r["group"] == group and r["status"] == status for r in results)
                          for status in statuses}
    (output / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({"summary": summary, "output": str(output)}), flush=True)
    if any(result["status"] != "pass" for result in results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
