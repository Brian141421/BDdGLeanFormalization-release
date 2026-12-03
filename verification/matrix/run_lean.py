#!/usr/bin/env python3
"""Run the compiled Lean rank computations against the pinned 387-case registry."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import re
import subprocess
import sys
import time

from verify_bdd import (
    COUNTS, FAMILIES, INPUTS, ROOT, SCHEMA, atomic_json, b, ensure_source,
    exclusive_lock, job_signature, load_records, make_jobs, open_db, require,
    select_jobs, source_hash, store_result,
)


def run_job(exe, state, job, signature):
    started = time.monotonic()
    work = state / "jobs" / job["id"]
    work.mkdir(parents=True, exist_ok=True)
    spec = work / "job.json"
    atomic_json(spec, job)
    source = ensure_source(job)
    log = work / "lean.log"
    with log.open("w", encoding="utf-8") as output:
        subprocess.run([exe, spec, source], stdout=output, stderr=subprocess.STDOUT, check=True)
    expected = {entry["id"]: entry for entry in job["entries"]}
    results = {}
    for line in log.read_text(encoding="utf-8").splitlines():
        if line.startswith("RANK "):
            match = re.fullmatch(r"RANK (\S+) (\d+)", line)
            require(match is not None, "malformed Lean rank output")
            rank_id, rank_string = match.groups()
            require(rank_id in expected and rank_id not in results, "unexpected Lean rank ID")
            rank = int(rank_string)
            require(rank >= expected[rank_id]["target"], "Lean rank below target")
            results[rank_id] = {**expected[rank_id], "rank_lower_bound": rank, "status": "pass"}
    require(results.keys() == expected.keys(), "missing Lean rank output")
    ensure_source(job)
    return {
        "schema": SCHEMA, "commit": b.COMMIT, "job": job["id"], "signature": signature,
        "engine": "compiled-lean", "seconds": time.monotonic() - started,
        "assertions": list(results.values()),
    }


def coverage(db, jobs, fingerprint, bindings, state, exe_digest):
    records = load_records(db, jobs, fingerprint)
    assertions = [records.get(e["id"], {**e, "status": "pending"})
                  for j in jobs for e in j["entries"]]
    counts = Counter(r["family"] for r in records.values() if r["status"] == "pass")
    passed = counts.total()
    atomic_json(state / "report.json", {
        "engine": "compiled-lean", "executable_sha256": exe_digest,
        "pinned_commit": b.COMMIT, "required_count": 387, "verified_count": passed,
        "all_required_ranks_pass": passed == 387, "source_binding": bindings,
        "assertions": assertions,
    })
    for family in FAMILIES:
        print(f"{family:9} {counts[family]:3}/{COUNTS[family]:3} passed")
    print(f"Compiled Lean rank coverage {passed}/387. Report {state / 'report.json'}", flush=True)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("list", "run", "status"))
    parser.add_argument("--family", choices=FAMILIES, action="append")
    parser.add_argument("--id", action="append", help="job or assertion ID, repeatable")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--state", type=Path, default=ROOT / "verification_state_lean")
    parser.add_argument("--exe", type=Path,
                        default=ROOT.parents[1] / ".lake/build/bin" /
                        ("leanMatrixReplay.exe" if sys.platform == "win32" else "leanMatrixReplay"))
    args = parser.parse_args()
    require(args.workers > 0 and not sys.flags.optimize, "use a positive worker count and omit -O")
    originals, archives, seeds, bindings = b.validate(INPUTS)
    jobs = make_jobs(originals, archives, seeds)
    for job in jobs:
        for entry in job["entries"]:
            entry.setdefault("order", 0)
        job["entries"].sort(key=lambda entry: entry["order"])
    selected = select_jobs(jobs, args)
    if args.command == "list":
        for job in selected:
            for a in job["entries"]:
                print(f"{a['id']:29} {a['family']:9} GF({a['prime']}) "
                      f"{a['rows']} x {a['columns']}, rank >= {a['target']}")
        return 0
    exe = args.exe.resolve()
    require(exe.is_file(), f"build the executable with lake build leanMatrixReplay ({exe})")
    digest = source_hash(exe)
    fingerprint = f"compiled-lean-rank-v1:{digest}:{source_hash(Path(__file__))}"
    state = args.state.resolve()
    with exclusive_lock(state / "run.lock"), open_db(state, fingerprint) as db:
        records = load_records(db, jobs, fingerprint)
        if args.command == "run":
            pending = [j for j in selected if any(e["id"] not in records for e in j["entries"])]
            pending.sort(key=lambda j: max(e["rows"] * e["columns"] for e in j["entries"]))
            print(f"Source binding passed. Running {len(pending)} compiled Lean jobs.", flush=True)
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                futures = {
                    pool.submit(run_job, exe, state, job, job_signature(fingerprint, job)): job
                    for job in pending
                }
                try:
                    for future in as_completed(futures):
                        job = futures[future]
                        try:
                            result = future.result()
                            store_result(db, result, job, job_signature(fingerprint, job))
                            print(f"{job['id']} PASS ({result['seconds']:.2f}s)", flush=True)
                        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as err:
                            print(f"{job['id']} FAILED ({err}). See "
                                  f"{state / 'jobs' / job['id'] / 'lean.log'}", flush=True)
                finally:
                    for future in futures:
                        future.cancel()
        records = coverage(db, jobs, fingerprint, bindings, state, digest)
        if args.command == "run":
            return 0 if all(e["id"] in records for j in selected for e in j["entries"]) else 2
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, ValueError) as err:
        sys.exit(str(err))
