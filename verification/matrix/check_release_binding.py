#!/usr/bin/env python3
"""Compare the numerical verifier's pinned inputs with this release's Lean files."""

import argparse
import json
from pathlib import Path

from backends import binding
from verify_bdd import INPUTS, SCHEMA, code_fingerprint, job_signature, make_jobs

REPO = Path(__file__).resolve().parents[2]


def release_path(label):
    manifest_paths = {
        "BDD_COMPUTATIONS.json": "BDD_COMPUTATIONS.json",
        "ExpandedMatrixRegistry.json": "data/matrix-ranks/ExpandedMatrixRegistry.json",
    }
    if label in manifest_paths:
        return REPO / manifest_paths[label]

    library = REPO / "BDdGLeanFormalization"
    if label == "ArchivedCubicData.lean":
        return library / "Trivector" / label
    if label == "PureConeArchivedData.lean":
        return library / label

    general = library / "GeneralDegree"
    if label.startswith("ArchivedMatrices/"):
        return general / label
    return general / "CubicAlternative" / "PacketData" / label


def check_report(path, jobs, blobs):
    report = json.loads(path.read_bytes())
    fingerprint = code_fingerprint()
    binding.require(
        report["schema"] == SCHEMA
        and report["pinned_commit"] == binding.COMMIT
        and report["verifier_sha256"] == fingerprint
        and report["source_binding"] == blobs
        and report["reviewed_semantic_blobs"] == binding.SEMANTIC_BLOBS,
        "Report belongs to a different verifier or matrix registry",
    )
    assertions = report["assertions"]
    by_id = {row["id"]: row for row in assertions}
    required = {entry["id"] for job in jobs for entry in job["entries"]}
    binding.require(
        len(assertions) == len(by_id) == len(required) and by_id.keys() == required,
        "Report does not enumerate every required matrix exactly once",
    )
    for job in jobs:
        signature = job_signature(fingerprint, job)
        for entry in job["entries"]:
            row = by_id[entry["id"]]
            binding.require(
                all(row[key] == value for key, value in entry.items())
                and row["job"] == job["id"] and row["signature"] == signature,
                f"Report metadata mismatch for {entry['id']}",
            )
            rank = row["rank_lower_bound"]
            binding.require(
                row["status"] == "pass" and type(rank) is int
                and entry["target"] <= rank <= min(entry["rows"], entry["columns"]),
                f"Report does not give a passing rank for {entry['id']}",
            )
    binding.require(
        report["all_required_ranks_pass"] is True
        and report["required_count"] == report["verified_count"] == len(required),
        "Report has an inconsistent completion summary",
    )
    print(f"Report matches all {len(required)} assertions. This check compares metadata and recorded results.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="also check a completed run report against the registry")
    args = parser.parse_args()
    original, archived, seeds, blobs = binding.validate(INPUTS)
    jobs = make_jobs(original, archived, seeds)
    paths = {release_path(label): digest for label, digest in blobs.items()}
    paths.update({REPO / name: digest for name, digest in binding.SEMANTIC_BLOBS.items()})
    for path, digest in paths.items():
        # The pinned Git blobs use LF. Git on Windows can check out release source with CRLF.
        content = path.read_bytes().replace(b"\r\n", b"\n")
        binding.require(binding.blob(content) == digest, f"Release binding mismatch: {path.relative_to(REPO)}")
    print(f"Release binding PASS: {len(paths)} files match the pinned manifests, data, and Lean definitions.")
    if args.report is not None:
        check_report(args.report, jobs, blobs)


if __name__ == "__main__":
    main()
