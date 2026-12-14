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


V2_BLOBS = {
    "BDdGLeanFormalization/PureConeArchivedData.lean": "4b48e8c234fe59a1af9dd89740aacd9fc878ac34",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds00.lean": "ef89ecd3b97f48a64a393ed4557bb8f5ac50fa06",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds01.lean": "43fc1ecbb7a81b82af80fe262c53f946e8fca696",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds02.lean": "98bf96c38b3efbbce554fb7b57c544249fcc7431",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds03.lean": "f885f12628135f3f0b0a89a9487e587fcf07bf65",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds04.lean": "691a89add4ba9ad9525f4a24cd5c0f1f99862efd",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds05.lean": "9e259f6db6712d51131df393928256629a78ad55",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Seeds06.lean": "f860dde0ec865d287926f1f39a6314d372ed9ffb",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/SeedData.lean": "9d63977a17c0b4d4109e08e1c46fbd93c603d058",
    "BDdGLeanFormalization/PureConeArchived.lean": "080e9097320b5002a76d7dfd5035638388563f81",
    "BDdGLeanFormalization/GeneralDegree/FiniteCompletion.lean": "96542c14ef4b428106d643220c4ec7927eaf6d2e",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/SeedLiteral.lean": "ade5ffe0bd151b453e896e0bdc965b354f18daad",
    "BDdGLeanFormalization/GeneralDegree/CubicAlternative/PacketData/Types.lean": "26682216265e24da740305e305e85b985fc9689d"
}


def pinned_layout(paths):
    """Undo the v2 module split in memory for comparison with the original Git blobs."""
    files = {path: path.read_bytes().replace(b"\r\n", b"\n") for path in paths}
    packet = release_path("SeedData.lean").parent
    for name in ("SeedLiteral.lean", "Types.lean"):
        path = packet / name
        files[path] = path.read_bytes().replace(b"\r\n", b"\n")
    # Pin every refactored file as a whole before moving any declarations.
    for name, digest in V2_BLOBS.items():
        path = REPO / name
        binding.require(binding.blob(files[path]) == digest, f"v2 source mismatch: {name}")

    for i in range(7):
        path = packet / f"Seeds{i:02}.lean"
        files[path] = files[path].replace(b"PacketData.SeedLiteral\n",
                                          b"PacketData.Types\n\nimport Mathlib.Tactic\n", 1)
    seed = packet / "SeedData.lean"
    base, moved = files[seed].split(b"\nnamespace BDD.GeneralDegree\n")
    files[seed] = base.replace(b"\nnamespace ", b"\nimport Mathlib.Tactic\n\nnamespace ", 1)
    ids = moved[moved.index(b"/-- Seed IDs"):moved.index(b"\nend\n")]
    completion = REPO / "BDdGLeanFormalization/GeneralDegree/FiniteCompletion.lean"
    anchor = b"/-- The fixed extended"
    files[completion] = files[completion].replace(anchor, ids.replace(b"List Nat", "List ℕ".encode()) + b"\n" + anchor, 1)

    data = release_path("PureConeArchivedData.lean")
    cone = data.with_name("PureConeArchived.lean")
    start = files[data].index(b"def openStates")
    end = files[data].index(b"end\nend PureCone.Archived", start)
    moved = files[data][start:end].replace(b"Nat", "ℕ".encode())
    files[data] = files[data][:start] + files[data][end:]
    split = moved.index(b"def ordinaryData")
    for anchor, body in [(b"abbrev OpenConeKey", moved[:split]), (b"abbrev ordinaryBlocks", moved[split:])]:
        files[cone] = files[cone].replace(anchor, body + anchor, 1)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="also check a completed run report against the registry")
    args = parser.parse_args()
    original, archived, seeds, blobs = binding.validate(INPUTS)
    jobs = make_jobs(original, archived, seeds)
    paths = {release_path(label): digest for label, digest in blobs.items()}
    paths.update({REPO / name: digest for name, digest in binding.SEMANTIC_BLOBS.items()})
    files = pinned_layout(paths)
    for path, digest in paths.items():
        content = files[path]
        binding.require(binding.blob(content) == digest, f"Release binding mismatch: {path.relative_to(REPO)}")
    print(f"Release binding PASS: {len(paths)} files in the original layout match the pinned manifests, data, and Lean definitions.")
    if args.report is not None:
        check_report(args.report, jobs, blobs)


if __name__ == "__main__":
    main()
