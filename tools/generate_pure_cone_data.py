#!/usr/bin/env python3
"""Generate Lean's packed frames from the PureCone starter's witnesses.json."""
import argparse
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--output", type=Path, default=Path(
        "BDdGLeanFormalization/PureConeArchivedData.lean"))
    args = parser.parse_args()
    raw = args.witnesses.read_bytes()
    root = Path(__file__).resolve().parent.parent
    manifest = json.loads((root / "BDD_COMPUTATIONS.json").read_text())
    expected = {tuple(row["key"]): row for row in manifest["entries"]
                if row["group"] == "pure_cone_auxiliary"}
    assert {r["data_sha256"] for r in expected.values()} == {hashlib.sha256(raw).hexdigest()}
    records = {(row["q"], row["h"]): row for row in json.loads(raw)}
    lines = ["module", "", "namespace PureCone.Archived", "", "@[expose] public section", "",
             "/-! Generated from the original PureCone witness archive. -/", ""]
    definitions = []
    for (q, h), metadata in sorted(expected.items()):
        record = records[q, h]
        assert (record["rows"], record["columns"]) == (metadata["rows"], metadata["columns"])
        name = f"packed_{q}_{h}"
        definitions.append((q, h, name))
        lines.append(f"def {name} : Array (Bool × Array Nat) := #[")
        for label, frame in record["frames"]:
            assert label in ("A", "pair")
            assert len(frame) == q - 2 + (label == "pair")
            assert all(0 <= word < (1 << (q + h - 1)) and word % (1 << len(frame)) == 1 << row
                       for row, word in enumerate(frame))
            words = ", ".join(map(str, frame))
            lines.append(f"  ({str(label == 'pair').lower()}, #[{words}]),")
        lines.extend(["]", ""])
    lines.extend(["def packed : Nat → Nat → Array (Bool × Array Nat)"])
    lines.extend(f"  | {q}, {h} => {name}" for q, h, name in definitions)
    lines.extend(["  | _, _ => #[]", "", "end", "end PureCone.Archived", ""])
    args.output.write_text("\n".join(lines))


if __name__ == "__main__":
    main()
