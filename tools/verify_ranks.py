"""Run the eight Lean checks used in checkAllRanks, in sequence."""
import argparse
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    "rectangles": (2, ["lake", "env", "lean", "--run", "tools/MatrixCheckIntegrationAudit.lean"]),
    "direct": (20, ["lake", "env", "lean", "--run", "tools/CheckDirectBinaryArchive.lean"]),
    "ordinary": (59, ["lake", "exe", "checkOrdinaryBinaryArchive"]),
    "mixed": (55, ["lake", "exe", "checkMixedBinaryArchive"]),
    "cones": (23, ["lake", "exe", "checkConeBinaryArchive"]),
    "seeds": (48, ["lake", "exe", "checkSeedBinaryArchive"]),
    "cyclic": (59, [sys.executable, "tools/check_cyclic_archive.py"]),
    "nested": (121, [sys.executable, "tools/check_nested_archive.py"]),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", action="append", choices=GROUPS,
                        help="run only this group (repeatable, defaults to all)")
    parser.add_argument("--list", action="store_true", help="print commands without running")
    args = parser.parse_args()
    passed = 0
    start = time.monotonic()
    for name, (count, command) in GROUPS.items():
        if args.group and name not in args.group:
            continue
        print(f"[{name}] {subprocess.list2cmdline(command)}", flush=True)
        if args.list:
            continue
        before = time.monotonic()
        result = subprocess.run(command, cwd=ROOT)
        if result.returncode:
            print(f"{name} failed (exit {result.returncode}). Stopping.", file=sys.stderr)
            return 1
        passed += count
        print(f"{name} passed ({count} assertions, {time.monotonic()-before:.1f} s)", flush=True)
    if not args.list:
        print(f"Lean rank coverage {passed}/387 in this run ({time.monotonic()-start:.1f} s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
