#!/usr/bin/env python3
"""Check the replay archive checksums and stream the records to Lean."""

import gzip
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHUNK_SIZE = 1024 * 1024


def verified_archives():
    manifest = ROOT / "data/release-replay/SHA256SUMS"
    archives = []
    for line in manifest.read_text(encoding="ascii").splitlines():
        expected, filename = line.split()
        archive = ROOT / filename
        digest = hashlib.sha256()
        with archive.open("rb") as source:
            for chunk in iter(lambda: source.read(CHUNK_SIZE), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"Checksum mismatch: {filename}")
        print(f"{filename}: OK", flush=True)
        archives.append(archive)
    return archives


def run_replay(archives):
    command = ["lake", "env", "lean", "--run", "tools/CheckMarkedArchive.lean", "--verify-release"]
    print("Launching the Lean checker with", " ".join(command), flush=True)
    with subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE) as checker:
        try:
            with checker.stdin as stream:
                for archive in archives:
                    with gzip.open(archive, "rb") as source:
                        shutil.copyfileobj(source, stream, length=CHUNK_SIZE)
        except BrokenPipeError:
            status = checker.wait()
            if status == 0:
                raise RuntimeError("Lean exited before reading the replay archive")
            return status
        return checker.wait()


if __name__ == "__main__":
    try:
        sys.exit(run_replay(verified_archives()))
    except (OSError, RuntimeError, ValueError) as error:
        print(f"Replay verification failed: {error}", file=sys.stderr)
        sys.exit(1)
