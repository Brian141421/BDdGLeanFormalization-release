#!/usr/bin/env python3
"""Use the prebuilt Windows GF(3) backend with the existing BDdG verifier.

This launcher deliberately leaves verify_bdd.py and all backends unchanged,
so the original code fingerprint and verification_state ledger are preserved.
"""
import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXE_PATH = ROOT / 'native_windows' / 'nested.exe'
EXE_SHA256 = '63ce974304afe51b1c8ebe5b8e479cd19a61333abaa71d1bb112e44dad259dd8'
SOURCE_SHA256 = '6943f276ec2cecdc49891da326b11d738b4fae6f83bf472243e567dd48ed0d43'
SMOKE_SHA256 = 'ee34e3cd0c0987e8fa4579322342d602ed8857fa092bfa24163a4bbe827cba37'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prebuilt(source, cache, compiler='g++'):
    import verify_bdd
    from backends import nested
    if digest(source) != SOURCE_SHA256:
        raise RuntimeError('The installed nested.cpp is not the version this executable was built from.')
    if digest(EXE_PATH) != EXE_SHA256:
        raise RuntimeError('The prebuilt executable failed its SHA-256 integrity check.')
    smoke = ROOT / 'inputs' / 'archive' / 'numerical_sources' / 'nested_gr6_16.json'
    if digest(smoke) != SMOKE_SHA256:
        raise RuntimeError('The archived smoke-test source failed its SHA-256 integrity check.')
    print('Using precompiled native Windows GF(3) verifier; checking a small archived matrix.', flush=True)
    with tempfile.TemporaryDirectory(prefix='bdd_native_smoke_') as work:
        ranks = nested.verify_native(json.loads(smoke.read_bytes()), [131, 132], EXE_PATH, Path(work))
    if ranks != {131: 7991, 132: 8008}:
        raise RuntimeError('Native backend self-test failed; no production result was accepted.')
    print('Precompiled backend self-test PASS: ranks 7991 and 8008.', flush=True)
    # Additional provenance only. Do not edit the existing ledger schema.
    verify_bdd.atomic_json(cache.parent / 'native_windows_provenance.json', {
        'source_sha256': SOURCE_SHA256,
        'executable_sha256': EXE_SHA256,
        'smoke_ranks': ranks,
        'build': 'Clang 17/lld x64 PE, minimal Windows runtime adapter',
        'executable': str(EXE_PATH),
    })
    return EXE_PATH.resolve()


def launch():
    import verify_bdd
    from backends import nested
    if len(sys.argv) == 1:
        sys.argv.append('run')
    if sys.argv[1] == 'run':
        # The last option takes precedence in argparse, including if the caller
        # supplied --nested-engine auto. This launcher always selects native.
        sys.argv.extend(['--nested-engine', 'native'])
        nested.compile_native = prebuilt
    return verify_bdd.main()


if __name__ == '__main__':
    try:
        if os.name != 'nt':
            raise RuntimeError('This add-on is for 64-bit Windows. Use verify_bdd.py on Linux or macOS.')
        sys.exit(launch())
    except KeyboardInterrupt:
        sys.exit(130)
    except Exception as exc:
        print(f'ERROR: {type(exc).__name__}: {exc}', file=sys.stderr, flush=True)
        sys.exit(1)
