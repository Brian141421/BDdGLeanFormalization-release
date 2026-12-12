"""Load Lake's compiled arithmetic modules and run the registry Boolean."""

import subprocess
import sys
from pathlib import Path


def run_rank_tool(backend, script, args=()):
    root = Path(__file__).resolve().parents[1]
    module = f"BDdGLeanFormalization.Rank.NumericalReplay.{backend}"
    support = "Jobs" if backend == "CyclicAssembly" else "Compute"
    package = "NumericalReplay" if support == "Jobs" else "NestedPilot"
    dependency = f"+BDdGLeanFormalization.Rank.{package}.{support}"
    subprocess.run(["lake", "build", f"+{module}:dynlib", dependency], cwd=root, check=True)
    lib = root / ".lake" / "build" / "lib" / "lean"
    ext = {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")
    # Load dependencies first so the interpreter resolves their initializers.
    names = ["NestedPilot_Table"] + [
        f"NumericalReplay_{part}" for part in
        ("Binary", "Prime", "CyclicInput", "CyclicWedge", "CyclicTangent", backend)
    ]
    if backend == "NestedDescent":
        names.insert(-1, "NumericalReplay_NestedRows")
    flags = []
    for name in names:
        stem = f"BDdGLeanFormalization_BDdGLeanFormalization_Rank_{name}"
        path = lib / (stem + ext)
        if not path.is_file():
            raise SystemExit(f"Lake module not found at {path}")
        flags.append(f"--load-dynlib={path}")
    return subprocess.run(
        ["lake", "env", "lean", *flags, "--run", script, *args],
        cwd=root,
    ).returncode
