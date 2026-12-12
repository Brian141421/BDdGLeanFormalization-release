"""Load Lake's compiled arithmetic modules and run the registry Boolean."""

import subprocess
import sys
from pathlib import Path


def main():
    root = Path(__file__).resolve().parents[1]
    module = "BDdGLeanFormalization.Rank.NumericalReplay.CyclicAssembly"
    subprocess.run(["lake", "build", f"+{module}:dynlib"], cwd=root, check=True)
    lib = root / ".lake" / "build" / "lib" / "lean"
    ext = {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")
    # Load dependencies first so the interpreter resolves their initializers.
    names = ["NestedPilot_Table"] + [
        f"NumericalReplay_{part}" for part in
        ("Binary", "Prime", "CyclicInput", "CyclicWedge", "CyclicTangent", "CyclicAssembly")
    ]
    flags = []
    for name in names:
        stem = f"BDdGLeanFormalization_BDdGLeanFormalization_Rank_{name}"
        path = lib / (stem + ext)
        if not path.is_file():
            raise SystemExit(f"Lake module not found at {path}")
        flags.append(f"--load-dynlib={path}")
    return subprocess.run(
        ["lake", "env", "lean", *flags, "--run", "tools/CheckCyclicArchive.lean", *sys.argv[1:]],
        cwd=root,
    ).returncode


if __name__ == "__main__":
    sys.exit(main())
