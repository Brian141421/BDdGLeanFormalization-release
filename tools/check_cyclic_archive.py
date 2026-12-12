"""Run the cyclic registry checker with compiled arithmetic."""

import sys
from lean_rank_modules import run_rank_tool


if __name__ == "__main__":
    sys.exit(run_rank_tool("CyclicAssembly", "tools/CheckCyclicArchive.lean", sys.argv[1:]))
