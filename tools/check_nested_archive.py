"""Run the nested registry Boolean on the requested formats."""

import sys
from lean_rank_modules import run_rank_tool


if __name__ == "__main__":
    sys.exit(run_rank_tool("NestedDescent", "tools/CheckNestedArchive.lean", sys.argv[1:]))
