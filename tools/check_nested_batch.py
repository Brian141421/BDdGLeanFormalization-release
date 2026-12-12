"""Exercise the initial Gr(5,16) sign batch with compiled arithmetic."""

import sys
from lean_rank_modules import run_rank_tool


if __name__ == "__main__":
    sys.exit(run_rank_tool("NestedRows", "tools/NestedBatchRegression.lean"))
