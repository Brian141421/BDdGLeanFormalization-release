# Matrix-rank manifests

The 387 explicit inequalities in `ExtendedComputeOK` are grouped as follows. [Lean statement](../../BDdGLeanFormalization/GeneralDegree/FiniteCompletion.lean#L37)

| Family | Assertions | Manifest |
|---|---:|---|
| Original cubic and pure-cone matrices | 139 | [BDD_COMPUTATIONS.json](../../BDD_COMPUTATIONS.json) |
| Archived direct, cyclic, and nested matrices | 200 | [ExpandedMatrixRegistry.json](ExpandedMatrixRegistry.json) |
| Cubic seed matrices | 48 used | [CUBIC_SEED_MATRICES.json](../../CUBIC_SEED_MATRICES.json) |

The original cubic subset also has a [separate manifest](../../CUBIC_FINITE_MATRICES.json). The archived registry records the source paths and hashes from the original numerical package. Its historical status field dates from before the Lean matrix definitions were added. The corresponding definitions now live in [ArchivedMatrices](../../BDdGLeanFormalization/GeneralDegree/ArchivedMatrices).

The [matrix verifier](../../verification/matrix/README.md) includes all
numerical inputs, the Python and C++ source, and the
[recorded full run](../../verification/matrix/report.json). The archived
registry’s source paths are relative to the [archived inputs](../../verification/matrix/inputs/archive).
