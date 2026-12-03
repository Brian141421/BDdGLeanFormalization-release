# Proof map

The release theorem is `BDD.GeneralDegree.CubicAlternative.classification_of_checked_final_replay`. For a characteristic-zero field and `k,d ≥ 3`, it identifies the generic affine tangent rank of `Gr(k, k+d)` at every order with `expectedRank k d r`, including the four exceptional ranks. The same file gives the affine secant cone dimension and, at positive order, the dimension on every normalized basic projective chart. [Release theorems](BDdGLeanFormalization/GeneralDegree/CubicAlternative/QuarticMarkedPilot.lean#L1051) · [Expected rank](BDdGLeanFormalization/GeneralDegree/Classification.lean#L17)

## Computational premises

- `ExtendedComputeOK` contains 139 original, 200 archived, and 48 cubic seed matrix-rank inequalities. The archive and seed rank-lifting theorems connect these exact finite-field matrices to the required characteristic-zero ranks. [Lean registry](BDdGLeanFormalization/GeneralDegree/FiniteCompletion.lean#L37) · [Matrix manifests](data/matrix-ranks/README.md)
- `checkFinalReplay records = true` checks each specialization route against its own plans and checks exact key coverage. In the packaged archive, 71,481 executable route acceptances and 480 proved keys cover the 71,961 ordinary finite keys. The soundness theorem turns acceptance and `ExtendedComputeOK` into the finite rank bounds used in the classification. [Lean checker and soundness](BDdGLeanFormalization/GeneralDegree/CubicAlternative/QuarticMarkedPilot.lean#L1037) · [Replay data and verification](data/release-replay/README.md)

## Mathematical dependencies

| Result | Lean entry point |
|---|---|
| Exterior tangent matrices, generic rank, and duality | [FrameRank.lean](BDdGLeanFormalization/GeneralDegree/FrameRank.lean) · [Duality.lean](BDdGLeanFormalization/GeneralDegree/Duality.lean) |
| The Blomenhofer–Casarotti stationarity argument and rectangular rank criterion | [Stationarity.lean](BDdGLeanFormalization/Stationarity.lean) |
| Cubic classification and pure-cone interpolation from the original rank registry | [Computations.lean](BDdGLeanFormalization/Computations.lean#L107) |
| Specialization replay for ordinary and correlated configurations | [OrdinaryReplay.lean](BDdGLeanFormalization/GeneralDegree/OrdinaryReplay.lean) · [FiniteReplay.lean](BDdGLeanFormalization/GeneralDegree/FiniteReplay.lean) |
| Assembly from finite rank bounds, including the uniform range and propagation from critical orders | [FinalAssembly.lean](BDdGLeanFormalization/GeneralDegree/FinalAssembly.lean) |
| Affine secant cone and projective chart dimensions | [SecantCone.lean](BDdGLeanFormalization/Geometry/SecantCone.lean) · [ChartCoordinateRing.lean](BDdGLeanFormalization/Geometry/ChartCoordinateRing.lean) |

The [human-readable proof](proof/baur-draisma-de-graaf-proof.md) explains the constructions. The [Lean audit](FINAL_REPLAY_LEAN_AUDIT.txt) gives the elaborated signatures and axiom dependencies. The [README](README.md#verify-the-result) gives the verification commands.
