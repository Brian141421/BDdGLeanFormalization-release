# Compiled Lean verification of the 387 rank assertions

For v2.0, use [the release instructions](../../README.md#verify-the-result) and `python tools/verify_ranks.py` from the repository root. See [complete rank checker soundness](#complete-rank-checker-soundness) for the corresponding Lean theorems.

## Alternative experimental runner

The optional development executable `leanMatrixReplay` covers the same pinned registry as `verify_bdd.py`. It reads the same archived witnesses. Python checks the binding to the release's literal Lean data, selects jobs and saves results. The executable constructs the matrix columns and performs the finite-field arithmetic in Lean. It does not use C++, FLINT, NumPy or the previous rank reports.

| Family | Assertions | Computation |
| --- | ---: | --- |
| Original | 139 | Cubic replacements and pure cones over F₂, and two rectangular systems over `GF(2147483647)` |
| Cubic seeds | 48 | Coordinate extras, cones, four-plane cofactors and tangent columns over F₂ |
| Direct | 20 | Tangent graph frames over F₂ |
| Cyclic | 59 | Orbit validation, projection onto diagonal character blocks and residual quotient elimination |
| Nested | 121 | Packed F₃ elimination with sign-character blocks and subgroup descent |
| Total | 387 | 299 source jobs |

## Running the verifier

From the repository root, with the pinned Lean toolchain and Python 3.10 or later:

```text
lake --wfail build leanMatrixReplay
lake env lean tools/LeanMatrixReplayRegression.lean
python verification/matrix/run_lean.py list
python verification/matrix/run_lean.py run
```

By default one Lean process runs at a time. Use `--workers 4` only if the machine can hold several witnesses in memory. Start with a small subset to check the installation:

```text
python verification/matrix/run_lean.py run --id cubic_rectangular-4 --id pure_cone_auxiliary-4-10 --id seed-00 --id archived-5-6-14 --id archived-4-6-8 --id archived-5-11-78
```

Selecting a single assertion runs its entire source job. For cyclic and nested jobs this can yield both critical orders. `--family` can select an entire family. Run the same command again to resume with the same executable. `--state PATH` chooses a separate ledger, which is needed when changing the executable or runner. Individual Lean logs and the coverage report are under `verification/matrix/verification_state_lean/` by default. Use `python verification/matrix/run_lean.py status` after a run to regenerate the coverage report.

## What acceptance establishes

The new runner requires a matching result from compiled Lean for every selected assertion. Several binary paths stop increasing the lower bound once the requested target is reached. The report therefore records lower bounds, even where an algorithm computed the exact rank. Source binding and expected counts are inherited from the release registry. The original C++/Python verification commands are still available for independent comparison.

The report for 387 assertions records computational evidence. Lean does
not import the Python ledger. The following sections trace successive
stages of the proof, ending with [complete rank checker soundness](#complete-rank-checker-soundness).

## First soundness integration

`MatrixCheckIntegration.checkCubicRectangles` uses a verified reference
eliminator with cached columns. It reads the two literal matrices in
`BDD.Computations.cubicRankOK`. The theorem `checkRank_eq_true_iff`
relates the pivot count to Mathlib matrix rank. The classification and
projective chart wrappers consume this Boolean premise and pass the
resulting rank bounds to the existing theorems. They still take the other
385 rank assertions and the finite replay acceptance as premises.

This checker provides a verified path for those two matrices. Equivalence
with the separate fast executable used for the 387-case run remains open.
The 387-case compiled executable has completed on Linux and Windows.

```sh
lake env lean --run tools/MatrixCheckIntegrationAudit.lean
```

The audit prints the actual wrapper signatures, checks their axiom
dependencies, and evaluates the two rectangle checks outside the kernel.

## Packed binary elimination soundness

The executable's packed binary path calls `assembleWords` and
`BinaryState.insertPacked` from the byte-packing and pivot loops.
`assembleWords_testBit` proves the exact bit position of every limb.
`BinaryState.push_sound` proves that the actual push operation preserves
the pivot count and span invariant, including when it stops at the
requested target. `packed_elimination_rank_le` gives the matrix-rank
consequence for a list of packed columns with the specified width and
entrywise decoding.

`BinaryState.packColumn_entry` now identifies the runtime packed
coordinates with a distinct row-mask table. It covers both copying a
radial term and appending an axis while discarding repetitions.
`BinaryState.packColumn_lt_of_layout` proves that this table leaves all
padding bits zero. The elimination updates preserve the row table and
its size.

`binaryWedge_det` proves that the executable's sparse wedge support
is exactly the determinant coefficient over `ZMod 2` for any set of
distinct axes. The proof uses the unsigned Laplace recurrence. The
extension loop now scans the bounded axis range and toggles the eligible
masks. `pack_radial_det` and `pack_replacement_det` compose this result
with coordinate packing to identify both kinds of graph-matrix entry
for any correctly labeled row.

## End-to-end soundness for the direct binary archive

`checkBinaryRows_layout` proves that the direct backend's row checks give
a bijection between packed row indices and the exterior coordinate subsets.
`directRank_sound` combines this with the radial and replacement determinant
proofs and the pivot invariant. `CheckedSpec.checkDirect_sound` specializes
the result to the matrix named by its Lean archive entry.

The theorem `checkDirectArchive_sound` takes the exact Boolean
`checkDirectArchive = true` and supplies every direct rank assertion.
`directArchiveKeys_length` kernel-checks that this selector covers exactly
20 entries. Run the Boolean on the literal registry with:

```sh
lake env lean --run tools/CheckDirectBinaryArchive.lean
```

This command reads its inputs from the Lean registry. The JSON launcher
uses the same row validator and rank routine with independently bound source
files. The literal-registry command gives the precise acceptance used by
the theorem, and its execution is recorded separately from the JSON run.
The equality `checkDirectArchive = true` remains a computational premise.
The rank proofs and the acceptance check run separately from the main proof.

`extended_of_checked_rectangles_and_direct` now assembles `ExtendedComputeOK`
from this acceptance, the separately verified rectangle Boolean, and the
remaining 365 rank propositions.

Use a fresh state directory for the rebuilt executable so the original
387-case ledger is preserved.

```sh
lake env lean tools/BinaryReplaySoundAudit.lean
lake env lean tools/LeanMatrixReplayRegression.lean
python verification/matrix/run_lean.py run --family direct --workers 4 --state verification/matrix/verification_state_lean/direct-recheck
```

## End-to-end soundness for the ordinary cubic archive

`binaryGraphRun_rank_le` proves the replacement-column loop sound
once the selected columns are identified. It is shared by the direct
and ordinary checks. `binaryCubicRun_rank_le` handles all replacements of
three-row binary frames, including a prescribed projection onto a subset
of exterior coordinates. `checkBinaryRows_embedding` supplies valid row
labels even when the row list omits exterior coordinates.

`checkOrdinaryArchive_sound` turns `checkOrdinaryArchive = true` into
all 59 original ordinary cubic assertions, covering 30 lower and 29
upper critical orders. It checks the fixed Lean frame literals and uses
the same replacement and pivot routines as the JSON verifier. Run it
from the repository root:

```sh
lake --wfail build checkOrdinaryBinaryArchive
lake exe checkOrdinaryBinaryArchive
```

`extended_of_checked_binary_families` supplies the exact
`ExtendedComputeOK` argument from the three Boolean acceptances
(rectangles, direct binary, and ordinary cubic) and the remaining
306 explicit rank propositions. The three accepted families cover
81 assertions. Their acceptance equalities remain computational
premises. Later stages below add the mixed cubic, cone, seed and cyclic checks.

The compiled ordinary checker accepted all 59 literal registry entries.
The JSON runner also reproduced the small ordinary and mixed cubic
regressions and rejected a dependent ordinary witness.

## End-to-end soundness for the mixed cubic archive

`row_inter` identifies the packed bitwise intersections with the required
support of an exterior coordinate. The one-block checks keep rows meeting
the first 27 axes. The monitored check keeps rows meeting both blocks of 27.
The normalization theorem enforces the registered zero pattern and identity
chart. The point-order proofs identify the one-block optional final restricted
frame and the monitored 40/40/81 frame groups. These results let the same
replacement-column proof handle all the restricted matrices.

`checkMixedArchive_sound` turns `checkMixedArchive = true` into all 55 original
mixed cubic assertions. The exact check uses literal registry frames and the
same row validator and packed rank routine as the JSON verifier. Its default
executable evaluates the full Boolean. Giving a dimension from 31 through 57
checks both orders of that dimension. Giving `monitored` checks the two-block
witness. These independent jobs can be run in parallel.

```sh
lake --wfail build checkMixedBinaryArchive
lake exe checkMixedBinaryArchive
```

All 55 literal assertions passed in the compiled checker. The monitored job
and the 27 dimension jobs took 373.5 seconds in total with four workers in
the cloud workspace. This run checked the individual conjuncts of the
archive Boolean.

With `extended_of_checked_cubic_and_direct`, compiled acceptance Booleans can
supply all 116 original cubic assertions and the 20 direct archived assertions.
At that stage, the 251 explicit rank premises were the 23 cones, 48 cubic seeds,
59 cyclic cases, and 121 nested cases.

## Soundness for the pure-cone archive

`checkConeArchive_sound` turns `checkConeArchive = true` into
`PureCone.Archived.FiniteMatrixRanks`, the 23 auxiliary pure-cone rank premises.
The checker reads the literal binary frames from `PureConeArchivedData.lean`.
The proof identifies the ordinary columns, the shared column of each paired
frame, and the coordinate extensions of both sides with their determinant
columns in `auxMatrix`. Both sides use the same packed eliminator.

```sh
lake --wfail build checkConeBinaryArchive
lake exe checkConeBinaryArchive
```

For a single witness, pass its degree and height, for example
`lake exe checkConeBinaryArchive 6 3`. The archive executable evaluates the
exact Boolean from the soundness theorem. Its acceptance is a compiled Lean
result. The soundness proof is checked by the Lean kernel.

The compiled archive run accepted all 23 witnesses. The JSON verifier also
passed the `(4, 6)` and `(6, 3)` regressions. Replacing the `(6, 3)` frames by
repeated frames of the same type preserved the chart and column census, and
the verifier rejected the reported bound of 11 against the target of 47.

`extended_of_checked_cones_and_cubic_and_direct` now supplies 159 of the
387 inequalities from five acceptance Booleans. The 228 explicit rank
premises are 48 cubic seeds, 59 cyclic cases, and 121 nested cases.

## Soundness for the cubic seed archive

`seedCheck_sound` proves that acceptance implies the rank lower bound for
`seedMatrixInt` reduced over F₂. The proof uses the existing packed elimination
invariant and identifies the tangent, cone, cofactor, and extra coordinate
columns with the signed matrix entries. `checkSeedArchive_sound` applies
this one theorem to each of the 48 existing `finishingSeedIds`.

```sh
lake --wfail build checkSeedBinaryArchive
lake exe checkSeedBinaryArchive
```

Pass a seed ID to check a single witness. The compiled literal checker
passed seeds 0, 52 and 53, and rejected ID 34 outside the finishing registry.
A regression with repeated cone frames in seed 0 also failed its rank target.
These are representative runs of this entry point. The whole archive Boolean
is an explicit premise.

`extended_of_checked_binary_and_rectangles` combines the six checker
acceptances to supply 207 of the 387 rank inequalities. The 59 cyclic and
121 nested rank propositions remain explicit.

## Soundness of the dense prime-field backend

The cyclic verifier uses `PrimeState.insert` and `PrimeState.project` over
prime fields. `powMod_cast` identifies its exponentiation with field powers.
`reduce_clear` identifies both word-width paths with the same linear clearing
step. The arithmetic proof bounds the intermediate products before reducing
them modulo the prime.

`primeRank_le` proves that the pivot count is a lower bound for the rank
of any canonical input matrix over `ZMod p`, for prime `p < 2^32`.
`PrimeState.project_decode` identifies the compiled residual coordinates
with a linear map whose kernel is exactly the stored pivot span, by
`PrimeState.quotientMap_ker`. `PrimeState.rank_add_project_le` proves the
combined lower bound when further columns are eliminated in those coordinates.

The kernel regressions cover wide-word arithmetic and exact quotient
coordinates over F₃₁₁. Compiled smoke tests reproduced both rectangular
ranks and both orders of the cyclic Gr(4,13) witness. To reproduce them
from the repository root, use the following commands.

```sh
lake --wfail build leanMatrixReplay
lake env lean tools/LeanMatrixReplayRegression.lean
lake env lean tools/PrimeReplaySoundAudit.lean
python verification/matrix/run_lean.py run --id cubic_rectangular-4 --id cubic_rectangular-5 --id cyclic_gr4_13
```

At this stage the theorem still takes 59 cyclic and 121 nested rank
propositions. The cyclic registry theorem below discharges the cyclic
propositions from checker acceptance.
The packed F₃ nested engine has a separate representation.

## Cyclic orbit and packed input soundness

`cyclicRootOK_sound` proves that the accepted root has the required order.
`sameOrbit_sound` identifies each accepted explicit orbit frame with its
diagonal transform in the normalized chart. `graphColumnVector_diagonal`
matches the radial and replacement determinant columns to their coordinate
characters, up to invertible column scalars. The compiled tangent routine
appends the replacement axis to the cofactor rows.
`graphColumnVector_append_replacement` identifies the sign incurred when
moving that row back to its original position.

`packedCyclic_span` identifies the entire packed registry matrix's column
span as the sum of the orbit span and the ordinary prefix span.
`rank_add_cyclicOrbit` proves that local pivot counts and the rank of the
ordinary columns in the assembled quotient give a lower bound for this
sum. Its local kernels may be any proved subspaces of the restricted seed
spans.

```sh
lake --wfail build leanMatrixReplay
lake env lean --run tools/CyclicInputRegression.lean
lake env lean tools/CyclicReplaySoundAudit.lean
```

The input regression accepted all 59 cyclic entries against the literal
Lean registry in about 8 seconds, and rejected an altered Gr(4,13) orbit.
It checks scalar data, charts, orbit coordinates, and both endpoints of
each available packed prefix. These tests alone do not compute ranks.

### Cyclic exterior coordinates

The executable now validates deletion pointers and alternating signs with
`checkParents`. It validates the top supports, their count, and character
labels with `checkCyclicRows`. The Gr(4,13) regression above also rejects a
changed parent, sign, axis and character. Only this small format exercises
the new table checks in that regression.

* `checkParents_sound` identifies each predecessor as the ordered submatrix
  obtained by removing the last row and the selected column.
* `wedgePrefix_sound` proves that every computed entry is a canonical
  residue and decodes to the corresponding determinant for moduli strictly
  between 1 and 2^32.
* `checkCyclicRows_layout` gives a bijection with the mathematical exterior
  basis, preserving the character computed from the supplied weights.
  `replay_choose_eq` proves the runtime binomial count.
* `cyclicWedge_radial` and `cyclicWedge_replacement` identify the radial
  entry and the sum of signed cofactor contributions to a replacement
  entry with the graph columns over the prime field. The latter has the
  fixed column sign from appending the axis.

### Cyclic tangent columns and seed blocks

The executable caches a matching deletion per external axis and row in
each character block. This replaces the previous scatter writes. It scans
the row labels once per character and retains only one block's lookup
table at a time.

* `cofactorEntry_sound` proves that selecting the unique matching term
  gives the full signed sum, including zero when the axis is absent.
* `tangent_sound` proves canonical residues and identifies the graph
  column and sign at every output index, independently of the block.
* `characterRows_layout` gives a bijection from the selected rows to
  the character fibre. `seedBlock_sound` proves the pivot invariant for
  the executable fold over all seed frames.
* `characterBlock_sound` combines these results to establish the two
  local premises of `rank_add_cyclicOrbit`. The quotient kernel lies in
  the restricted seed span and has dimension equal to the pivot count.
  This uses the checked row and parent tables, matching weights, a prime
  below 2^32, positive height and the seed frame sizes.

The revised compiled checker passed three assertions across Gr(4,13)
and Gr(4,23). To reproduce this small run from the project root, use a
fresh state directory.

```sh
python verification/matrix/run_lean.py run --id cyclic_gr4_13 --id cyclic_gr4_23 --state tangent-smoke
```

## Cyclic registry acceptance

`MatrixCheckIntegration.extended_of_checked_binary_rectangles_and_cyclic`
derives `ExtendedComputeOK` from the six earlier Boolean acceptances,
`checkCyclicArchive w = true` and `remainingNested`. The latter quantifies
over exactly 121 registry keys. The kernel checks the counts with
`cyclicArchiveKeys_length` and `nested_count`. This is a conditional
soundness theorem. No historical execution log supplies a Lean equality.

The witness function supplies decoded inputs and generated exterior tables.
`Spec.checkCyclic_sound` works for any such witness. The Boolean checks the
header, primitive root, graph frames, orbit coordinates, packed prefix,
table structure, row labels and numerical lower bound against the archived
prime, dimensions and order. The proof uses the registry's primality proof.
It needs no correctness hypothesis about the JSON parser or table generator.

`projected_column` proves that every character projects the same signed
graph column, including blocks with zero residual width. `joinChunks_decode`
constructs one linear coordinate map for all concatenated columns.
`joinChunks_rank_le` bounds elimination on any prefix by the dimension of
the corresponding quotient image. `cyclicAssembly_rank_le` adds the seed
pivots and applies the cyclic orbit theorem. Finally `packedCyclic_span`
identifies the resulting space with the literal matrix column span.

Run the exact per-entry Boolean on a small selection from the repository root.

```sh
python tools/check_cyclic_archive.py cyclic_gr4_13 cyclic_gr4_23
lake env lean tools/CyclicReplaySoundAudit.lean
```

Omit the format arguments to evaluate all 59 entries. This can take
considerable time. The wrapper builds and loads the compiled Lean
arithmetic modules, then calls `tools/CheckCyclicArchive.lean`. Tested on
Linux. The portable fallback `lake env lean --run tools/CheckCyclicArchive.lean cyclic_gr4_13`
interprets the arithmetic and can be much slower.

The checker stores projected columns once per character block. Earlier
compiled code regenerated the whole table on each lookup. To reproduce
the performance test, run

```sh
python tools/check_cyclic_archive.py cyclic_gr4_13 cyclic_gr4_14 cyclic_gr4_23 cyclic_gr4_25
```

All seven assertions passed in the development environment. The two
Gr(4,25) checks took 74 and 46 seconds, excluding startup. Timings depend
on machine load. Each order is printed and flushed separately. To repeat
an interrupted format, pass its name again. There is no automatic resume.

This runner checks each order separately. The faster `run_lean.py` path
shares work between orders using the same chunk and elimination routines.
`insertSlice_add` proves that continuing a prefix agrees with processing
the combined slice. The Python report and the IO scheduling logic are
outside the formal acceptance predicate. The revised shared routine emits
job-level results without per-character progress lines.

## Nested sign batches

The dense reference path uses the existing prime-field elimination proof
at p = 3. It reads the literal Lean registry. The fast packed nested
runner in `run_lean.py` has a separate implementation.

* `nested_matrix_rank` identifies the archived matrix rank with the span of
  its sign frames. `diagonalSign_cast` matches the integer sign convention
  even for weights with bits above the active subgroup. `nestedSpan_cons`
  peels one complete orbit and leaves the exact remaining prefix.
* `signRows_layout` identifies the checked XOR row filter with the exterior
  character fibre. `signCharacter_drop` describes restriction to the next
  subgroup. The cyclic and sign paths share the support and pivot proofs.
* `Spec.checkNestedBatch_sound` turns acceptance into a rank lower bound
  over the archived prime. It requires the first selected seeds to have a
  common power-of-two group order, checks they fit within the requested
  prefix, and only counts their pivots.
* `nestedSpan_projected_step` adds the dimensions of local quotient kernels
  to a bound on the coarsened remainder. It requires each kernel to lie in
  the corresponding projected seed span. Earlier projections can be
  arbitrary linear maps on the character fibres.

Reproduce the initial batch and the theorem audit after building the project.

```sh
python tools/check_nested_batch.py
lake env lean tools/NestedReplaySoundAudit.lean
```

For entry 068, Gr(5,16) at order 78, the first four groups of order 16
passed the 3,584 lower-bound check. The regression rejects a changed XOR
label and an attempt to include a group of order 8 in that batch. This is
a compiled Boolean evaluation. The full target is 4,368. The remaining
groups have orders 8, 4, 1 and 1. The next stage handles all of them.

## Complete rank checker soundness

In [MatrixCheckIntegration.lean](../../BDdGLeanFormalization/GeneralDegree/MatrixCheckIntegration.lean),
`checkAllRanks_sound` proves that acceptance of eight checks implies
`ExtendedComputeOK`. The checks cover rectangles, direct, ordinary, mixed,
cone, seed, cyclic and nested entries. They use the literal Lean registry.
The cyclic and nested witness functions supply auxiliary data whose
validity is checked. No assumption about the generators is needed.

The three theorems `classification_of_checked_release`,
`secant_cone_of_checked_release` and `projective_chart_of_checked_release`
take exactly two computational premises.

```lean
(ranks : checkAllRanks cw nw = true)
(replay : checkFinalReplay records = true)
```

They apply over characteristic-zero fields for degree and codimension
at least three. The projective statement also requires positive order
and a chart index. Neither equality is proved here. In particular,
`run_lean.py` uses packed arithmetic for nested jobs. Its 387/387
report does not evaluate the dense reference checker in this theorem.

### Nested registry tests

`Spec.checkNested_sound` connects the executable lower bound to the
archived matrix over the field of three elements. At each orbit the
checker eliminates projected columns in each character block, retains
quotient coordinates for later columns and combines pairs of blocks
when the subgroup shrinks. The proof bounds the sum of pivot counts
by the original rank. An incomplete orbit contributes nothing.
`checkNestedArchive_sound` applies this proof to all 121 nested entries.

Run from the repository root after building.

```sh
python tools/check_nested_archive.py nested_gr5_16 nested_gr5_17
python tools/check_nested_batch.py
lake env lean tools/NestedShapeRegression.lean
lake env lean tools/NestedReplaySoundAudit.lean
```

The first command passed orders 78, 101 and 102 in 393, 959 and 1247 ms
respectively on the development machine, excluding startup. Omitting
the names requests all 121 checks and may be expensive. The second
command includes negative tests for a changed XOR label and mixed group
sizes. The shape regression kernel-checks that all 121 requested prefixes
end at whole orbits with nonincreasing power-of-two sizes. The subsequent Windows run accepted all 121 nested entries in 13 h 1 min 25 s. The optimized cyclic checker accepted all 59 entries in 2 h 9 min 5 s. These totals sum the individual check times.
