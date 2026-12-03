# Lean nested-sign rank pilot

This development branch adds a standalone native Lean executable for the
nested-sign certificate family over `ZMod 3`. Its target is the archived
Gr(5,45) job. The original matrix verifier, calculation registry, and
classification are unchanged.

```sh
lake build nestedRankPilot \
  BDdGLeanFormalization.Rank.NestedPilot.ArchiveBinding \
  BDdGLeanFormalization.Rank.NestedPilot.PackedSound
lake exe nestedRankPilot test
lake exe nestedRankPilot smoke
lake exe nestedRankPilot gr5_45
```

The test exercises six packed word boundary widths and rejects a duplicate
sign orbit. The smoke fixture reports ranks 7,991 and 8,008. The large
fixture's targets are 1,221,678 at order 6,078 and 1,221,759 at order 6,079.
The program forms character blocks from the seed wedge columns, inserts
pivots in increasing order, and projects onto nonpivot coordinates at each
subgroup descent. It uses two UInt32 planes per block column. On 64-bit Lean,
UInt32 array elements fit in immediate values. Exterior subset masks use
UInt64.

## Verified components

- `lower_gr5_45_input` and `upper_gr5_45_input` identify the executable
  literals with the inputs of registry entries 121 and 122. The analogous
  lemmas bind the two smoke inputs. Additional kernel computations verify
  the chart, critical prefix boundaries, and rank targets.
- `packed_add_sound` and `packed_sub_sound` prove disjointness and the
  respective operations modulo 3 bit by bit. The `clearWords` theorems
  verify which word pairs the optimized loop updates and what it writes.
- `word_boundaries` and `tiny_checkpoints` are closed kernel regressions.
  The latter runs the pure program on a small chart with critical ranks 5
  and 6.
- The axiom audit reports only `propext`, `Classical.choice`, and
  `Quot.sound` for the audited declarations.

To use the executable result in the mathematical proof, the next theorem
must establish this implication.

```lean
checkGr5_45 nested_gr5_45 = true →
  ArchivedMatrices.archivedRankOK 121 ∧ ArchivedMatrices.archivedRankOK 122
```

This requires identifying the computed colex exterior columns with the
signed graph matrix, proving that insertion maintains a normalized basis,
and proving that compaction implements the exact quotient map at each
subgroup transition. The existing `checkGraphCertificate_sound` and
`finrank_orbit_after_coarsening` are the reference interfaces. Both rank
premises are still present in `ExtendedComputeOK`.

## Same-machine benchmark

The source-built C++ baseline used `g++ -std=c++17 -O3 -march=native` on
Linux x86-64. The single job took 58.810 s and peak RSS was 559,236 KiB.
The original Lean prototype with UInt64 planes reached the 1,024-character
checkpoint in 103.618 s. The first run with UInt32 planes reached the same
checkpoint in 92.622 s, then passed all subgroup levels through size 2.
At the 600 s timeout it had reported 6,074 points and rank 1,220,874.

An experiment with two arbitrary-precision Nat masks per column did not
reach the first checkpoint before it was stopped at 225 s. The final
implementation retains UInt32 planes and uses a tail-recursive word update
with checked array indices. It passed the initial checkpoint in 66.757 s.
