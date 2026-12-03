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

## What is formally checked

- `lower_gr5_45_input` and `upper_gr5_45_input` identify the executable
  literals with the inputs of registry entries 121 and 122. The analogous
  lemmas bind the two smoke inputs.
- `packed_add_sound` proves disjointness and addition modulo 3 bit by bit
  for the two packed word operations.
- `word_boundaries` and `tiny_checkpoints` are closed kernel regressions.
  The latter runs the pure program on a small chart with critical ranks 5
  and 6.
- The axiom audit reports only `propext`, `Classical.choice`, and
  `Quot.sound` for the audited declarations.

The missing theorem is that a successful result from `check nested_gr5_45`
implies `ArchivedMatrices.archivedRankOK 121 ∧
ArchivedMatrices.archivedRankOK 122`. The prototype still needs a proof
relating its colex exterior columns to the signed graph matrix and a
refinement proof relating its pivot insertion and compaction to exact block
quotient maps. The existing `checkGraphCertificate_sound` and
`finrank_orbit_after_coarsening` are the reference interfaces. Thus a large
native run is a performance and numerical result, and the two rank premises
stay in `ExtendedComputeOK`.

## Same-machine benchmark

The source-built C++ baseline used `g++ -std=c++17 -O3 -march=native` on
Linux x86-64. The single job took 58.810 s and peak RSS was 559,236 KiB.
The original Lean prototype with UInt64 planes reached the 1,024-character
checkpoint in 103.618 s and was stopped there. The UInt32 version reached
the same checkpoint, 5,120 points and rank 1,029,120, in 92.622 s.
