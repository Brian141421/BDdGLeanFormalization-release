# Exact matrix-rank verification

For the recommended Lean checks, see the [release instructions](../../README.md#verify-the-result).

This independent Python/C++ verifier recomputes all 387 finite-field rank lower bounds in
[`ExtendedComputeOK`](../../BDdGLeanFormalization/GeneralDegree/FiniteCompletion.lean#L31).
The sources, coordinate inputs, and registry are included in this checkout.
The finite specialization replay is a separate step in the [project verification instructions](../../README.md#verify-the-result).

## Run from a fresh checkout

From this directory, using 64-bit Python 3.10 or later:

```sh
python -m pip install -r requirements.txt python-flint
python check_release_binding.py --report report.json
python selftest.py
python verify_bdd.py run --workers 4 --memory-gib 10 --nested-engine native --cyclic-engine flint
```

The first verification command checks the data and its correspondence to
the Lean release. The self-test exercises exact exterior coefficients,
quotient ranks, the C++ backend, and rejection of corrupted inputs.
The last command recomputes the ranks. The source-built native mode
requires a GCC-compatible `g++` with C++17 support. The driver compiles
[the GF(3) backend](backends/nested.cpp) locally. Set `--compiler` to
choose a different GCC-compatible compiler, or use `--nested-engine python`
for exact Python arithmetic. The slower exact cyclic fallback is
`--cyclic-engine numpy`; it works without `python-flint`.

On **Windows x64**, [`run_native.py`](run_native.py) can use the supplied
prebuilt GF(3) executable without a compiler. Use the same install, binding,
and self-test commands above. Then run:

```powershell
python run_native.py run --workers 4 --memory-gib 10 --cyclic-engine flint
```

The Windows executable is unsigned. The launcher checks its SHA-256 and
the bundled C++ source hash, then verifies a small real witness before
running production jobs. [Build information](native_windows/BUILD_INFO.json) · [Windows build source](native_windows/build)

For a source-built Windows run, put a 64-bit `g++` such as MSYS2 UCRT64's
on your PATH and use `verify_bdd.py` with `--nested-engine native`.
Linux and WSL can run the standard source-built recipe.

## Read the result and resume work

A complete successful run prints:

```text
RANK COVERAGE 387/387
ALL REQUIRED RANKS PASS: True
```

The generated `verification_state/report.json` lists each assertion,
its field, matrix dimensions, bound, backend, and status. You can compare
it against the release registry with
`python check_release_binding.py --report verification_state/report.json`.

A run may take hours depending on hardware and backend. Keep the
`verification_state/` directory on a local disk. With the same release
and state directory, rerunning the same command resumes completed jobs
and cyclic character blocks after an interruption. Use `--state PATH`
to choose a different directory or start a fresh run.
`--memory-gib` sets an estimated scheduling budget. If the driver reports
blocked jobs, use fewer workers or a suitable budget for your machine.

`python verify_bdd.py list` shows the exact jobs. For example, append
`--id seed-00` to a run command to recompute just that seed. A successful
subset run can exit with status zero while the complete report still
says `ALL REQUIRED RANKS PASS: False`.

## Inputs and verification boundary

| Family | Assertions | Method |
|---|---:|---|
| Original `ComputeOK` | 139 | Exact binary elimination and two odd-prime rectangular eliminations |
| Cubic seeds | 48 | Exact packed binary elimination with literal coordinate extras |
| Archived direct witnesses | 20 | Exact packed binary elimination on graph tangents |
| Archived cyclic witnesses | 59 | Cyclic character blocks and exact residual quotient rank |
| Archived nested sign witnesses | 121 | Nested character decomposition and exact ternary elimination |

The input checker reconstructs the literal matrix data and compares 32
pinned Git blob identities. The release binding check additionally
compares that data and the seven reviewed matrix and premise definitions
with the corresponding files in this checkout. In v2.0 the Lean checkers share
lightweight modules for seed and cone data. The binding script pins the 13
files involved in the split, reconstructs the earlier module layout in
memory and checks all 39 original blob identities. The numerical inputs,
rank targets and bundled report are unchanged. The arithmetic code and
pinned input files are from the supplied verifier package.
[Input manifests](../../data/matrix-ranks/README.md) · [Cyclic method](reference/CYCLIC_MATH.md) · [Nested sign method](reference/NESTED_SIGN_CERTIFICATES.md)

The [supplied complete run report](report.json) records an independent run. A new clone starts with an empty verification
state and recomputes each rank. The report stays outside that state
directory. These exact finite-field computations provide external
evidence for the matrix premises of the kernel-checked Lean theorem.

## Release integration checks

The supplied report matched every release assertion and all 39 checked
release files matched their pinned identities. A fresh checkout with
Windows-style Git line endings passed the binding checks and self-tests.
A fresh Linux run recomputed 29 assertions across all five families,
including both Gr(5,45) orders with the source-built C++ backend. A
repeat run reused those completed jobs. The supplied Windows executable
also reproduced the Gr(6,16) smoke-test ranks with Linux Windows-ABI
stubs. The bundled report covers the complete 387-rank run.

## Compiled Lean development verifier

The repository also provides an optional verifier for the same
387 assertions with matrix construction and finite-field arithmetic
implemented in Lean. [Build and run instructions](LEAN_MATRIX_REPLAY.md)
