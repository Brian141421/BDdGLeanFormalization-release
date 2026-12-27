# BDdG over algebraically closed fields

[Read the complete proof draft](BDdG_completion.pdf) · [Download the sources and finite witnesses](BDdG_completion.zip) · [Return to the release](../README.md)

The PDF opens with Note IV (14 pages). Notes I–III follow with their original pagination and historical lists of outstanding cases. Note IV closes the final 39 critical orders in 25 formats within the proposed argument. The new all-characteristics theorem is a research draft, with review of the mathematics still needed. The Lean release continues to concern characteristic zero.

## Standalone C++ replay of Note IV

On Linux install Make, unzip, GNU coreutils, a C++17 compiler with OpenMP and GMP development headers. On Debian the build packages are build-essential, unzip and libgmp-dev. In this directory run

    make check

This compiles verify.cpp with exact.cpp, verifies the distributed checksums, extracts the archive into data/ and checks the extracted files. It then runs the verifier from data/. The native step uses no Python or network access. Set OMP_NUM_THREADS to control parallelism. The optional command `make check-prebuilt` uses the supplied Linux x86-64 binary built with GCC 14.2. It requires compatible versions of glibc, libstdc++, libgomp and libgmp. Build from source on other platforms. Checksum verification assumes the supplied release files are unchanged.

The executable takes the 39 rows marked remaining in prior/classification.csv as its input. It checks criticality, follows every branch of routes.json using the closed formulas in Note IV §8, tests the independence inequalities, reconstructs all exterior matrices and checks the signed maximal minors with GMP fraction-free elimination. Each of the 840 terminal matrix cases must have determinant gcd one. The expected output is

    39 roots, 7428 reachable states, 840 matrix leaves
    2061 signed determinants verified, every gcd is one. Note IV replay passed.

The C++ code implements the graph and matrix reconstruction separately from the Python implementation and shares the exact.cpp determinant kernel. It assumes the mathematical lemmas and the input list. The larger suite also establishes the census and tests the exceptional ranks and splitting identities.

## All finite inputs

Install Python 3.10+ and NumPy as well. Run

    make check-all

This includes the native replay, then the archive's verify-required.sh. The latter runs the earlier arithmetic, census, exception checks, coordinate identities, Python reconstruction of the new certificates, direct determinants, cubic and binary seeds and cyclic systems. The earlier programs combine Python with compiled C++ kernels. The full command can take considerable time. The optional USE_BLAS=1 setting requests compatible NumPy ILP64 OpenBLAS acceleration. See data/README.md for the individual commands, performance settings and evidence format. Extraction leaves existing files untouched. If working with modified data, use a fresh extraction directory for a release check.

After extraction these commands display one tuple and follow the example from Note IV §11.

    cd data
    python3 lookup.py 23 8 4052 3
    python3 trace.py 20 6 456 RRRR

## Formalization boundary

The cited [v2.0 source](https://github.com/Brian141421/BDdGLeanFormalization-release/tree/65a73e853a8c284d1b877a4d01b3d44c43cff965) supplies arithmetic constructions and infinite-field lemmas. The new argument also uses characteristic-zero calculations for the four exceptional upper bounds. The proof of the new classification is mathematical. Executing these programs does not kernel-check that proof.

[Experimental Lean changes](experimental-lean.patch) preserve a preliminary attempt to generalize the reduction. They are provided for review, have not been build-verified here and are excluded from the release build. In particular the proposed classification_of_finite_inputs assumes an infinite field, nonzero 2 and a FiniteInputs hypothesis. It addresses tangent ranks and does not establish the characteristic-two case or discharge the new finite premises. The later manuscript covers those matters separately. To inspect the patch, use git apply --check all-characteristics/experimental-lean.patch from a clean checkout of the pinned version with the patch available.
