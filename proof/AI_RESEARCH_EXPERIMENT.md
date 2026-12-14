# Proving a mathematical conjecture with AI: an eight-day experiment
On 25 November 2026, I started an experiment: could we use AI to prove or disprove the Baur–Draisma–de Graaf conjecture? First formulated in 2007 [1], the conjecture concerns the dimensions of secant varieties of Grassmannians and can be formulated as a problem about the dimensions of sums of certain subspaces of exterior powers. Despite substantial progress over the years, it was still listed as an open conjecture in a 2025 survey by Oneto and Ventura [3].

The project involved ChatGPT, including GPT-6 Pro and GPT-6.2, Claude Opus 5.5 with extra thinking, and Codex Cloud. Rather than relying on a single AI, I used multiple AI conversations to develop mathematical arguments, explore alternative approaches and critically review each other's results.

Abo, Ottaviani and Peterson [4] had obtained nondefectivity results for Grassmannians of planes, and Blomenhofer and Casarotti [5] had settled most orders in large dimensions. Our principal mathematical starting point was a 2025 paper by Blomenhofer and Casarotti [2], which provides powerful general criteria for establishing nondefectivity.

Progress was remarkably fast. On the first day, we obtained a proposed proof for the cubic case and developed increasingly powerful constructions for higher degrees. By the afternoon of 26 November, approximately 30 hours into the experiment, we believed we had a complete computer-assisted proof. The mathematical arguments reduced the conjecture to a finite collection of cases, while exploiting symmetries made otherwise prohibitively large matrix-rank computations feasible.

Having a mathematical argument, especially a large, AI-generated one, is quite different from being confident that it contains no errors. We therefore embarked on a formalization in Lean, using Codex as the principal implementation agent. ChatGPT continued to develop mathematical arguments and prepared work packages for Codex, which Codex carried out.

The original release had a tripartite architecture. The first part contains the mathematical core of the argument. It proves the result for all but a finite number of parameter values. It also provides a collection of mathematical constructions that could be applied to the remaining parameter values. The second part is a checker program, implemented and proved sound in Lean, that verifies that a construction is possible for almost all of the remaining parameter values. The third part consists of 387 explicit matrix-rank assertions, which are verified computationally using exact finite-field arithmetic in Python and C++. At the time of the first release, the numerical verifier had no Lean soundness proof.

An interesting by-product of the project is that two results from Blomenhofer and Casarotti's paper [2] have also been formalized in Lean, in slightly adapted formulations: the diagonal stationarity lemma (Lemma 3.6) and the rectangular nondefectivity criterion (Theorem 3.3). The formalizations allow a more flexible treatment of invariant subspaces and provide sharper sufficient rank bounds.

The most challenging part of the final stage of the formalization was verifying that each of the 71,961 remaining parameter values not covered by the general mathematical results could be resolved by one of the construction methods. Over the course of several days, this number gradually decreased. On 2 December, the number of outstanding cases fell from 141 to 38, then to 31 and finally to 14. Overnight, the remaining quartic constructions were formalized. At 08:25 Amsterdam time on 3 December, Codex committed the proof of the last outstanding case.

All 71,961 required finite keys were now covered. The final classification theorem had been assembled in Lean, conditional on the verified numerical rank premises and acceptance of the typed proof archive. The Lean builds and axiom audits passed. At that checkpoint, the individual route checks and complete coverage had been verified, although a single integrated evaluation of the archive remained to be established.

After that checkpoint, the released one-command replay passed all 71,481 routes in a single Lean process and confirmed coverage of all 71,961 required keys. A fresh clone of the public v1.0 tag reproduced the result. [Verification record](../data/release-replay/README.md#reproduction-on-a-fresh-clone)

**Update for v2.0.** The subsequent Lean development proved that acceptance of the matrix checkers implies all 387 rank inequalities. All eight groups have passed by execution. The [release theorem](../FINAL_PROOF_MAP.md) now takes two Boolean acceptance hypotheses, one for ranks and one for replay. Both evaluations remain outside the kernel.

In parallel, we had already begun investigating generalizations of the conjecture to finite fields, obtaining numerous new partial results. The strengthened conjecture is that, for any finite field and any tuple of parameters (n,k,r), subspaces U_i can be constructed that attain the same rank as that conjectured over the complex numbers.

In particular, it has been proven, though not formalized, that for any tuple of parameters (n,k,r), there is a p*, such that the conjecture is true over any finite field with characteristic at least p*. Furthermore, in characteristic 2, the conjecture is true for large families of parameter values, and constructions approximate the conjectured bounds asymptotically.

During the project, virtually all mathematical arguments came from the AI. During the two days before we had a proof of the conjecture, the human role was to continually suggest new avenues to explore. The result was not obtained by asking an AI to prove a conjecture and waiting for an answer. It emerged from hundreds of interactions, successive improvements and failed approaches.

Once the first proof had been obtained, the human's task during the formalization was to manage progress and, in particular, keep credit expenditure under control.

From the initial research question to complete finite-key coverage, the entire experiment took just under eight days.

References

[1] K. Baur, J. Draisma and W. A. de Graaf, Secant dimensions of minimal orbits: computations and conjectures. Experimental Mathematics 16(2), 239–250 (2007). [https://doi.org/10.1080/10586458.2007.10128997](https://doi.org/10.1080/10586458.2007.10128997)

[2] A. Taveira Blomenhofer and A. Casarotti, On defectivity of joins, reducible secants and Fröberg's conjecture. arXiv:2509.10443v1 (2025), particularly Section 3. [https://arxiv.org/abs/2509.10443v1](https://arxiv.org/abs/2509.10443v1). The corresponding Lean results can be found in [Stationarity.lean](../BDdGLeanFormalization/Stationarity.lean), under PolynomialRank.Families.stationarity, PolynomialRank.Families.rectangular and PolynomialRank.Families.certified_extension.

[3] A. Oneto and E. Ventura, Ranks of tensors: geometry and applications. Bollettino dell'Unione Matematica Italiana 18, 751–778 (2025), particularly Section 2.2.3 and Conjecture 2.16. [https://doi.org/10.1007/s40574-025-00472-9](https://doi.org/10.1007/s40574-025-00472-9)

[4] H. Abo, G. Ottaviani and C. Peterson, *Non-defectivity of Grassmannians of planes*, Journal of Algebraic Geometry 21 (2012), 1–20.

[5] A. Blomenhofer and A. Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335 (2023). [Preprint](https://arxiv.org/abs/2312.12335)
