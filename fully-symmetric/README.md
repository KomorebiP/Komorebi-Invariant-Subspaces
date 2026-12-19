# Positive operators and cyclicity on fully symmetric spaces

**Komorebi P. · December 19, 2026**

[**Read the expanded paper (PDF)**](Positive-symmetric-verified.pdf) · [LaTeX and editable figures](Positive-symmetric-verified.tex) · [Download the complete Lean package](Komorebi-Positive-Symmetric-Spaces-Verified.zip)

We extend the positive construction on the unit interval in [v1.1.1](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/releases/tag/v1.1.1). One positive quasinilpotent contraction and its integral transpose act on every fully symmetric Banach function space on the interval. Every nonzero vector has dense orbit tails in the integral duality. Here density concerns the linear span of each tail. For every such span to be norm dense, the norm must be order continuous, and this condition suffices.

A faster choice of stage tolerances gives infinitely many distinct nonzero eigenvalues in every nonzero integral rank-one direction. Example I explains the restriction to integral directions on L∞. The same orbit is weak-star dense in linear span but has a proper norm-closed span. A continuous functional can annihilate that entire span.

## Reading the proofs

The paper has 13 pages, eight vector figures and nine bookmarked examples. Browse the [example sources](examples/) and the three compiled source modules for the [ordinary construction](generated/OrdinaryProof.lean), [faster schedule](generated/RapidBase.lean) and [faster proof](generated/RapidProof.lean). The downloadable archive contains the editable fragments, the pinned baseline sources, all four paper editions, checking scripts, a proof map and the build and kernel reports.

## Worked examples and their proofs

The [finite calculations](examples/WorkedExamples.lean) use the namespace `Worked`. The [endpoint arguments](examples/Endpoint.lean), [averaging map](examples/FourBase.lean), [sharp value](examples/FourPair.lean), [cell calculations](examples/Cells.lean) and [additional details](examples/Details.lean) use `Paper`. They import the faster construction through `RapidProof`. The inserted examples are numbered independently of the theorem and equation numbers.

| Example | Page | What we check in Lean | Selected declarations |
| --- | ---: | --- | --- |
| A | 2 | Approximation in L² and simultaneous weak-star tests starting at the fifth iterate, shrinking indicators and failure of norm separability in L∞ | `fifth_L2`, `finite_tests`, `simultaneous_halves`, `bar_norm`, `fourth_indicator`, `all_finite`, `weak_zero`, `nonseparable`, `iterates` |
| B | 4 | Both endpoint contractions, positivity, preservation of the integral, the tie at height two, the original integral 11/4 and the attained supremum 13/4 | `Four.contraction`, `Four.positive`, `Four.preserves`, `Four.matrix`, `Four.selection`, `Four.at_half`, `Four.pairings`, `Four.sharp_value` |
| C | 5 | The integral up to an arbitrary cutoff, the exact values at exp(−14) and exp(−62), and exclusion of all conjugate Lebesgue exponents | `LogPair.truncated`, `LogPair.cutoff`, `LogPair.values`, `LogPair.no_exponents` |
| D | 6 | The weighted transpose on arbitrary complex cell values, sharp endpoint bounds, and the test values 6 and 12 | `Worked.transpose`, `Worked.transpose_values`, `Two.weights`, `Two.sharp` |
| E | 7 | At least twelve common good words for two arbitrary nonnegative error tables satisfying the bounds, and the remaining quarter of the margin | `Words.count`, `Words.bound`, `Words.common`, `Worked.margin`, `margin_identity` |
| F | 10 | The operator square, eigenvectors and both plotted root pairs, all moments, the scalar transform, the nonzero spectrum and the exact positive radius squared | `Worked.eigenvalues`, `Worked.real_roots`, `Worked.imaginary_roots`, `Two.square`, `Two.coefficients`, `Two.transform`, `Two.spectrum_test`, `Two.radius_sq` |
| G | 12 | The actual faster dimensions 1, 4 and 21, the stage bound and the seventh power estimate | `Fast.sizes`, `Fast.seventh`, `Worked.stages`. The Lean schedule indexes the first transition at zero. |
| H | 12 | Four polynomial roots and their moduli, five radii, the two safe circles and the single-factor bound | `Worked.grid`, `Circles.roots`, `Circles.moduli`, `Circles.degree`, `Circles.distance`, `Circles.safe`, `Circles.excluded`, `Circles.productBound` |
| I | 13 | A proper norm-closed, weak-star dense orbit span, a normalized annihilator, a zero transform and the contrast with all nonzero integral tests | `orbit_subspace`, `missed`, `integral_contrast`, `fastResponse` |

In the intervening explanations, `word_ten` and `ratio` give the two bisections and unchanged weight ratio in Figure 5. The full separation proof uses the descendant construction. The results `initial_moment` and `third` give the disjoint-set calculation and the contribution of the third iterate on page 9. The illustration there is conditional on a positive third moment. The general strict positivity theorem does not require that particular index.

We checked the printed examples against the formal statements. In Example C the Lean proof computes the truncated integral by an antiderivative and states divergence as failure of Lebesgue membership. The prose uses the equivalent substitution in improper integrals. Half-open quarter intervals in Example B differ from the drawn intervals only at null sets. In Example F the eigenvector calculation includes zero. The resolvent test concerns nonzero spectral parameters.

## Reproduction

Extract the archive. The first command below verifies its checksums, reassembles the three main proof files and checks the recorded axiom and kernel reports against the sources. The remaining commands run a fresh Lean build and kernel replay for both schedules and all six example files. They require Git, Python 3, Elan and Lake. The first dependency setup needs network access.

```text
python verify.py
cd baseline/lean-lp
lake exe cache get
lake build +KomorebiLp.PositiveTheorem
lake env python ../../lean/replay.py --examples --record ../../fresh-checks --emit ../../fresh-sources
```

We used Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The ordinary and faster proofs share results and must be loaded separately. The main proof files match their earlier successful local build and kernel reports. We retained the finite example checks and ran Lean and the kernel audit on the five additional example modules. Across the six example files, the logs record 100 named checks and 244 replayed local declarations, including auxiliary definitions and generated proofs. The reported axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`.

The checks concern the formal statements and proofs. The source guide explains equivalent arguments, the real-valued realizations and the treatment of the generated executable helper in the main proof. We used AI assistance for the mathematics, writing, figures and formalization. The proofreading and verification are author-side checks. We make no claim of independent peer review. The [repository rights statement](../RIGHTS.md) and [third-party notices](../THIRD_PARTY_NOTICES.md) accompany this material.

## Download checksums

| File | SHA-256 |
| --- | --- |
| PDF | `8930ab9b6c785795ea72f4cb745e27e8150be04e5f1776390a8c592864561cf2` |
| ZIP | `06ede2a553a64c8d0420d497c3c9439697857d38af843f8111ead7bba3e93ba2` |
