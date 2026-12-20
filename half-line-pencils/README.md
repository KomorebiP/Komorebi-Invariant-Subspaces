# Rank-one spectral prescription and cyclicity on the half-line

Komorebi P. · 19 December 2026 · Research manuscript and Lean companion

Read the [illustrated 25-page paper](paper/HalfLinePencils.pdf) or its [AMS LaTeX source](paper/HalfLinePencils.tex). The [mathematical review](REVIEW.md) records the proof obligations, and the [formalization map](FORMALIZATION.md) matches them to Lean declarations.

## Guide to the figures

All 21 diagrams are drawn in the LaTeX source. Each figure appears on the page that first refers to it.

| Section | Figure | Page | What to look for |
|---|---|---|---|
| 1 | 1 | 2 | How selected disks approach zero in a sector |
| 1 | 2 | 3 | Why applying each map twice gives (2, 0) in one case and (0, 0) in the other |
| 2 | 3 | 4 | How sorting changes a matched sum from 17 to 27 |
| 2 | 4 | 5 | How clipping at 3 splits the area 13/2 into 2 and 9/2 |
| 3 | 5 | 6 | Why a three-step shift crosses one block boundary |
| 3 | 6 | 7 | Which entries remain inside each triangular block |
| 4 | 7 | 8 | Where the two copies of the old vector go |
| 4 | 8 | 10 | Why the selected blocks move away from the diagonal |
| 4 | 9 | 11 | Which Taylor coefficients stay fixed |
| 4 | 10 | 12 | Which error bound applies on each diagonal of the coefficient array |
| 5 | 11 | 14 | How a disk changes under reciprocation |
| 5 | 12 | 15 | How the errors compare with the radius in the Rouché argument |
| 6 | 13 | 16 | When the construction returns to each request |
| 6 | 14 | 16 | How opposite signs isolate the first and last blocks |
| 6 | 15 | 17 | How the bisected cells are grouped by position |
| 7 | 16 | 19 | Why four of the eight paths pass the tests in the example |
| 7 | 17 | 20 | How much of the separation bound survives averaging and errors |
| 8 | 18 | 21 | How reciprocal images of points on a vertical line lie on a circle |
| 8 | 19 | 22 | Why an order-four zero gives a chain of length four |
| 8 | 20 | 23 | Why the vectors and rows travel in opposite directions under similarity |
| 9 | 21 | 24 | How the even and odd indices give independent families in the subspace and quotient |

## Result

For given nonzero factors of an integral rank-one map in the intersection of the two endpoint spaces, we construct a common quasinilpotent operator. We can prescribe the nonzero spectrum after perturbation, the algebraic multiplicities, and a finite list of moments. The unperturbed operator and its integral transpose have dense polynomial tails in the integral duality. Order continuity gives norm density.

Theorem 1.2 lets one request large numbers of simple eigenvalues inside tiny disks at the other nonzero couplings, along subsequences common to the whole scale. Corollary 9.1 constructs a common ordered family of hyperinvariant subspaces. These are statements of the accompanying proof, which has received a self-review only.

[Tcaciuc's Question 2](https://arxiv.org/pdf/1805.03277v2#page=10) already has a negative answer in [Kmita and Lizama, Theorem A](https://hexagonmath.org/pdf/2612.03694#page=2). The focus here is simultaneous realization, localized counts, and the resulting common spaces. No priority or external review is claimed. This draft has not been submitted to a journal.

## Formalization status

**Lean verifies the L¹ counterexample to Tcaciuc’s second question.** [tcaciuc_projection](lean/HalfLineSpectrum.lean) gives an operator T with no nontrivial closed invariant subspace and a nonzero rank-one projection F for which both T and T + F are quasinilpotent. This result has no model assumptions.

**Lean proves the simultaneous theorem with the paper’s rearrangement hypothesis.** [rearrangement_theorem](lean/RearrangementTheorem.lean) chooses one pair of operators before the space X. It proves weak density of every orbit tail for both actions and norm density for both when the norm is order continuous. The prescribed rank-one factors, moments, spectrum, multiplicities, subsequences, and simple eigenvalues work across the scale.

The [proof guide](FORMALIZATION.md#the-simultaneous-half-line-theorem) gives the exact hypotheses and the correspondence with Theorems 1.1 and 1.2. [OnScale](lean/ScaleAction.lean) uses the full integral associate constructed from X. [associate_iff](lean/AssociateNorm.lean) proves the absolute-integral norm criterion. [common_membership](lean/HalfLinePencils.lean) identifies the same cuts on overlapping spaces.

[FullSymmetry](lean/FullSymmetry.lean) converts between the rearrangement and K-functional formulations in both directions. [OptimalDecomposition](lean/OptimalDecomposition.lean) proves that clipping at x*(t) gives a minimizing decomposition. [InfinityDual](lean/InfinityDual.lean) identifies the L¹ dual isometrically with mathlib’s L∞ over the half-line. [EndpointIdentities](lean/EndpointIdentities.lean) shows that the concrete endpoint actions agree on the intersection.

The [proof of Lemma 3.1](lean/ShiftCyclic.lean) establishes density in the coordinate tail for the weighted block shift. The [separation argument](lean/NormalizedTests.lean) yields a finite family of contractive monomials with a common positive margin. [FlagRecovery](lean/FlagRecovery.lean) derives its coordinate hypotheses from triangular factorizations and the two row bounds in (4.5).

[RowCorrection](lean/RowCorrection.lean) proves the weighted error estimate in §4 with η chosen before d. [ProvisionalRows](lean/ProvisionalRows.lean) checks the diagonal cancellation and applies the coordinate bound. The final weight replacement preserves every weighted row and has arbitrarily small total cost under the stated estimates. The same weights give the separation tests for the prescribed change of basis. [KrylovCoupling](lean/KrylovCoupling.lean) constructs the finite polynomial matrices, and [LogUpdate](lean/LogUpdate.lean) proves the coefficient identities.

[PrefixCancellation](lean/PrefixCancellation.lean) gives the exact cancellation in the last column. [DiagonalBounds](lean/DiagonalBounds.lean) sums the remaining diagonals in both directions. Given the prefix estimates and a power bound on the old operator, [UniformTails](lean/UniformTails.lean) controls the two restrictions and the defect after small perturbations.

[PhysicalStep](lean/PhysicalStep.lean) now constructs the signed diagonal and the actual change of basis, verifies the two block tails, and proves the row estimate in (4.2) and the moments of the conjugated operator. The [proof map](FORMALIZATION.md#choosing-the-diagonal-and-the-block-operators) explains the parameter choices.

[OrbitSchedule](lean/OrbitSchedule.lean) constructs an entire run in orbit coordinates. It starts from the prescribed moments and retains the adjusted weights and rows at each step. [CoupledPowers](lean/CoupledPowers.lean) proves the d-step power identity and checks the orbit moments. [PhysicalRun](lean/PhysicalRun.lean) proves all three estimates in (4.2) for the successor in sequence coordinates and constructs a run with admissible cuts. The [proof map](FORMALIZATION.md#the-three-estimates-and-the-iteration-in-sequence-coordinates) traces the basis changes, operator identities, and moment bounds. [Link.separate](lean/SeparationStep.lean) proves (4.4) for these same successors with the specified tail tolerance. The [separation proof](FORMALIZATION.md#separation-for-the-constructed-successor) includes both triangular factorizations. [AdaptiveRun](lean/AdaptiveRun.lean) schedules the same construction with the [successive tolerances](FORMALIZATION.md#choosing-the-errors-at-successive-stages) of §6 and proves the bound on their tails. [SequenceGrowth](lean/SequenceGrowth.lean) proves splitting and the sparse power estimates on bounded sequences in the sup operator norm. [MomentMatching](lean/MomentMatching.lean) bounds the moments and proves exact agreement at late cuts. The [dyadic construction](FORMALIZATION.md#moments-and-the-dyadic-starting-vector) gives an exhausting partition and a single starting function. [IntegralRun](lean/IntegralRun.lean) verifies eventual integral moments and a nonzero limit density in both the uniform and L¹ norms. [StepLimits](lean/StepLimits.lean) verifies the transpose identity on the union of the step spaces and convergence of both repeated actions in L¹ and uniformly on each step input. [HalfLineSpectrum](lean/HalfLineSpectrum.lean) proves spectral prescription, multiplicities, moments, localized counts, and gauge conclusions on L¹(0,∞) for any nonzero vector and nonzero continuous linear functional with compatible initial moment. [LebesgueCyclic](lean/LebesgueCyclic.lean) proves the L¹ separation test for this construction and transports it through the similarity.

- [Scalar.prescribe](lean/Scalar.lean) constructs the determinant from an admissible multiset, a finite moment list, and countably many shrinking targets.
- [Gauge.prescribe](lean/Gauge.lean) realizes the spectral prescription for arbitrary nonzero rank-one factors on bounded complex sequences. It includes every open sector and the divergence statements. This operator has invariant coordinate tails up to similarity.
- [Reduction.prescribe](lean/Reduction.lean) is an earlier abstract implication for a given dual pair. The final [scale theorem](lean/ScaleTheorem.lean) constructs the operators from the scalar data and proves the required estimates directly.

## Reproducing the checks

With the Lean toolchain manager, Git, Python 3, and network access for dependencies, run these commands from the directory containing this file.

    lake exe cache get
    lake env python verify.py

The Lean toolchain is pinned to 4.34.1, and mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612. The driver compiles all 236 mathematical sources serially into a fresh directory. It then runs a single kernel replay on the entire local dependency graph. The bundled log identifies the source bytes and version used. The checks used pinned cached dependencies on Windows. A new installation may take time and substantial memory to fetch and load mathlib. The package contains no precompiled proofs.

Read the [compiler and kernel log](checks/driver.txt) and the [production checks](checks/production.txt). For the 236-module edition, I compiled 21 new modules against the checked dependencies and replayed all 236 modules together. The replay checked 5,181 local declarations, including 3,861 theorem constants. These counts include generated declarations. The only axioms reached were propext, Classical.choice, and Quot.sound.

To regenerate the PDF with Tectonic, run the following command. The source uses the amsart class and TikZ with the arrows.meta library. The drawings and bibliography are included.

    tectonic --outdir paper paper/HalfLinePencils.tex

The SHA-256 manifest describes the distributed files before any rebuild. Rebuilding a PDF can change metadata. Run the following command to check an unmodified unpacked copy.

    python check_files.py

## Provenance

The manuscript expands the working note Tcaciuc-Q2 of the same date. Its original source SHA-256 was 33e7530a0e4774870a192f16a9d7524d437e287ed6f6ae7cce7102184cca8130. The earlier note and the intermediate 17-page edition have been preserved separately. The 18-page edition added the full generalized eigenspace argument in Lemma 8.1, two explicit changes of variables for the prescribed factors, and the original nine-module Lean companion. The [last unillustrated edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/b30e0a0ffee869bc8f3ad04e270e8709edf62e41/half-line-pencils) includes the expanded 24-module companion. The [first illustrated edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/fab91a8bd4d583eaa336646c7a206a8ba42ec961/half-line-pencils) added the figures. The [next revision](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/c5abce7570b9ccdc650e9ea7ec986470f0cd8a6d/half-line-pencils) added ten modules for the weighted shift and separation. The [37-module edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/32b3e2caaa4db041af885b76e305546249748b1f/half-line-pencils) added coordinate recovery and row estimates. The [142-module edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/36fe1eeba444eadb03d2acfbd05b9b033a191bae/half-line-pencils) proved the forward theorem on L¹. The [215-module edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/a307de327f1bc83588a1b782bcdf19dca577237f/half-line-pencils) gave the simultaneous theorem in the K-functional presentation. The [236-module edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/aa679e1a21431d3ed424d34717212eb68d613a24/half-line-pencils) added 21 modules for the concrete endpoints and the rearrangement formulation.

The [proofread edition](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/a60351437e0203b12aee5b164d0ec10a905717ea/half-line-pencils) corrected grammar and punctuation throughout the paper. The [proofreading record](REVIEW.md#proofreading-of-the-illustrated-paper) describes those checks.

The 25-page edition adds nine vector figures, their captions, and references in the text. The original twelve diagrams, the proofs, and all 236 Lean modules are unchanged. See the [figure checks](REVIEW.md#expanded-illustrations).

The Lean companion adapts rank-one and complex-analysis arguments from Komorebi P., Circle, Moments, Series, and Roots, and the closed-quotient argument from KomorebiLp.Limit. KernelAudit.lean uses Lean.Replay and was adapted from the earlier distinct-eigenvalues project. Compiling these files does not import the other Komorebi projects. AI assistance is disclosed in the manuscript.
