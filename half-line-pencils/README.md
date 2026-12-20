# Rank-one spectral prescription and cyclicity on the half-line

Komorebi P. · 19 December 2026 · Research manuscript and Lean companion

Read the [18-page paper](paper/HalfLinePencils.pdf) or its [AMS LaTeX source](paper/HalfLinePencils.tex). The [mathematical review](REVIEW.md) records the proof obligations and the [formalization map](FORMALIZATION.md) matches them to Lean declarations.

## Result

For given nonzero factors of an integral rank-one map in the intersection of the two endpoint spaces, we construct a common quasinilpotent operator. After adding that map the nonzero spectrum, including algebraic multiplicity, can be prescribed along with a finite list of moments. The unperturbed operator and its integral transpose have dense polynomial tails in the integral duality. Order continuity gives norm density.

Theorem 1.2 lets one request large numbers of simple eigenvalues inside tiny disks at the other nonzero couplings, along subsequences common to the whole scale. Corollary 9.1 constructs a common ordered family of hyperinvariant subspaces. These are statements of the accompanying proof, which has received a self-review only.

[Tcaciuc's Question 2](https://arxiv.org/pdf/1805.03277v2#page=10) already has a negative answer in [Kmita and Lizama, Theorem A](https://hexagonmath.org/pdf/2612.03694#page=2). The focus here is simultaneous realization, localized counts and the resulting common spaces. No priority or external review is claimed. This draft has not been submitted to a journal.

## Formalization status

**The full half-line construction remains open in Lean.** The [formalization guide](FORMALIZATION.md) distinguishes three results.

- [Scalar.prescribe](lean/Scalar.lean) constructs the determinant from an admissible multiset, a finite moment list and countably many shrinking targets.
- [Gauge.prescribe](lean/Gauge.lean) realizes the spectral prescription for arbitrary nonzero rank-one factors on bounded complex sequences. It includes every open sector and the divergence statements. This operator has invariant coordinate tails up to similarity.
- [Reduction.prescribe](lean/Reduction.lean) derives the spectral conclusions, weak tail density and transpose result on a dual pair **assuming the model construction and lift estimates**. Full dual representation yields norm density. The remaining construction has to work on the entire scale.

## Reproducing the checks

With the Lean toolchain manager, Git, Python 3 and network access for dependencies, run these commands from the directory containing this file.

    lake exe cache get
    lake env python verify.py

The Lean toolchain is pinned to 4.34.1 and mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612. The driver compiles all 24 mathematical sources serially into a fresh directory. It then runs a single kernel replay on the entire local dependency graph. The bundled log identifies the source bytes and version used. The checks used pinned cached dependencies on Windows. A new installation may take time and substantial memory to fetch and load mathlib. The package contains no precompiled proofs.

Read the [compiler and kernel log](checks/driver.txt) and the [production checks](checks/production.txt). The expanded audit replayed 1,112 local declarations, including 669 theorem constants. These counts include compiler-generated declarations. The log includes a clean rebuild of the first 21 modules from the [earlier GitHub archive](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/blob/495f5a29c817b03abc2296a1800a82a5dd9db736/half-line-pencils/HalfLinePencils-AMS-Lean.zip), the three additional compilations and the joint replay. The only axioms reached were propext, Classical.choice and Quot.sound.

To regenerate the PDF with Tectonic, run the following command. The source uses the standard amsart class with its bibliography included.

    tectonic --outdir paper paper/HalfLinePencils.tex

The SHA-256 manifest describes the distributed files before any rebuild. Rebuilding a PDF can change metadata. Run the following command to check an unmodified unpacked copy.

    python check_files.py

## Provenance

The manuscript expands the working note Tcaciuc-Q2 of the same date. Its original source SHA-256 was 33e7530a0e4774870a192f16a9d7524d437e287ed6f6ae7cce7102184cca8130. The earlier note and the intermediate 17-page edition have been preserved separately. This edition adds the full generalized eigenspace argument in Lemma 8.1, two explicit changes of variables for the prescribed factors and the original nine-module Lean companion. The current 24-module companion extends that verification without altering the manuscript.

The Lean companion adapts rank-one and complex-analysis arguments from Komorebi P., Circle, Moments, Series and Roots, and the closed-quotient argument from KomorebiLp.Limit. KernelAudit.lean uses Lean.Replay and was adapted from the earlier distinct-eigenvalues project. Compiling these files does not import the other Komorebi projects. AI assistance is disclosed in the manuscript.
