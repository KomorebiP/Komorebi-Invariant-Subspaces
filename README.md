# Counterexamples to the invariant subspace problem on ℓ^p, c₀, L^p(0,1), and L^p(0,∞)

**Komorebi P. · December 2026 source release · December 7, 2026**

[**Read the complete manuscript (PDF)**](manuscript/Komorebi_Invariant_Subspaces_Complete.pdf)
· [Editable LaTeX source](manuscript/Komorebi_Invariant_Subspaces_Complete.tex)

This release presents the positive interval construction, signed half-line
construction, complete atomic recurrence, and transfer arguments in **one
continuous article**. It has one abstract, a table of contents, eight sections,
and one bibliography. The accompanying Lean sources and exact finite Python
checks make the recorded verification reproducible.

The [release assessment](RELEASE_STATUS.md) records the checks actually
performed. The [final proofreading report](docs/FINAL_REVIEW.md) distinguishes
the combined manuscript review from the earlier mathematical and execution
reviews, whose evidence remains included.

## Follow-up papers

[**Rank-one spectral prescription and cyclicity on the half-line**](half-line-pencils/paper/HalfLinePencils.pdf) · December 19, 2026

We prescribe the nonzero spectrum of a rank-one perturbation and finitely many moments across fully symmetric function spaces. The paper also gives local counts of simple eigenvalues and a common family of hyperinvariant half-spaces. The [guide to the twelve figures](half-line-pencils/README.md#guide-to-the-figures) lists the diagrams by section and page. The [131-module Lean companion](half-line-pencils/README.md) constructs the determinant and verifies the spectral and gauge conclusions on bounded sequences. It also proves the weighted shift lemma and derives finite separation from triangular factorizations and row bounds. It constructs the finite polynomial coupling, proves the moment update and iterates the stages in orbit coordinates. [PhysicalRun](half-line-pencils/lean/PhysicalRun.lean) proves all three bounds in (4.2) for the actual successor, verifies the new cuts and iterates in sequence coordinates. [Link.separate](half-line-pencils/lean/SeparationStep.lean) proves the finite tests in (4.4) for the same models. [AdaptiveRun](half-line-pencils/lean/AdaptiveRun.lean) carries the finite tests, margins and power restrictions through the schedule and controls the scalar error allowances. [SequenceGrowth](half-line-pencils/lean/SequenceGrowth.lean) proves (6.1) and the sparse power estimates in the sup operator norm on bounded sequences. [The dyadic construction](half-line-pencils/FORMALIZATION.md#moments-and-the-dyadic-starting-vector) proves moment matching, constructs the exhausting partitions and identifies a common starting function. [IntegralRun](half-line-pencils/lean/IntegralRun.lean) gives a nonzero limit density and exact integral moments at late cuts. [StepLimits](half-line-pencils/lean/StepLimits.lean) verifies the transpose identity on the union of the step spaces and convergence of both repeated actions in L¹ and uniformly on each step input. [HalfLineSpectrum](half-line-pencils/lean/HalfLineSpectrum.lean) proves spectral prescription, multiplicities, moments, localized counts and gauge conclusions on L¹(0,∞) for any nonzero vector and nonzero continuous linear functional with compatible initial moment. Injectivity, cyclicity and the simultaneous construction remain open in Lean. The weak density and transpose conclusions for a dual pair still require the model construction and lift estimates. The [formalization guide](half-line-pencils/FORMALIZATION.md) lists the remaining steps for the simultaneous half-line theorem.

[LaTeX source](half-line-pencils/paper/HalfLinePencils.tex) · [Paper, proofs and replay logs (ZIP)](half-line-pencils/HalfLinePencils-AMS-Lean.zip)

[**Positive operators and cyclicity on fully symmetric spaces**](fully-symmetric/Positive-symmetric-verified.pdf) · December 19, 2026

We extend the positive interval construction to fully symmetric spaces, characterize norm density of orbit tails and study integral rank-one perturbations. The expanded paper includes eight figures and nine worked examples. Its [proof guide and Lean package](fully-symmetric/README.md) accompany the paper. The original [v1.1.1 release](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/releases/tag/v1.1.1) remains available.

## Reading guide

| Sections | Contents |
| --- | --- |
| 1 | Introduction, theorem statements, polynomial orbits, and endpoint topologies |
| 2–4 | Complete positive simultaneous construction on the unit interval |
| 5 | Complete signed construction on the half-line, with a common finite-exponent schedule |
| 6 | Complete atomic finite input, weighted recurrence, group estimate, and limiting argument |
| 7 | Realification, alternative null-sequence input, and the full weak-star transpose argument |
| 8 | Written-to-formal proof correspondence, dependencies, and verification scope |

The earlier three-document edition is retained under
`verification/archived/release-1.0.0/` for provenance. The complete manuscript above is the publication and citation target. The preceding combined edition is retained under `verification/archived/release-1.1.0/`.

## What the results assert

| Space | Conclusion | Choice of operator |
| --- | --- | --- |
| Real and complex $L^p(0,1)$, $1\le p\le\infty$ | Positive quasinilpotent contractions; every nonzero polynomial orbit is norm dense for finite $p$ and weak-star dense at infinity. | One positive real operator, its restrictions, and its complexification; compatible across all exponents. |
| Real and complex $L^p(0,\infty)$, $1\le p<\infty$ | Quasinilpotent contractions with norm-dense polynomial orbits from every nonzero vector. | One common real matrix sequence; compatible limits across finite exponents and fields. |
| Real and complex counting-measure $\ell^p$, $1\le p<\infty$, and $c_0$ | Quasinilpotent contractions with norm-dense polynomial orbits from every nonzero vector. | Chosen separately for each exponent and field. |
| Real and complex $\ell^\infty$ | Weak-star continuous quasinilpotent contractions with weak-star-dense polynomial orbits from every nonzero vector, for the $\ell^1$ pairing. | Banach transposes of the corresponding $\ell^1$ operators. |

The interval construction is positive. Positivity is not asserted for the
signed half-line or atomic constructions. At the bounded endpoints the
invariant-subspace conclusion concerns weak-star-closed subspaces. The
[theorem map](docs/THEOREM_MAP.md) identifies the public Lean declarations and
the alternative formal proof routes for real sequence spaces and $c_0$.

## Reproduce the checks

The Python companion requires Python 3.10 or later and only its standard library:

```bash
mkdir -p build
python3 python/verify.py --unit-tests --output build/python-local.json
python3 python/check_provenance.py
```

The eight finite suites and eight arithmetic benchmarks have explicit finite
domains. See the [computation contract](python/contract.json) and
[Python guide](python/README.md). They do not establish the infinite existence
or density conclusions.

With Lean's elan launcher, Git, and network access installed:

```bash
python3 scripts/replay_lean.py lp
```

The atomic development uses another pinned compiler and upstream checkout.
Follow the [reproduction guide](docs/REPRODUCIBILITY.md) or
[atomic Lean guide](lean-atomic/README.md). The environments remain separate.
A replay with `--plan` inspects imports without a kernel check.

To check the delivered release snapshot, then rebuild the single complete
manuscript with Tectonic:

```bash
python3 scripts/check_release.py
python3 scripts/build_manuscripts.py --engine tectonic
```

The build driver also accepts `--engine latexmk`. Its plural filename is
retained for command compatibility; edition 1.1.1 builds one manuscript.
Run the package check before rebuilding: its visual-review record identifies
the exact delivered PDF. A regenerated PDF may have a different byte hash and
requires its own visual review before an updated release is packaged.

The Lean and Python execution sources are unchanged from the successful
recorded runs for release 1.0.0. The final editorial pass preserves those execution sources. The fresh PDF build, visual review, and package checks have separate records.

The [GitHub Actions workflow](.github/workflows/verify.yml) runs the finite
checks, document build, and both Lean replays. No GitHub repository has been
uploaded or changed during preparation; a public CI result requires a run at
the eventual uploaded commit.

## Dependencies, authorship, and reuse

The work builds on the finite constructions of Claude/Anthropic and Pedro
Tradacete and the pinned interpolation and sequence-space development credited
to CoolRmal. See [source verification](docs/SOURCE_VERIFICATION.md),
[third-party notices](THIRD_PARTY_NOTICES.md), and
[provenance](docs/PROVENANCE.md). The manuscript discloses AI assistance.
The release review is not external peer review or a determination of novelty.

Third-party license texts and notices are included. No new project-wide reuse
license for Komorebi P.'s original material has been selected; see
[RIGHTS.md](RIGHTS.md).

Use [CITATION.cff](CITATION.cff) to cite this edition. No DOI, journal acceptance,
repository address, or independent endorsement is implied.
