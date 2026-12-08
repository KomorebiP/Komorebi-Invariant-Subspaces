# Dense polynomial orbits and invariant subspaces

**Komorebi P. · Version 1.0.0 · December 7, 2026**

Research manuscripts, Lean proof sources, and exact finite Python checks for
quasinilpotent operators with dense polynomial orbits on Lebesgue and sequence
spaces. This is a research preprint and reproducible source release. The
[release assessment](RELEASE_STATUS.md) records the checks actually performed;
the [review report](docs/FINAL_REVIEW.md) gives their mathematical scope.

## Read the manuscripts

| Manuscript | Contents | Files |
| --- | --- | --- |
| **Dense polynomial orbits and the invariant subspace problem on $L^p$, $\ell^p$, and $c_0$** | Full positive simultaneous interval construction; overview of the sequence-space results and proof dependencies. | [PDF](manuscript/Komorebi_Invariant_Subspaces.pdf) · [LaTeX](manuscript/Komorebi_Invariant_Subspaces.tex) |
| **Quasinilpotent cyclic operators on atomic sequence spaces** | Full weighted recurrence, finite interpolation input, estimates, and order of the two limits. | [PDF](manuscript/Komorebi_Atomic_Sequence_Spaces.pdf) · [LaTeX](manuscript/Komorebi_Atomic_Sequence_Spaces.tex) · [proof text](manuscript/atomic_proof.md) |
| **Coupled nilpotent blocks on real and complex Lebesgue spaces** | Full signed half-line construction with a common family for all finite exponents and both scalar fields. | [PDF](manuscript/Komorebi_Coupled_Nilpotent_Blocks.pdf) · [LaTeX](manuscript/Komorebi_Coupled_Nilpotent_Blocks.tex) |

The [collected PDF](manuscript/Komorebi_Collected_Manuscripts.pdf) places these
three manuscripts in that order, with navigation bookmarks.

## What the results assert

| Space | Conclusion | Choice of operator |
| --- | --- | --- |
| Real and complex $L^p(0,1)$, $1\le p\le\infty$ | Positive quasinilpotent contractions; every nonzero polynomial orbit is norm dense for finite $p$ and weak-star dense at infinity. | One positive real operator, its restrictions, and its complexification; compatible across all exponents. |
| Real and complex $L^p(0,\infty)$, $1\le p<\infty$ | Quasinilpotent contractions with norm-dense polynomial orbits from every nonzero vector. | One common real matrix sequence; compatible limits across finite exponents and fields. |
| Real and complex counting-measure $\ell^p$, $1\le p<\infty$, and $c_0$ | Quasinilpotent contractions with norm-dense polynomial orbits from every nonzero vector. | Chosen separately for each exponent and field. |
| Real and complex $\ell^\infty$ | Weak-star continuous quasinilpotent contractions with weak-star-dense polynomial orbits from every nonzero vector, for the $\ell^1$ pairing. | Banach transposes of the corresponding $\ell^1$ operators. |

The interval construction is positive. The signed half-line and atomic
constructions do not assert positivity. At the bounded endpoints the topology
is weak star. The [theorem map](docs/THEOREM_MAP.md) identifies the exact public
Lean declarations and distinguishes the direct written atomic proof from the
alternative formal proof routes for real sequence spaces and $c_0$.

## Reproduce the checks

The Python companion requires Python 3.10 or later and only its standard library:

```bash
mkdir -p build
python3 python/verify.py --unit-tests --output build/python-local.json
python3 python/check_provenance.py
```

The eight finite check suites include weighted endpoint bounds, signed and
positive successors, atomic coordinate charts, group weights, reading estimates,
and perturbation budgets. See the [computation contract](python/contract.json)
and [Python guide](python/README.md) for exact domains and exclusions. Finite
tests do not establish the infinite existence or density conclusions.

With Lean's elan launcher, Git, and network access installed:

```bash
python3 scripts/replay_lean.py lp
```

The atomic development uses another pinned compiler and upstream checkout.
Follow the [complete reproduction instructions](docs/REPRODUCIBILITY.md) or the
[atomic Lean guide](lean-atomic/README.md). The two environments must remain
separate. A replay with `--plan` only inspects imports and is not a kernel check.

To rebuild all three PDFs with TeX Live and latexmk, or with Tectonic:

```bash
python3 scripts/build_manuscripts.py --engine latexmk
python3 scripts/check_release.py
```

The [GitHub Actions workflow](.github/workflows/verify.yml) repeats the finite
checks, document build, and both Lean replays. Its public CI run can occur only
after the repository is uploaded. The included dated local receipts are the
evidence for this prepared release.

## Dependencies, authorship, and reuse

The work builds on the finite constructions of Claude/Anthropic and Pedro
Tradacete and the pinned interpolation and sequence-space development credited
to CoolRmal. See [source verification](docs/SOURCE_VERIFICATION.md),
[third-party notices](THIRD_PARTY_NOTICES.md), and [provenance](docs/PROVENANCE.md).
The manuscripts disclose AI assistance. The release review is not external
peer review or a determination of novelty.

Third-party license texts and notices are included. No new project-wide reuse
license for Komorebi P.'s original material has been selected; see
[RIGHTS.md](RIGHTS.md). That choice is independent of the mathematical checks.

Use [CITATION.cff](CITATION.cff) to cite this version. No DOI, journal acceptance,
repository address, or independent endorsement is implied.

