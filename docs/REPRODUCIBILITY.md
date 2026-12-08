# Reproducing the final manuscript and source release

Run the following commands from the release root. The single complete article,
editable source, local proof sources, and finite verification code are included.
Lean, Mathlib, and fetched upstream projects are external build dependencies.

The successful Lean and finite Python runs retained in this edition were
performed for release 1.0.0. Their execution sources are unchanged. The editorial
integration has separate assembly, proofreading, document-build, visual-review,
and package records; it does not claim new Lean or finite-suite executions.

## Complete manuscript

The publication source is
[Komorebi_Invariant_Subspaces_Complete.tex](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex);
its output is
[Komorebi_Invariant_Subspaces_Complete.pdf](../manuscript/Komorebi_Invariant_Subspaces_Complete.pdf).

Install Tectonic, or TeX Live with latexmk and the AMS, Latin Modern, microtype,
TikZ, enumitem, geometry, booktabs, tabularx, xurl, and hyperref packages.

```bash
python3 scripts/build_manuscripts.py --engine tectonic
```

Alternatively:

```bash
python3 scripts/build_manuscripts.py --engine latexmk
```

The driver builds one complete manuscript. It checks compilation status and
logs for overfull boxes, missing characters, undefined control sequences, and
unresolved references or citations before copying the PDF into `manuscript/`.
The plural script name is retained for compatibility.

If checking the delivered distribution, run `python3 scripts/check_release.py`
before either build command. The package gate validates the exact reviewed PDF;
rebuilding may change its byte hash even when the LaTeX source is unchanged.

The
[recorded build receipt](../verification/current/pdf-build.json) identifies
the exact source and PDF hashes. Visual inspection is recorded separately in
[the visual-review receipt](../verification/current/pdf-visual-review.json).
PDF metadata and TeX-engine differences can change the PDF byte hash; inspect
the rendered result as well as checking its source and log.

The original three-document edition is archived for provenance. The current
article is compiled directly from one continuous LaTeX source.

## Exact finite Python checks

Requirements: Python 3.10 or later. No third-party Python packages are needed.

```bash
mkdir -p build
python3 python/verify.py --unit-tests --output build/python-local.json
python3 python/check_provenance.py
```

The first command runs eight mathematical suites and eight arithmetic
benchmarks. It fails if a finite assertion fails. The second checks delivered
code and recorded-result hashes; it does not rerun the mathematics. Source
hashes are also recorded before and after execution. See
[the contract](../python/contract.json) and [Python guide](../python/README.md).

## Lean on Lebesgue spaces

Requirements: Git, Python, Lean's elan launcher, and network access for the
pinned compiler, dependencies, and Mathlib cache.

```bash
python3 scripts/replay_lean.py lp --logs build/lean-lp-local
```

| Dependency | Exact version |
| --- | --- |
| Lean | `4.34.1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Local import closure | 103 modules, including the axiom audit entry point |

The driver checks the pins, builds the library, and runs the axiom audit.
It requires the final positive interval and half-line declarations. The
allowlist is `propext`, `Classical.choice`, and `Quot.sound`. It records source
hashes, commands, exit codes, logs, and parsed axiom records in the selected
evidence directory.

## Lean on atomic sequence spaces

This uses a separate compiler and dependency checkout. Shared sources are
recompiled under that compiler; outputs from the Lebesgue build cannot be reused.

```bash
mkdir -p build/transitive-operators
git -C build/transitive-operators init
git -C build/transitive-operators remote add origin https://github.com/CoolRmal/transitive-operators.git
git -C build/transitive-operators fetch --depth 1 origin 370686330be62860af62527c9f4aa1683fb56afe
git -C build/transitive-operators checkout --detach FETCH_HEAD
python3 scripts/replay_lean.py atomic --lin-project build/transitive-operators --logs build/lean-atomic-local
```

Use a fresh checkout. The argument `--lin-project` retains a historical name;
the pinned repository credits CoolRmal.

| Dependency | Exact version |
| --- | --- |
| Lean | `4.37.0-rc2` |
| Mathlib | `0c200c9b54fe785fbaeea52be8f47c60245788bc` |
| Upstream | `CoolRmal/transitive-operators` at `370686330be62860af62527c9f4aa1683fb56afe` |
| Local replay | 55 modules, including 32 shared finite-grid sources and the signed-dependency checker |

The driver rejects a different revision, tracked upstream changes, a wrong
compiler or Mathlib pin, or an alternate `LEAN_PATH`. It builds the required
upstream targets and compiles local modules in dependency order into a fresh
output directory. Final proof-term dependency checks ensure that the complex
signed result uses the signed-grid construction. The same axiom allowlist applies.

To inspect dependency plans without compiling:

```bash
python3 scripts/replay_lean.py lp --plan
python3 scripts/replay_lean.py atomic --plan
```

Plan mode explicitly reports `kernel_checked: false`.

## Package checks and continuous integration

```bash
python3 scripts/check_release.py
```

The package gate checks required files, current local links, public metadata,
Lean inventory and recorded hashes, finite-run status, and manuscript
source/receipt correspondence. It does not rerun Lean, rerun the finite suites,
or authenticate external websites. Its JSON receipt states its scope.

Run this gate on the delivered snapshot before rebuilding. The visual-review
receipt identifies both the source and the exact PDF inspected. A regenerated
PDF needs its own visual review and updated receipt before it can satisfy that
release gate; a successful compilation alone does not replace visual review.

The [workflow](../.github/workflows/verify.yml) checks the delivered snapshot
immediately after checkout, then runs finite checks and the complete-manuscript
build. Separate jobs run the Lebesgue replay and atomic replay. It pins
third-party actions by commit and fetches the exact atomic upstream revision.
No GitHub repository was uploaded or changed during preparation. A public CI
result can be reported only after an actual run at the uploaded commit.

## Evidence and failure handling

| Location | Scope |
| --- | --- |
| `verification/current/lean-lp/` and `verification/current/lean-atomic/` | Preserved successful release 1.0.0 execution receipts, raw logs, and source hashes |
| `python/results/finite-002/` | Preserved exact finite run and provenance |
| `verification/current/manuscript-assembly.json` | Historical combined-source expression-preservation check (edition 1.1.0) |
| `verification/current/pdf-build.json` and `pdf-visual-review.json` | Present combined-manuscript build and visual review |
| `verification/review/combined-*.md` and `combined-reconciliation.json` | Historical combined-source proofreading, proof-content coverage, and reconciliation |
| `verification/archived/release-1.0.0/` | Earlier publication manuscripts, documentation, and document/package receipts |
| Other records in `verification/archived/` | Original supplied handover evidence |

The first combined PDF build failed its layout gate on four long verification
lines. Enabling long-path wrapping resolved those lines, and the subsequent
build passed. The failed receipt and log remain in
`verification/current/first-combined-build/`.

The earlier atomic dependency-preparation lock failure, initial document
overflow, and package-check bootstrap failure remain documented in
[the archived review](../verification/archived/release-1.0.0/docs/FINAL_REVIEW.md).
Those failed attempts are distinct from the successful execution receipts.

The [final review](FINAL_REVIEW.md) gives the present review status.
Reproduction checks formal statements, finite assertions, and document
construction; it does not establish publication priority or external peer review.

The current editorial reconstruction is recorded in `verification/current/editorial-edits.json`. Run `python3 scripts/assemble_manuscript.py` to regenerate the exact current LaTeX source from the frozen combined edition. The earlier assembly and its records are retained without changing the historical reviewed source hashes.
