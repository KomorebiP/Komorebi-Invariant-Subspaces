# Reproducing this release

All commands below run from the release root. The source code and complete
written arguments are included. Lean, Mathlib, and fetched upstream projects
are external build dependencies and are not bundled.

## Exact finite Python checks

Requirements: Python 3.10 or later. No third-party Python packages are needed.

```bash
mkdir -p build
python3 python/verify.py --unit-tests --output build/python-local.json
python3 python/check_provenance.py
```

The first command runs eight mathematical suites and eight arithmetic benchmarks.
It returns a failure status if a finite assertion fails. The second command
checks that the delivered code and recorded result files match the hashes from
the recorded run; it does not rerun the mathematics. The source hashes are also
recorded before and after each fresh run. See [the contract](../python/contract.json)
and [the detailed guide](../python/README.md).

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

The driver checks the compiler and Mathlib pins, builds the library, and runs
the axiom audit. It requires the final interval and half-line declarations to
appear in the audit. Its axiom allowlist is `propext`, `Classical.choice`, and
`Quot.sound`. The source hashes, commands, exit codes, logs, and parsed axiom
records are written to the selected evidence directory.

## Lean on atomic sequence spaces

This uses a separate compiler and dependency checkout. Do not copy `.olean`
files from the Lebesgue build into this environment.

```bash
mkdir -p build/transitive-operators
git -C build/transitive-operators init
git -C build/transitive-operators remote add origin https://github.com/CoolRmal/transitive-operators.git
git -C build/transitive-operators fetch --depth 1 origin 370686330be62860af62527c9f4aa1683fb56afe
git -C build/transitive-operators checkout --detach FETCH_HEAD
python3 scripts/replay_lean.py atomic --lin-project build/transitive-operators --logs build/lean-atomic-local
```

Use a fresh checkout for the commands above. The argument `--lin-project`
retains a historical name; the pinned repository credits CoolRmal.

| Dependency | Exact version |
| --- | --- |
| Lean | `4.37.0-rc2` |
| Mathlib | `0c200c9b54fe785fbaeea52be8f47c60245788bc` |
| Upstream | `CoolRmal/transitive-operators` at `370686330be62860af62527c9f4aa1683fb56afe` |
| Local replay | 55 modules, including shared finite-grid sources and the signed-dependency checker |

The driver rejects a different upstream revision, tracked changes in that
checkout, a wrong compiler or Mathlib pin, or an alternate `LEAN_PATH`. It builds
the required upstream targets and compiles local modules in dependency order
into a fresh output directory. Shared sources are recompiled under this
compiler. The final proof-term dependency checks ensure that the complex signed
result actually uses the signed-grid construction. The same axiom allowlist
applies.

To inspect the local dependency plans without compiling:

```bash
python3 scripts/replay_lean.py lp --plan
python3 scripts/replay_lean.py atomic --plan
```

Plan mode explicitly reports `kernel_checked: false`.

## Manuscripts

The three `.tex` files in `manuscript/` are self-contained. Install either
TeX Live with latexmk and the standard AMS, Latin Modern, microtype, TikZ,
enumitem, geometry, and hyperref packages, or Tectonic.

```bash
python3 scripts/build_manuscripts.py --engine latexmk
```

Alternatively:

```bash
python3 scripts/build_manuscripts.py --engine tectonic
```

The recorded release build used Tectonic 0.17.0. The script checks compilation
status and logs for overfull boxes, missing characters, undefined control
sequences, and unresolved references/citations. It copies a PDF into the public
manuscript directory only after those checks pass. A visual review is recorded
separately. The supplied collected PDF is a bookmarked concatenation of the
three individual PDFs; it adds no mathematical text.

To regenerate the optional collected PDF, install the dependency pinned in
`requirements-docs.txt` in your document-build Python environment and run
`python3 scripts/collect_manuscripts.py`. This dependency is used only for PDF
assembly; the finite mathematical companion uses the standard library alone.

PDF metadata or a different TeX engine may change the PDF byte hash. Compare
source hashes and inspect the new document as well as checking its build log.

## Package checks and continuous integration

```bash
python3 scripts/check_release.py
```

This checks required files, local Markdown links, public author metadata, the
126-file Lean inventory, recorded proof-source hashes, finite-run status, and
source correspondence for the PDF receipts. It does not rerun Lean and does not
authenticate external websites. Its own JSON receipt states that scope.

The [workflow](../.github/workflows/verify.yml) runs three jobs: finite checks and
documents, the Lebesgue proof replay, and the atomic proof replay. Each retains
its logs. The workflow pins its third-party actions by commit and fetches the
atomic upstream at the exact revision above. It does not cache local proof
outputs. An actual GitHub CI run is still required at the eventual uploaded
commit; the prepared package has only the dated local runs documented here.

## Evidence and failure handling

- `verification/current/` contains this review's proof and document receipts.
- `python/results/finite-002/` contains the final exact finite run and its
  provenance manifest.
- `verification/archived/` contains original handover records; those are not
  presented as fresh checks.
- `verification/review/` contains the review passes and their reconciliation.

The first atomic replay attempt stopped during dependency preparation because
another preparation process held a Git index lock. No local proof had begun.
After that process ended, the replay was restarted in fresh output and evidence
directories. Its failed receipt is retained separately from the successful
run. The initial atomic PDF build failed the layout gate; the display and long
identifiers were reflowed and all manuscripts were rebuilt successfully.

The [final review](FINAL_REVIEW.md) records these resolutions and the limits of
the review. Reproduction checks formal statements, finite code assertions, and
document builds; it does not certify priority or external peer review.

