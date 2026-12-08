# Release readiness — unified manuscript edition 1.1.0

**Current assessment: the complete combined manuscript has passed full-source
proofreading, proof-content coverage review, the PDF build gate, inspection of
all 23 rendered pages, and all 13 package checks. It is editorially ready to
circulate as a preprint.**

Author: **Komorebi P.** · Manuscript date: **December 7, 2026**
(America/Chicago). Machine receipts retain their actual UTC timestamps.

The publication artifact is one continuous manuscript:
[complete PDF](manuscript/Komorebi_Invariant_Subspaces_Complete.pdf) and
[editable LaTeX](manuscript/Komorebi_Invariant_Subspaces_Complete.tex).
It incorporates all three full constructions, with internal cross-references,
eight sections, and one seven-entry bibliography.

| Component | Observed result | Evidence |
| --- | --- | --- |
| Combined-source proofreading | Entire continuous source read; all three reported local wording/notation findings corrected and reread; no unresolved proofreading defect. | [Proofreading pass](verification/review/combined-proofread.md) |
| Proof-content integration | Complete positive, half-line, and atomic arguments retained, together with realification, transpose, and formal half-line reweighting arguments; no unresolved integration defect in the reviewed snapshot. | [Coverage pass](verification/review/combined-coverage.md), [assembly check](verification/current/manuscript-assembly.json) |
| Complete manuscript | One 23-page article; one abstract, contents, eight sections, and seven bibliography entries. | [PDF](manuscript/Komorebi_Invariant_Subspaces_Complete.pdf) |
| PDF build | Successful Tectonic compilation; no unresolved reference/citation, missing-character, or overfull-box gate failure. | [Build receipt](verification/current/pdf-build.json) |
| Visual review | All 23 pages inspected; selected pages also checked at full rendered size; no unresolved layout defect or text box outside a page. | [Visual review](verification/current/pdf-visual-review.json) |
| Lebesgue Lean evidence retained from release 1.0.0 | Successful recorded Lean 4.34.1 replay; 103 local modules and 157 axiom records; required positive and half-line declarations present. | [Status](verification/current/lean-lp/status.json), [required declarations](verification/current/lean-lp/required-declarations.json) |
| Atomic Lean evidence retained from release 1.0.0 | Successful recorded Lean 4.37.0-rc2 replay; 55 local modules and 63 axiom records; signed-grid dependency assertions passed. | [Status](verification/current/lean-atomic/status.json) |
| Axiom evidence retained from release 1.0.0 | Printed axiom sets in both replays contain only `propext`, `Classical.choice`, and `Quot.sound`. | Raw logs and parsed records in the two status directories above |
| Exact finite Python evidence retained from release 1.0.0 | All eight suites and eight arithmetic benchmarks passed; the stable implementation was also rerun in a separate internal review lane. | [Results](python/results/finite-002/results.json), [provenance](python/results/finite-002/manifest.json) |
| Packaged Lean sources | All 126 packaged Lean files are preserved byte for byte from the supplied source; the two recorded closures share 32 files. | [Source preservation](verification/current/source-preservation.json) |
| Release structure | All 13 edition 1.1.0 checks passed, including live links, manuscript structure, source/receipt hashes, and final review correspondence. | [Package check](verification/current/package-check.json) |

The Lean and finite Python sources have not changed, and neither execution was
repeated for this editorial integration. The current assembly check compares
protected mathematical expressions in order; it is not a semantic proof audit.
The independent source reviews and the earlier full mathematical review supply
the separate review evidence. See [final review](docs/FINAL_REVIEW.md) and the
[archived release 1.0.0 review](verification/archived/release-1.0.0/docs/FINAL_REVIEW.md).

## Publication status and claim scope

No GitHub repository was created or changed during preparation. The included
workflow has no claimed public CI run for an uploaded commit. No DOI, journal
acceptance, novelty determination, or external peer review is implied.

No new project-wide reuse license has been selected for the original material.
The existing third-party licenses and notices are retained; see
[RIGHTS.md](RIGHTS.md).

The positive interval theorem is simultaneous across the full exponent range
and both fields. The signed half-line theorem is simultaneous across finite
exponents. Atomic operators are chosen separately for each exponent and field.
At both bounded endpoints the density conclusion is weak star for the stated
predual pairing. The direct written real and $c_0$ recurrence and their
alternative formal existence proofs have different dependency paths.

The [theorem map](docs/THEOREM_MAP.md) and
[reproduction guide](docs/REPRODUCIBILITY.md) give the precise statements and
evidence boundaries.
