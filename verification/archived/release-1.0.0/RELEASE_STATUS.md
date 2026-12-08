# Release readiness — version 1.0.0

**Assessment: ready to upload and share as a research preprint with reproducible
proof sources.** No unresolved mathematical or build blocker was identified in
the reviewed package. This assessment concerns the stated results and the
included evidence; it is not external peer review or a novelty determination.

Author: **Komorebi P.** · Review date: **December 7, 2026**.

| Component | Observed result | Evidence |
| --- | --- | --- |
| Written mathematics | Full positive interval proof, full half-line proof, and full atomic recurrence reviewed; no confirmed internal mathematical defect found. External proof inputs checked at their exact revisions. | [Final review](docs/FINAL_REVIEW.md), [source verification](docs/SOURCE_VERIFICATION.md) |
| Main manuscript | Publication copy, complete proof and dependency section; 12 pages. | [PDF](manuscript/Komorebi_Invariant_Subspaces.pdf) |
| Atomic companion | Complete weighted recurrence typeset as a standalone 7-page manuscript. | [PDF](manuscript/Komorebi_Atomic_Sequence_Spaces.pdf) |
| Half-line companion | Complete 6-page manuscript; author metadata and incorrect source anchor corrected. | [PDF](manuscript/Komorebi_Coupled_Nilpotent_Blocks.pdf) |
| PDF build and layout | All three compiled; no unresolved reference/citation, missing-glyph, or overfull-box gate failure; all 25 pages inspected in rendered form. | [Build receipt](verification/current/pdf-build.json), [visual review](verification/current/pdf-visual-review.json) |
| Lebesgue Lean replay | Fresh build passed with Lean 4.34.1; 103 local modules; 157 axiom records. Required positive and half-line declarations present. | [Status](verification/current/lean-lp/status.json), [required declarations](verification/current/lean-lp/required-declarations.json) |
| Atomic Lean replay | Fresh replay passed with Lean 4.37.0-rc2; all 55 local modules; 63 axiom records; both signed-grid dependency assertions passed. | [Status](verification/current/lean-atomic/status.json) |
| Axiom audit | Printed records in both replays use only `propext`, `Classical.choice`, and `Quot.sound`. | Raw logs and parsed records in the two status directories above |
| Exact finite Python | All eight suites and eight arithmetic benchmarks passed; the stable implementation was also rerun in a separate review lane. | [Results](python/results/finite-002/results.json), [provenance](python/results/finite-002/manifest.json) |
| Packaged proof sources | All 126 packaged Lean files match their supplied counterparts byte for byte. | [Source preservation](verification/current/source-preservation.json) |
| Release structure | Local links, required files, source/receipt correspondence, and source inventory checked. | [Package check](verification/current/package-check.json) |

## Remaining publication choices

The original work has no newly selected project-wide reuse license. All relevant
third-party notices and license texts are retained. The author can select a
reuse license for original material separately; see [RIGHTS.md](RIGHTS.md).

The package includes a GitHub Actions workflow, but no repository has been
uploaded or changed during preparation. Its first public CI result must be
obtained at the eventual uploaded commit. No repository URL or DOI has been
invented in the citation metadata.

## Claims that must remain precise when sharing

- The positive interval theorem gives one compatible operator across the full
  exponent range and both scalar fields.
- The atomic constructions choose an operator separately for each exponent
  and field. Their formal real and $c_0$ routes use the stated upstream inputs.
- Density at the bounded endpoints is weak-star density for the specified
  predual pairing.
- The Python checks establish their explicitly bounded finite assertions.
- The fresh Lean evidence checks the actual named formal statements and their
  proof dependencies. Neither compilation nor finite testing certifies novelty
  or replaces external mathematical scrutiny.

The [theorem map](docs/THEOREM_MAP.md) and [reproduction guide](docs/REPRODUCIBILITY.md)
are the authoritative short guides to these distinctions.

