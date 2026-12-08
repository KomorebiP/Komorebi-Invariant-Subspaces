# Final release readiness

**Komorebi P. · December 7, 2026**

The [complete manuscript](manuscript/Komorebi_Invariant_Subspaces_Complete.pdf) and [editable source](manuscript/Komorebi_Invariant_Subspaces_Complete.tex) are the current publication artifacts. The final title and punctuation revision is documented in the [final review](docs/FINAL_REVIEW.md).

| Check | Evidence and scope |
| --- | --- |
| Manuscript | One continuous 23-page article, with title, abstract, contents, eight sections, and seven bibliography entries. No edition or version designation on the front page. |
| Editorial preservation | [Record](verification/current/editorial-edits.json): all 1,259 body math expressions unchanged, with diagrams and references preserved. |
| PDF build and visual review | [Build](verification/current/pdf-build.json) and [visual inspection](verification/current/pdf-visual-review.json) passed. |
| Lebesgue Lean | [Recorded successful replay](verification/current/lean-lp/status.json), 103 local modules, 157 axiom records. |
| Atomic Lean | [Recorded successful replay](verification/current/lean-atomic/status.json), 55 local modules, 63 axiom records. |
| Exact finite Python | [Recorded successful results](python/results/finite-002/results.json): eight finite suites and eight arithmetic benchmarks. |
| Source preservation | [All 126 Lean files](verification/current/source-preservation.json) and the recorded Python execution source hashes are checked by the package gate. |
| Package gate | [Current package-check receipt](verification/current/package-check.json). |

The earlier combined manuscript and its proof-content review are retained under `verification/archived/release-1.1.0/`. The current editorial pass has not altered the Lean or Python execution code and does not claim a fresh Lean replay. No external peer review or novelty determination is implied. No GitHub repository was uploaded or changed. The third-party notices are preserved; the author has not selected a project-wide reuse license for the original material.

The interval construction is simultaneous and positive. The half-line construction is simultaneous at finite exponents and signed. Atomic operators are chosen separately by exponent and field. Weak star density applies at the two bounded endpoints, not norm density. See the [theorem map](docs/THEOREM_MAP.md).
