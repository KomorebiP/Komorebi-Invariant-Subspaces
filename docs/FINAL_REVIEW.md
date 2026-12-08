# Final manuscript review

**Komorebi P. · December 7, 2026**

The complete manuscript, *Counterexamples to the invariant subspace problem on ℓ^p, c₀, L^p(0,1), and L^p(0,∞)*, has been edited for publication presentation. The front page contains the title, subtitle, author, date, abstract, and contents without a version or edition designation.

- [Complete manuscript](../manuscript/Komorebi_Invariant_Subspaces_Complete.pdf) and [editable LaTeX](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex).
- [Final punctuation review](../verification/review/final-punctuation.md), [editorial reconstruction record](../verification/current/editorial-edits.json), [PDF build receipt](../verification/current/pdf-build.json), and [visual review receipt](../verification/current/pdf-visual-review.json).
- [Previous combined manuscript review](../verification/archived/release-1.1.0/docs/FINAL_REVIEW.md) and [initial mathematical and formal verification review](../verification/archived/release-1.0.0/docs/FINAL_REVIEW.md).

The final editorial pass eliminates prose semicolons and rephrases unnecessary hyphenation. All 1,259 mathematical expressions in the body are preserved exactly, as are diagram source, references, and citation tokens. The 23-page article compiles successfully with latexmk and pdfLaTeX, and the rendered pages pass the visual inspection. The prior complete mathematical and proof-content reviews are retained rather than represented as newly performed expert reviews.

All 126 local Lean sources and the Python execution inputs are preserved. The earlier successful Lebesgue and atomic replay receipts, standard axiom audits, and eight exact finite suites with eight arithmetic benchmarks remain part of the package. The release checks compare their recorded source hashes with the delivered files. See the [theorem map](THEOREM_MAP.md) and [reproduction guide](REPRODUCIBILITY.md).

The result is suitable for circulation as a preprint with reproducible source evidence. No new Lean replay, external peer review, novelty assessment, GitHub upload, or independent public CI run is claimed for this editorial revision. The endpoint statements retain their weak star topology and the three families retain their original quantifiers. The upstream license notices remain included; no new license has been assigned to the original material.
