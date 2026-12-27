# Release history

## 1.1.2 - documentation privacy maintenance

Removed location-bearing date labels from the current documentation and review-note copies. The manuscript and its PDF, mathematical expressions, Lean files, and Python proof sources are unchanged. Fresh package checks and checksums identify this edition; the original v1.1.1 tag and evidence are preserved.

## 1.1.1 — final publication title and punctuation

Removed the version line from the title page, updated the title and citation metadata, and reviewed semicolons and unnecessary hyphenation. Mathematical expressions in the body, reference keys, diagrams, Lean sources, and Python execution sources are unchanged. Preserved the preceding combined edition and its evidence under `verification/archived/release-1.1.0/`.


## 1.1.0 — unified manuscript edition

Prepared December 7, 2026.

- Combined the positive interval paper, complete signed half-line paper, and
  complete atomic recurrence into one continuous article:
  `manuscript/Komorebi_Invariant_Subspaces_Complete.tex` and its PDF.
- Added a unified title, abstract, contents, introduction, local-notation
  guide, internal cross-references, and one consolidated seven-entry
  bibliography. The article has eight sections.
- Retained the full positive proof, half-line proof, atomic finite and infinite
  construction, group estimates, realification, full transpose argument,
  endpoint obstruction, and formal half-line reweighting argument. Replaced
  the duplicated atomic overview with the complete atomic proof.
- Defined `Delta F=F(z)-F(z')`, identified `P_-` and `P_+` as the first- and
  last-slot projections, and specified `d=dim E_m` where the atomic stage range
  condition uses it. Replaced “unbounded” with “full” when describing the
  order-two ideal, covering the zero-ideal edge cases. Clarified that the
  bounded-endpoint obstruction concerns norm closure.
- Preserved the distinct simultaneity, positivity, scalar-field, and topology
  qualifications, including the alternative formal real and $c_0$ routes.
- Corrected the consolidated bibliography's Badea and Nayak author/title
  metadata and the full Paper II title, using the inspected primary-source
  metadata. Retained the exact upstream revisions and corrected Paper II
  power/polynomial-defect locator from release 1.0.0.
- Added independent combined-source proofreading and proof-content coverage
  reports, plus a six-block mathematical-expression preservation record. The
  preservation check records syntactic comparison, not semantic equivalence.
- Resolved four overfull verification lines detected by the first combined
  PDF build by enabling line wrapping for long paths. Retained that failed
  receipt separately from the successful build.
- Updated the reading path, citation metadata, build instructions, release
  records, and packaging for one primary manuscript. Preserved the former
  three-document edition under `verification/archived/release-1.0.0/`.
- Preserved all 126 packaged Lean sources and the finite Python execution
  sources unchanged. Kept the successful prior Lean and Python run evidence;
  no new Lean replay or finite-suite execution is claimed for this integration.

This edition changes exposition and organization without strengthening a
mathematical conclusion. The [final review](docs/FINAL_REVIEW.md) records the
new editorial checks and their relationship to the earlier proof reviews.

## 1.0.0 — initial reproducible source release

Prepared December 7, 2026 from the supplied concise handover archive.

The initial release prepared the three publication manuscripts, supplied the
portable two-environment Lean replay, ran both formal developments and their
axiom audits, added eight exact finite Python suites and eight arithmetic
benchmarks, restored the missing upstream positive-companion license, and
added source verification, provenance, theorem mapping, citation metadata, and
package checks.

The complete original change record is preserved in
[the archived changelog](verification/archived/release-1.0.0/CHANGELOG.md),
with its [review report](verification/archived/release-1.0.0/docs/FINAL_REVIEW.md)
and [release status](verification/archived/release-1.0.0/RELEASE_STATUS.md).
