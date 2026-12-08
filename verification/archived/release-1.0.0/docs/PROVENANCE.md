# Source provenance and release boundaries

Prepared for **Komorebi P.**, December 7, 2026.

## Supplied starting point

The starting artifact was
`Komorebi_Invariant_Subspace_Concise_Handover_2026-12-07 (5).zip`.
Its SHA-256 digest is:

```text
18a5d608c9252174d12bdb072ed11145289f422c2a54b02eabddef3172b98680
```

The archive was extracted to a separate source directory. Its payload was
checked against the supplied manifest before publication copies were created.
The original handover was not overwritten. Its manifest is retained as
[source-archive-SHA256SUMS.txt](../verification/archived/source-archive-SHA256SUMS.txt).

## Manuscript transformation

| Supplied source | Publication copy | Change |
| --- | --- | --- |
| `Komorebi_Positive_Simultaneous_Lp.tex` | `manuscript/Komorebi_Invariant_Subspaces.tex` | Retained the mathematical proof; added precise proof dependencies, formalization scope, source attribution, and reference to the full atomic companion. |
| `Komorebi_Atomic_Weighted_Recurrence.md` | `manuscript/atomic_proof.md` and `manuscript/Komorebi_Atomic_Sequence_Spaces.tex` | Retained the complete proof before the historical verification-update section; typeset it with title, abstract, author, and source appendix. Reflowed long displays without changing terms or domains. |
| `Komorebi_Lp_Invariant_Subspaces_Lean_Simultaneous.tex` | `manuscript/Komorebi_Coupled_Nilpotent_Blocks.tex` | Added author and PDF metadata; corrected one pinned Paper II line anchor to the actual polynomial perturbation result. |

The main and half-line editorial differences are recorded in
[manuscript-edits.patch](../verification/current/manuscript-edits.patch).
The atomic proof's Markdown source is included alongside its typeset form.
Historical verification prose was moved out of the continuous mathematical
exposition, with its evidence represented by the archived logs and review record.
The collected PDF concatenates the three manuscript PDFs without adding proof text.

## Lean source identity

The archive contains 127 Lean files. The release contains 126; every packaged
file is byte-for-byte identical to its supplied counterpart. The only omitted
Lean file is `output/research/KomorebiEllThreeReplay.lean`, a redundant historical
specialization of an upstream theorem that is not in either main dependency
chain. The full signed complex result includes the exponent-three case.

The [source-preservation record](../verification/current/source-preservation.json)
maps every packaged Lean file to its original archive path and SHA-256 digest.
The order-two interpolation adapter was relocated into `lean-atomic/` unchanged.
The fresh Lebesgue build covers 103 local modules; the atomic replay covers 55,
including 32 shared finite-grid sources recompiled under its own compiler.
These two sets together cover all 126 packaged files.

Local Lean comments and identifiers retain historical source names. In
particular, several comments call the pinned CoolRmal development “Lin.” New
publication prose follows the exact repository attribution. One historical
comment in `KomorebiAtomicSignedCertificate.lean` mentions the older generic
constructor name; the actual definition calls the signed constructor, and the
proof dependency checker verifies that route. The comment does not change the
proof term. No mathematical Lean source was edited during this review.

## New release material

The new Python companion reconstructs finite objects from the written
definitions. Its exact execution inputs, contract, output, and provenance are
included. The independent review lane reran the same implementation; a separate
computer-algebra implementation is not claimed.

The portable Lean replay driver, document build and package scripts, GitHub
Actions workflow, citation metadata, source notices, theorem map, and review
documents were prepared for this release. AI assistance was used for preparation
and review. The review passes are work records and are not external peer reviews.

## What is and is not bundled

The release includes the manuscripts and editable sources, the full local Lean
dependency closure, the Python companion, build instructions, exact dependency
pins, licenses and notices, dated evidence, and the review reconciliation.

Lean compilers, Mathlib caches, fetched upstream repositories, local build
directories, and temporary rendering images are not bundled. The source archive
is identified by its hash rather than included a second time. The ZIP's
`SHA256SUMS.txt` covers every other packaged file. The ZIP itself has a separate
download checksum.

No GitHub repository was created or updated during preparation. No DOI, journal
acceptance, outside endorsement, or new project-wide license was assigned.
See [RIGHTS.md](../RIGHTS.md) and [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md).

