# Source provenance and release boundaries

Prepared for **Komorebi P.** · Unified manuscript edition **1.1.0** ·
December 7, 2026 (America/Chicago).

## Supplied starting point

The original artifact was
`Komorebi_Invariant_Subspace_Concise_Handover_2026-12-07 (5).zip`.
Its SHA-256 digest is:

```text
18a5d608c9252174d12bdb072ed11145289f422c2a54b02eabddef3172b98680
```

The original preparation extracted the archive separately, checked its payload
against the supplied manifest, and created publication copies without
overwriting it. The manifest is retained as
[source-archive-SHA256SUMS.txt](../verification/archived/source-archive-SHA256SUMS.txt).

The initial publication package was release 1.0.0. Its manuscript sources,
PDFs, and publication records are retained in
`verification/archived/release-1.0.0/`. The
[archived provenance note](../verification/archived/release-1.0.0/docs/PROVENANCE.md)
records the original handover-to-publication transformations.

## One complete manuscript

The sole current publication article is
[Komorebi_Invariant_Subspaces_Complete.pdf](../manuscript/Komorebi_Invariant_Subspaces_Complete.pdf),
compiled from
[Komorebi_Invariant_Subspaces_Complete.tex](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex).

| Archived release 1.0.0 material | Location in the complete article |
| --- | --- |
| Main positive interval theorem and full proof | Introduction and Sections 2–4 |
| Complete signed half-line theorem and proof | Section 5 |
| Complete atomic finite input and weighted recurrence | Section 6 |
| Main realification and full transpose proof | Section 7 |
| Endpoint norm-separability obstruction | Section 7.3 |
| Half-line formal reweighting argument and proof dependencies | Section 8 |

The former atomic overview is subsumed by the complete atomic proof. The fuller
existing transpose argument subsumes the short atomic transpose summary.
All three constructions remain in full. The article adds a unified abstract,
contents, transitions, local-notation guide, internal references, and one
bibliography.

The [assembly record](../verification/current/manuscript-assembly.json)
identifies the three archived input hashes and the current source hash.
For six protected blocks it verifies that the source mathematical expressions
occur in order in the combined output, up to whitespace. This comparison does
not establish semantic equivalence or replace proof review.

The [coverage review](../verification/review/combined-coverage.md) independently
compares the proof-bearing source material and checks fragile dependencies,
quantifiers, endpoint topology, and the order of limits.
The [proofreading review](../verification/review/combined-proofread.md) reads the
entire combined source and records its local wording and notation corrections.
The [final review](FINAL_REVIEW.md) reconciles their scope with the earlier
mathematical review.

## Unchanged formal and finite execution sources

The original archive contains 127 Lean files. The release contains 126, each
byte-for-byte identical to its supplied counterpart. The only omitted file is
`output/research/KomorebiEllThreeReplay.lean`, a redundant historical
specialization outside both main dependency chains. The full signed complex
result includes the exponent-three case.

The [source-preservation record](../verification/current/source-preservation.json)
maps every packaged Lean file to its original archive path and SHA-256 digest.
The order-two interpolation adapter was relocated into `lean-atomic/` unchanged.

The recorded release 1.0.0 Lebesgue replay covers 103 local modules; the atomic
replay covers 55, including 32 shared sources recompiled under its own compiler.
Together they cover all 126 packaged files. These proof sources have not changed
during the unified edition, and no additional Lean replay is claimed.

Local comments and identifiers retain historical names. Some call the pinned
CoolRmal development “Lin.” New publication prose follows the repository
attribution. A historical comment in `KomorebiAtomicSignedCertificate.lean`
mentions an older generic constructor; its actual definition calls the signed
constructor, and the recorded dependency check verifies that route. The comment
was preserved with the source.

The finite Python companion and its execution sources are also unchanged.
The recorded eight suites and eight arithmetic benchmarks, source hashes,
result files, and independent internal rerun remain the execution evidence.
They were not rerun for the editorial integration.

## Release material and retained evidence

Release 1.0.0 introduced the finite Python implementation, computation contract,
portable Lean replay driver, build and package scripts, workflow, notices,
citation metadata, and detailed review records. Edition 1.1.0 updates document
assembly, documentation, building, packaging, and manuscript review for the
single article.

AI assistance was used for preparation and review. The internal review passes
are work records, not external peer reviews. Source authentication and
applicability checks are described in [SOURCE_VERIFICATION.md](SOURCE_VERIFICATION.md).

The source package includes the complete article and editable source, all local
Lean sources, finite Python companion, pinned dependency manifests, reproduction
commands, licenses and notices, raw execution logs, review records, and the
archived earlier publication edition. Compiler installations, Mathlib caches,
fetched upstream repositories, build directories, and temporary rendering images
are not part of the release payload.

The package manifest `SHA256SUMS.txt` covers the other packaged files; the ZIP
has a separate download checksum. No GitHub repository was created or changed,
and no DOI, journal acceptance, external endorsement, or new project-wide
license was assigned. See [RIGHTS.md](../RIGHTS.md) and
[THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md).

## GitHub preparation

The source for the GitHub tree is the supplied full release archive, with
SHA-256 `786012ed78e9c6045ff80892ab3bf6144d55b1c68940746b128d79be29bb9a17`.
In the archived atomic replay log, the local workspace prefix was replaced
with `<workspace>/`. The commands, results, and proof sources are preserved.
