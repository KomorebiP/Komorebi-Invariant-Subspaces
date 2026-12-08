# Third-party notices

Author of the project-specific release: **Komorebi P.**

## Positive finite companion

The three files under `lean-lp/KomorebiLp/PositiveCompanion/` are adapted from
Pedro Tradacete's `InvariantSubspacePositiveOperators`, commit
`b11b1dedded21cfb798c612180bd9423eb8c4a70`. Their existing source headers describe
the port. `PositiveProjection.render_dense` also follows the upstream density
argument. The exact upstream license has been restored at
`lean-lp/KomorebiLp/PositiveCompanion/LICENSE` and is copied to
`LICENSES/Apache-2.0-Tradacete.txt`.

Source: <https://github.com/pedrotradacete/InvariantSubspacePositiveOperators/tree/b11b1dedded21cfb798c612180bd9423eb8c4a70>.

## Signed finite construction

The finite construction follows the coupled-block method in Claude/Anthropic's
*A counterexample to the invariant subspace problem on ℓ²*.
`lean-lp/KomorebiLp/CyclicReach.lean` identifies the adapted cyclic reach argument.
The source checkpoint is the `isp-hilbert-spaces` project at commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b` of `anthropics/formal-math`.
The original Apache-2.0 license and NOTICE are preserved in
`LICENSES/Apache-2.0-Anthropic.txt` and `LICENSES/Anthropic-NOTICE.txt`.
The latter is an upstream notice; file paths mentioned inside it refer to that
upstream distribution and do not imply those files are bundled here.

Source: <https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces>.

## Atomic recurrence and interpolation

The atomic project imports the development `CoolRmal/transitive-operators` at
commit `370686330be62860af62527c9f4aa1683fb56afe`. Earlier project notes refer to
this source as “Lin.” Its pinned `formalization.yaml` credits `CoolRmal`, which
is the name used in the publication copies. The imported inputs include finite
interpolation, weighted sequence-space infrastructure, dense-power existence,
and the complex null-sequence existence result. The local telescoping module
adapts the recurrence in `TransitiveOperators/SeqSpace/RecordCyclic.lean`.

The existing upstream license is retained at
`lean-atomic/LICENSE-Lin-Apache-2.0.txt` and copied to
`LICENSES/Apache-2.0-CoolRmal.txt`. Local Lean comments and identifiers retain
their historical spelling so that the archived and fresh proof-source hashes
remain comparable.

Source: <https://github.com/CoolRmal/transitive-operators/tree/370686330be62860af62527c9f4aa1683fb56afe>.

## Build dependencies

Lean, Mathlib, and their dependencies are downloaded separately at the pinned
versions and are not bundled. Their licenses remain available in the fetched
checkouts. No license for an upstream component grants a new project-wide
license for Komorebi P.'s original text or additions; see [RIGHTS.md](RIGHTS.md).

The final review verified the license files against the exact repositories
above. It did not replace or remove existing attribution notices.
