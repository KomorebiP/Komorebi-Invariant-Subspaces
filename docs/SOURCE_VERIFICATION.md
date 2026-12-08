# Sources and external proof inputs

**Unified manuscript edition 1.1.0 · December 7, 2026 (America/Chicago)**

The complete source-authentication and applicability report from release 1.0.0
is preserved in
[the archived source-verification report](../verification/archived/release-1.0.0/docs/SOURCE_VERIFICATION.md).
Its findings apply to the same pinned inputs retained in the
[complete manuscript](../manuscript/Komorebi_Invariant_Subspaces_Complete.pdf).
The unified edition does not claim a new substantive source audit or broad
literature search.

## Unchanged pinned proof inputs

| Source | Exact revision | Role retained in the complete manuscript |
| --- | --- | --- |
| Claude/Anthropic, `anthropics/formal-math`, `isp-hilbert-spaces` | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` | Polynomial method and signed finite construction; complex Hilbert-space comparison |
| Pedro Tradacete, `InvariantSubspacePositiveOperators` | `b11b1dedded21cfb798c612180bd9423eb8c4a70` | Positive finite companion and successor, cited with their numbered source results |
| CoolRmal, `transitive-operators` | `370686330be62860af62527c9f4aa1683fb56afe` | Finite Lipschitz interpolation, sequence-space recurrence, dense-power and null-sequence inputs |
| Komorebi Paper II | `05399dfff2f86cd319351edd090df2ff3913fe3f` | Power and polynomial defect bounds at the corrected locator, lines 2212–2280 |
| Komorebi Space | `68eac89310fa81448ae11439a6b1fc6dc592e716` | Iteration chapter, Theorem KS71, for summable movement and its tail bound |

The [third-party notices](../THIRD_PARTY_NOTICES.md) identify the external
repositories and licenses. The
[half-line source check](../verification/review/halfline-source-check.md)
preserves the detailed Paper II and Komorebi Space application checks.
Badea's version `2612.00458v1` and Nayak's version `2612.00541v1` remain the
same supporting preprints used in the earlier review.

The archived report records the precise support, range, nilpotence, cyclicity,
and residual hypotheses of the interpolation input; the order-two adapter;
the dense-power premise needed for realification; and the null-sequence input.
It also records the positive preprint access limitation: its numbered finite
results and existence attribution were checked through the exact primary Lean
repository rather than an unread PDF.

## Consolidated bibliography and metadata corrections

The combined article has seven bibliography entries, all cited. Its pinned
revisions and mathematical source applications are unchanged. The bounded
metadata check recorded in
[the proofreading report](../verification/review/combined-proofread.md)
confirmed the following primary-source metadata:

| Entry | Metadata used in the combined bibliography |
| --- | --- |
| Badea | Catalin Badea, *A Hilbert space operator without non-trivial closed invariant subspaces: The coupled-block construction explained* |
| Nayak | Soumyashant Nayak, *From cyclic nilpotents to a transitive operator on Hilbert space* |
| Komorebi Paper II | Komorebi P., *Projector-Resolved Seed Calculus II: Refinement Towers, Weighted Transfer, and Integral Separation of Operator Packets*; traditional final edition, October 5, 2026 |

The former bibliography entries pointing to companion manuscripts were removed
because those arguments are now internal sections of the complete article.
This consolidation does not introduce a new external mathematical premise.

The recorded Lean replays check the imported declarations and resulting final
formal statements along their documented dependency paths. Authentication,
formal replay, written proof review, and bibliography proofreading have
different scopes. None of them establishes publication priority or external
peer review of this manuscript.
