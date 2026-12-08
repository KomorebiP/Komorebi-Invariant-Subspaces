# Combined manuscript: final proofreading

Reviewed December 7, 2026 (America/Chicago), in review-only mode using the conservative mathematical
proofreading skill and its checklist.

## Scope and result

Read the entire continuous source of
`manuscript/Komorebi_Invariant_Subspaces_Complete.tex`, including the integration
transitions, all three constructions, the transfer arguments, the verification
discussion, and the single bibliography. The initial complete pass covered
1,567 lines. After the editor applied the three reported local corrections and
added `xurl` for long identifier wrapping, the changed sentences and their
context were reread. The final reviewed source has 1,570 lines and SHA-256
`bd38f0a5a08d3a2bc989465e00fd45cf2793388d83895fa2960d30c66456efa2`.

Three local notation or wording clarifications were reported to the integrating
editor and have been resolved. No unresolved proofreading defect remains from
this pass.

| Location in final reviewed source | Finding | Verified correction |
| --- | --- | --- |
| Line 203, organization and local notation | “Unbounded” did not cover the zero ideal occurring when the old dimension is at most two. | The text now says “the full order-two ideal.” |
| Lines 956–958, atomic finite input | The endpoint projections in `Z=X(P_+-P_-)` were not defined under those names. | `P_-` and `P_+` are now explicitly the first-slot and last-slot projections, respectively. |
| Line 1114, atomic new-field paragraph | The old dimension in `F_{d^2}(A_{m+1})` was implicit at this stage. | The text now specifies `d=dim E_m` locally. |

The unified edition contains exactly three added local notation definitions:

1. `Delta F=F(z)-F(z')`, now at line 1065, was already present when this final
   combined-source pass began.
2. `P_-` and `P_+` denote the first-slot and last-slot projections, respectively.
3. `d=dim E_m` in the atomic stage range condition.

The replacement of “unbounded” by “full” is a separate wording correction.
These additions and corrections require no new argument and change no theorem,
bound, hypothesis, or proof step. The reviewer did not edit the manuscript and
made no mathematical-token changes directly.

## Integration checks

- The former standalone manuscripts now form a continuous article with one
  document class, document environment, title, author, date, abstract, and
  bibliography.
- The original half-line and atomic statements are integrated as labeled
  theorems. Internal references point to the relevant parts of the combined
  article. The previous hardcoded internal section numbers and links to former
  companion PDFs have been removed.
- The organization paragraph explicitly scopes stage parameters and norm
  conventions to each construction. The difference notation
  `Delta F=F(z)-F(z')` is now defined before use.
- The bounded-endpoint obstruction explicitly concerns norm closure, keeping
  its meaning distinct from the stated weak star results.
- The verification discussion preserves the distinction between the direct
  written real and `c_0` recurrence and the alternative formal existence
  proofs through upstream dense-power and null-sequence inputs.
- The manuscript author and PDF author are both Komorebi P.

## Bibliography and source metadata

The consolidated bibliography contains seven entries, all cited. Badea's author
name and title, Nayak's author name and title, and the complete title-page main
title and subtitle of Komorebi Paper II match the primary-source metadata
inspected in the bounded metadata check. Paper II retains its exact pinned
revision and the corrected power/polynomial-defect locator. The old `atomic` and
`komorebi` companion bibliography entries are absent. No broader literature
search or substantive source audit was performed in this proofreading pass.

## Validation

Static checks of the source found 30 distinct labels and 52 references, with no
missing reference targets. All seven citation keys resolve; no bibliography key
is duplicated or unused. LaTeX environment nesting is consistent, and the 54
display-math openings have matching closings. No relative PDF links remain.

No LaTeX compilation, Lean proof build, or exact Python suite was run by this
reviewer. The pass does not repeat or enlarge the preceding mathematical,
formalization, or computation audits. The manuscript build and visual review are
recorded separately by the integrating editor.

## Final status

- Routine manuscript edits by this reviewer: none.
- Mathematical-token changes by this reviewer: none.
- Unresolved items: none; all three reported findings were corrected and reread.
- Coverage: complete source, not only the changed passages.
