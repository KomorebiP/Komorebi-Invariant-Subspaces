# Final review of the complete manuscript

**Komorebi P. · Unified manuscript edition 1.1.0 · December 7, 2026
(America/Chicago)**

**Current result:** the complete combined source has passed full-source
proofreading and proof-content coverage review, with no unresolved finding
from either pass. The single PDF has passed compilation, log checks, and visual
inspection of all 23 pages. All 13 package checks passed. The manuscript is
editorially ready to circulate as a preprint.

The publication artifact is
[the complete manuscript](../manuscript/Komorebi_Invariant_Subspaces_Complete.pdf)
with its
[editable source](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex).
The successful build currently contains 23 pages.

## Scope of this edition's review

The article integrates the previous positive interval, signed half-line, and
atomic manuscripts into one continuous exposition. It contains one title,
author, date, abstract, contents, eight sections, and a consolidated
seven-entry bibliography. The former companion references now point to the
included arguments.

Two independent internal review passes examined the combined source:

| Pass | Scope and disposition |
| --- | --- |
| [Full-source proofreading](../verification/review/combined-proofread.md) | Read the whole continuous source, then reread the three corrected local findings. No unresolved proofreading defect remains. |
| [Proof-content coverage](../verification/review/combined-coverage.md) | Compared all three archived sources with the combined article, including proof coverage, quantifiers, limiting order, endpoint topologies, and formal dependency distinctions. No unresolved integration defect was found. |

Both reports identify the exact source snapshot by SHA-256. The
[assembly record](../verification/current/manuscript-assembly.json) separately
checks six protected blocks for preservation of mathematical expressions in
order. That syntactic check is not a semantic equivalence proof.

The original full mathematical reviews continue to apply to the retained
proof-bearing content. Their hypotheses, external proof inputs, formal replay
results, finite computational scope, and resolved failures remain documented
in [the archived release 1.0.0 final review](../verification/archived/release-1.0.0/docs/FINAL_REVIEW.md).
The present integration review supplements those records.

## Proof content and corrections

The complete positive proof remains in Sections 2–4; the complete signed
half-line proof is in Section 5; and the full atomic finite input, weighted
recurrence, group estimate, and two-stage limiting argument are in Section 6.
Section 7 retains the realification and full transpose proof. Section 8
retains the formal half-line reweighting argument and the actual formal
dependency routes.

The current edition makes the following local clarifications:

- Defines $\Delta F=F(z)-F(z')$ before the atomic field inequalities.
- Identifies $P_-$ and $P_+$ as the first-slot and last-slot projections.
- Specifies $d=\dim E_m$ at the atomic stage range condition.
- Calls the order-two ideal “full,” covering the zero-ideal cases for which
  the previous word “unbounded” was inaccurate.
- States explicitly that the bounded-endpoint separability obstruction
  concerns norm closure.
- Replaces companion and hardcoded section references with internal labels,
  and scopes local parameters and norm conventions to each construction.

These clarifications change no theorem, hypothesis, estimate, or proof step.
The source reviewers confirmed the distinctions between the simultaneous
positive interval family, simultaneous finite-exponent signed half-line
family, separately chosen atomic operators, and weak-star bounded endpoints.
They also retained the distinction between the direct written real and $c_0$
recurrence and the alternative upstream routes in the formal existence proofs.

The bibliography consolidates all seven cited entries and corrects the Badea,
Nayak, and Paper II title/author metadata against the inspected primary-source
metadata. Exact pinned revisions are unchanged. The
[source-verification note](SOURCE_VERIFICATION.md) links the earlier
authentication and applicability checks. No new broad literature or novelty
review was performed.

## Build, visual review, and package checks

The [current Tectonic receipt](../verification/current/pdf-build.json) reports
successful compilation and no layout or reference gate warnings. The first
combined build failed the layout gate on four long verification lines.
Adding path wrapping resolved them; the failed receipt and log remain in
`verification/current/first-combined-build/`.

The final [visual review](../verification/current/pdf-visual-review.json)
inspected every one of the 23 rendered pages on contact sheets and separately
checked pages 1, 16, 21, and 23 at full rendered size. No unresolved clipping,
overlap, margin, or reference-layout defect was found. The extracted text boxes
also remain within every page boundary.

The [combined review reconciliation](../verification/review/combined-reconciliation.json)
records the exact reviewed source, both independent reports, and the closed
findings. All 13 [package checks](../verification/current/package-check.json)
passed, including required files, live documentation links, 30 unique labels,
52 resolved references, all seven bibliography keys, source preservation,
the successful recorded Lean/Python evidence, and exact source/PDF/review
receipt correspondence.

## Formal and finite evidence carried forward

The Lean and finite Python execution sources are unchanged. No new Lean replay
or finite-suite execution was run for this editorial integration.

| Preserved evidence | Recorded outcome |
| --- | --- |
| [Lebesgue Lean replay](../verification/current/lean-lp/status.json) | Lean 4.34.1; 103 local modules; 157 axiom records; required positive and half-line declarations present. |
| [Atomic Lean replay](../verification/current/lean-atomic/status.json) | Lean 4.37.0-rc2; 55 local modules; 63 axiom records; signed-grid dependency assertions passed. |
| [Lean source preservation](../verification/current/source-preservation.json) | All 126 packaged files match the supplied source. The replay closures share 32 files. |
| [Finite Python results](../python/results/finite-002/results.json) | All eight suites and eight arithmetic benchmarks passed in the retained run; an independent internal lane reran the stable implementation. |

The printed axiom sets contain only `propext`, `Classical.choice`, and
`Quot.sound`. The finite checks establish only their stated bounded assertions;
they do not construct the infinite operators or prove orbit density by samples.

No external peer review, priority determination, journal acceptance, or public
GitHub CI run is claimed. No repository was uploaded or changed, and no new
project-wide reuse license was selected. Existing third-party notices and
licenses remain in place.
