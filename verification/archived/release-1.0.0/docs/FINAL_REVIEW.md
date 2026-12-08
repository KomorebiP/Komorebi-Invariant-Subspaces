# Final manuscript and release review

**Komorebi P. · Version 1.0.0 · December 7, 2026**

## Assessment

**The prepared package is ready for GitHub upload and public sharing as a
research preprint with reproducible proof sources.** The final review found no
confirmed mathematical defect in the complete written arguments examined.
Both Lean environments were freshly replayed successfully, and the finite
Python companion passed its stated checks. The publication copies compile
cleanly and have been inspected in rendered form.

The assessment is supported by the specific evidence below. It does not assert
external peer review, journal acceptance, priority, or a proof of a stronger
unstated theorem. The [theorem map](THEOREM_MAP.md) is part of the release: it
makes the topology, scalar field, simultaneity, and formal dependency of each
claim explicit.

## 1. Deliverables and reviewed scope

The release contains a 12-page main manuscript, a 7-page atomic companion, and
a 6-page half-line companion, each with editable LaTeX. The complete atomic
proof is also included as Markdown. The 25-page collected PDF adds navigation
bookmarks and no mathematical content. Public author and PDF metadata use
**Komorebi P.** consistently.

The review covered the full positive interval proof, the full half-line proof,
the full atomic recurrence, the main paper's sequence-space reductions, the
actual final Lean declarations, the finite Python implementation and contract,
the source references needed by the arguments, and the release tooling. The
main mathematical and atomic reviews were performed in separate fresh review
contexts. A further review lane independently read and reran the stable finite
implementation and probed the verification gates. These were AI-assisted
internal review passes, not outside referee reports.

The three manuscript roles are deliberately clear. The main paper contains
the complete positive simultaneous construction and explains how the
sequence-space results fit together. The atomic paper supplies the full
weighted recurrence behind that overview. The half-line paper supplies the
complete signed simultaneous construction. The main paper's added verification
section prevents its short sequence-space overview from being mistaken for
the entire detailed proof.

## 2. Mathematical review

### Positive simultaneous interval construction

The first key check was uniform control of the same matrices across exponents.
For weights $w$, the row-sum norm and weighted column-sum norm give the actual
supremum and weighted $\ell^1$ operator bounds. The rowwise Hölder argument
gives

\[
 \|A\|_{p,w}\le R(A)^{1-1/p}C_w(A)^{1/p}
 \le \max\{R(A),C_w(A)\}
\]

for finite intermediate exponents, with the endpoint cases handled directly.
Thus the common budget is justified independently of a fixed Hilbert norm.
The finite matrices can be chosen once for the entire exponent range.

The finite positive successor was reconstructed from its definitions. Checks
included the companion identity, nilpotence, the finite geometric inverse
defining the polynomial selector, strict triangularity, and the order of
coordinates. The guard coordinate and the small starts $d=1,2$ matter: the
construction needs reachability by powers beginning at degree two. Those cases
were included, and the proof does not silently replace that ideal by the full
polynomial algebra.

The order of parameter choices was also examined. The selector coefficients
can become large as the companion parameter becomes small. The proof first
fixes that parameter and then chooses the final perturbation using the resulting
finite coefficient budget. It does not require a coefficient bound uniform in
an already vanishing parameter. The two independent endpoint actions, their
normalization, and the compactness argument giving a positive finite reach
margin were checked over both scalar fields.

The affine realization on intervals was checked for the weighted norm,
refinement compatibility, and cross-exponent agreement. The limiting real
operator, its complexification, and the weighted preadjoints are kept distinct.
The preadjoint limit supplies weak-star continuity at infinity. Power decay
from nilpotent approximants supplies quasinilpotence; the real conclusion does
not rely on real spectral language alone.

The separation argument was reviewed with particular attention to its
quantifiers. A stage and its positive reach margin are fixed before the later
approximation stage tends to infinity. The two approximation errors each remove
at most one eighth of the relevant path mass; the remaining good mass exceeds
the required threshold. Polynomial coefficient costs and tail movement are
scheduled against the already fixed finite margins. The argument therefore
does not compare an uncontrolled tail with a margin that is shrinking along
the same limit. Norm density at finite exponents and weak-star density at
infinity then use the appropriate separating functionals.

### Signed half-line construction

The signed construction was reviewed independently of the positive proof.
The multiplier cancellation, real two-slot conjugate blocks, characteristic
polynomial calculation, cyclic grid, and identity linking the successor power
to the auxiliary operator were reconstructed. The order-two endpoint lifts
and the common coefficient budget are uniform in the exponent. The proof
selects one sequence of real matrices and then establishes compatibility of
the corresponding operators.

The dual estimate treats the $p=1$ endpoint separately from finite conjugate
exponents; it does not apply a finite-$q$ formula at infinity. Summable operator
movement gives a common limit, and the fast tails give quasinilpotence. The
written statement covers finite exponents on the half-line; positivity is not
asserted for this family.

### Atomic weighted recurrence

The detailed atomic proof was read in full. The review separated actual
coordinates from auxiliary norms, checked both reference embeddings, and
checked the effect of independently prescribed endpoint actions. The
interpolation step was traced through the order-two adapter and the exact
upstream theorem. The cutoff construction, ordinary error, auxiliary
Lipschitz error, and operator-field budget are separately accounted for.

The group weights, normalized masses, disjoint readings, repeated difference
coordinates, and telescoping estimates were reconstructed. The review included
eventual nonzero detection after one fixed input rescaling and the repeated
schedule of dense targets. For a fixed group, the stage limit is taken first;
the group index is then sent to infinity. This order is needed by the final
polynomial-orbit comparison. The proof chooses operators separately for each
space and exponent and does not claim a simultaneous counting-measure family.

The realification and adjoint reductions were also checked. The real argument
uses a genuinely dense **power** orbit in the complex source theorem, then
interleaves coordinates and rescales a shifted operator. A complex
polynomial-cyclicity statement alone would not justify that step. For bounded
sequences the actual $\ell^1$ pairing is used, so the conclusion is weak-star
density and weak-star continuity. The complex and real formal $c_0$ proofs use
the explicitly documented upstream route; the direct signed $c_0$ argument is
a written proof with a different dependency path.

**Result of these passes:** no confirmed internal mathematical defect was
identified. The exact external leaves from the separate written-proof reviews
were subsequently checked against the pinned primary sources and the fresh
Lean replay. The [source-verification note](SOURCE_VERIFICATION.md) records the
source-to-application checks, including their limitations.

## 3. Fresh formal verification

The supplied historical logs were retained, but the readiness assessment uses
new runs performed for this release.

| Development | Compiler and dependency | Observed result |
| --- | --- | --- |
| Lebesgue spaces | Lean `4.34.1`; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` | Successful full build and axiom audit; 103 local modules; 157 printed axiom records. |
| Atomic spaces | Lean `4.37.0-rc2`; Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`; upstream `370686330be62860af62527c9f4aa1683fb56afe` | Successful upstream build and replay of all 55 local modules; 63 printed axiom records; signed-grid dependency assertions passed. |

All printed axiom sets are subsets of `propext`, `Classical.choice`, and
`Quot.sound`. The replay gate requires the final positive interval declaration,
the common half-line operator specification and compatibility declarations,
and the final atomic existence statements. The signed complex statement
constructs its stage certificate internally. The abstract certificate
interfaces are not substituted for unconditional existence statements.

The atomic run recompiles 32 shared finite-grid sources under its own compiler;
it does not reuse outputs from the other version. The two replay closures
together cover all 126 packaged Lean files. Each packaged Lean file is identical
to the corresponding supplied source. The archive's 127th file is an unused
historical exponent-three replay and is documented as omitted.

The driver checks revision and compiler pins, tracked upstream cleanliness,
local dependency order, output directory freshness, command exit status,
required final declarations, and the axiom allowlist. Independent negative
probes confirmed that it rejects an unexpected axiom, missing final output,
and an interval-only transcript when half-line conclusions are required.

The complete receipts are
[Lebesgue status](../verification/current/lean-lp/status.json) and
[atomic status](../verification/current/lean-atomic/status.json), with raw logs
beside them. The strengthened Lebesgue final-declaration gate was also checked
against the saved fresh audit and has a separate
[hash-linked receipt](../verification/current/lean-lp/required-declarations.json).

The compiler issued some deprecated-name, unused-variable, and style warnings
when shared older sources were compiled under the newer atomic toolchain.
Those warnings are retained. They were not proof failures and did not add
axioms. The audit is of the printed named statements and their dependencies;
it is not an assertion that every conceivable informal interpretation has been
formalized.

## 4. Exact finite Python companion

The handover contained no complete Python companion. The release now includes
an implementation using the standard library, a precise finite contract,
arithmetic benchmarks, a command-line runner, result JSON, stdout/stderr,
and a portable provenance check. The recorded run passed all eight suites and
eight arithmetic benchmarks in approximately 3.7 seconds. A separate review
lane reran the stable implementation successfully and validated the source
and result hashes.

| Suite | Recorded finite coverage |
| --- | --- |
| Weighted matrix endpoint bounds | 30,375 inequalities from all 81 matrices in a specified $2\times2$ integer population, three weight vectors, 25 vectors, and five integer exponents. |
| Atomic coordinate charts | 108 finite embedding-isometry cases, actual-coordinate reference actions, and zero-constant polynomial behavior. |
| Group weights | 82 rational or exact square-root groups with product, mass, and finite-bound checks. |
| Disjoint readings | 120 recursive finite cases, including nonzero middle contributions. |
| Perturbation budgets | 78 listed power, polynomial, and schedule cases, including noncommuting matrices. |
| Earlier obstruction examples | 356 finite cases covering isolated splitting, a three-copy higher-order ideal, and a tail/margin example. |
| Signed successors | Old dimensions $1,2,3,4$; explicit real rational grids with successor dimensions $3,12,60,80$. |
| Positive companions | Old dimensions $1,2,3$; successor dimensions $4,7,13$; nonuniform weights, guard, polynomial identities, reach, and two independent endpoint-action examples at $d=3$. |

These counts describe different assertions and are not added into a misleading
single population. Rational arithmetic is exact. The square-root group weights
use exact symbolic sums and certified rational enclosures for inequalities;
there is no floating-point tolerance. The arithmetic benchmarks include a
pivot swap, singularity, noncommuting products, nilpotent polynomial evaluation,
weighted column-norm orientation, and exact radicals.

The finite contract does not claim exhaustive complex-input coverage, arbitrary
dimensions, all real exponents, or arbitrary tolerances. The program does not
construct the infinite tower, implement the general Lipschitz interpolation
theorem, compute the abstract compactness minimum, or establish dense infinite
orbits by sampling. The written and formal proofs carry those obligations.
See [the Python guide](../python/README.md), [contract](../python/contract.json),
and [recorded result](../python/results/finite-002/results.json).

## 5. Corrections and release improvements

| Finding | Resolution |
| --- | --- |
| The main paper's short atomic overview needed a clear route to the full proof. | Added the standalone typeset atomic companion and explicit cross-reference. |
| Written and formal real/$c_0$ proof routes could be conflated. | Added a precise dependency section and theorem map; no strengthened claim. |
| The half-line manuscript had an empty author field. | Added the public author name and PDF metadata. |
| One Paper II source anchor pointed to unrelated Smith congruence results. | Authenticated the exact pinned file and moved the citation to the actual power and polynomial defect bounds, lines 2212–2280. |
| Older prose used an unverified attribution name for the atomic upstream. | New publication prose follows the pinned repository's credited handle, CoolRmal; historical filenames and proof sources remain intact. |
| The handover omitted a license that its README said was included. | Restored the exact upstream positive-companion license and retained the other required license/NOTICE files. |
| The first atomic PDF build had an overflowing display and long identifiers. | Reflowed the same mathematical expressions and source identifiers; all three final documents passed the build gate. |
| The draft CI command passed an output directory where the Python runner requires a JSON filename. | Corrected the command and created its parent directory first. |
| The initial package source-preservation check counted entries without proving complete coverage. | Added uniqueness and exact path-set equality against the actual 126-file inventory; duplicate and missing-path probes now fail. |
| The initial replay gate required the interval endpoint but did not explicitly require the half-line declarations. | Added all three common half-line declarations to the required set and checked the stronger gate against the successful fresh audit. |
| The first citation-metadata draft used an unsupported CFF field. | Removed the invalid field and validated the final file against the official CFF 1.2.0 schema. |
| The first package check required its own linked output report to exist before creating it. | The link check now recognizes that one report as its current generated output; all other local targets must exist. The first failed receipt is retained. |

The main and half-line textual changes are visible in the
[editorial diff](../verification/current/manuscript-edits.patch).
The mathematical Lean sources were not modified. A stale historical internal
comment naming a generic constructor was left source-identical; the actual
signed call and the checked proof dependency are documented in
[provenance](PROVENANCE.md).

## 6. Failures, resolutions, and remaining limits

The first atomic replay attempt failed during dependency preparation because a
separate preparation process still held a Git index lock. No local mathematical
proof had started. After that process finished, the run was restarted with
fresh output and logs and completed successfully. The failed preparation
receipt is preserved separately from the successful replay. The first atomic
PDF build failed the layout gate and was corrected as described above. These
failed attempts are not represented as successful verification.

The first assembled-package check stopped on two links to its own not-yet-written
report. That bootstrap error was corrected, and the failed receipt was preserved
as `verification/current/package-check-initial-failed.json`. The final package
gate then checked the completed release before the ZIP was created.

The manuscript PDF build used Tectonic 0.17.0. The workflow's latexmk path is
included and its invocation reviewed; a GitHub-hosted run has not occurred
because the repository has not been uploaded. The final review checked all
25 manuscript pages in rendered contact sheets and inspected the changed
equation, citation, and dependency pages at full size. No clipping, missing
text, broken displayed equations, or unresolved-reference artifact remained.

The upstream preprint page for the positive construction was not reliably
retrievable. Its source identity, numbered finite results, positive existence
statements, and license were authenticated using the exact primary Lean
repository. This is a stated source-access limitation, not an invented reading
of that PDF. The other external mathematical leaves required by the manuscript
were inspected in their exact primary sources.

Public sharing does not require describing the work as peer reviewed or novel.
The appropriate release description is a research preprint accompanied by
source proofs and dated verification. The original material has no newly
selected project-wide reuse license; third-party licenses remain included and
identified in [RIGHTS.md](../RIGHTS.md) and
[THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md). A reuse-license choice and the
first public CI run are the remaining publication steps, not unresolved
mathematical repairs.

## 7. Evidence index

- [Concise release status](../RELEASE_STATUS.md)
- [Theorem-to-source map](THEOREM_MAP.md)
- [Exact reproduction commands](REPRODUCIBILITY.md)
- [Source authentication and applicability](SOURCE_VERIFICATION.md)
- [Archive and source provenance](PROVENANCE.md)
- [Structured review reconciliation](../verification/review/reconciliation.json)
- [Package inventory and source correspondence check](../verification/current/package-check.json)

The reconciliation keeps the separate reviewers' conditional leaves visible
and records where they were discharged. The individual passes are preserved
as work records rather than silently rewritten after later checks.

