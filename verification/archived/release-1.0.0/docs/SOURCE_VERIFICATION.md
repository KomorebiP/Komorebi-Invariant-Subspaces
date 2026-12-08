# Verification of sources and external proof inputs

Checked December 7, 2026. This is an authentication and applicability check of
the sources cited by these manuscripts. It is not a comprehensive literature
search or a determination of novelty or priority.

## Pinned proof inputs

| Source | Exact revision | What was inspected |
| --- | --- | --- |
| Claude/Anthropic, `anthropics/formal-math`, `isp-hilbert-spaces` | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` | Project attribution, source license and NOTICE; the primary preprint's Theorem 1.1 and its complex Hilbert-space scope. |
| Pedro Tradacete, `InvariantSubspacePositiveOperators` | `b11b1dedded21cfb798c612180bd9423eb8c4a70` | Exact README, main positive-existence declarations, finite companion and step sources, and license. |
| CoolRmal, `transitive-operators` | `370686330be62860af62527c9f4aa1683fb56afe` | Exact author metadata, `Statement.lean`, `SeqSpace/Interpolation.lean`, `SeqSpace/HypTargets.lean`, and the actual local import/use sites. |

The [third-party notices](../THIRD_PARTY_NOTICES.md) link these exact revisions.
The fresh Lean builds check the imported declarations used by this package and
the resulting final statements. Authentication of a repository by itself would
not establish correctness; here it is combined with the proof review and replay.

### Positive finite companion

Tradacete's pinned `PositiveInvariantSubspace/Finite.lean` explicitly identifies
the block companion and its polynomial selector as Lemma 2.1. The pinned
`Step.lean` identifies the coordinate ordering, two copies, guard coordinate,
positive successor, polynomial selectors, and uniform reach as Proposition 2.2.
These are the precise objects referred to in the main manuscript. The root
`PositiveInvariantSubspace.lean` supplies the positive cyclic contraction and
real-restriction statements on the complex and real Hilbert-space models.

The main manuscript rederives the weighted finite construction and all-exponent
estimates. The cited upstream Hilbert result alone is not used as a substitute
for those estimates. The exact license was restored to the adapted source
directory; the handover's README said it was retained, but the file was absent.

The source's preprint landing page could not be retrieved reliably during this
review. The numbered finite results and the positive-existence attribution were
instead checked against the exact primary Lean repository, including its own
numbered comments and declarations. This limitation is recorded rather than
treated as verification of an unread PDF.

### Atomic interpolation and the order-two adapter

At the pinned revision, `TransitiveOperators.exists_interpolation` applies to
a finite-dimensional complex normed space, a nilpotent cyclic operator, and a
compactly supported Lipschitz field whose support avoids the specified range.
For index $h$, its values lie in the range of the operator's $(2h+1)$st power.
It produces polynomial actions with zero constant coefficient and supplies both
the uniform and Lipschitz residual controls needed by the recurrence.

The manuscript needs the next power ideal. It first lifts a field valued in
the range of $S^{2h+2}$ through a bounded linear right inverse of
$S:\operatorname{ran}S^{2h+1}\to\operatorname{ran}S^{2h+2}$, then applies the
pinned theorem and multiplies the polynomial action by $S$. This supplies the
order-two vanishing condition. The grid argument uses $h=d^2-1$.
The local [adapter](../lean-atomic/KomorebiOrderTwoInterpolation.lean) and signed
certificate use that precise source theorem. Its support, range, nilpotence,
cyclicity, and two error hypotheses were checked rather than inferred from the
theorem name.

### Dense-power input and realification

`SeqSpace/HypTargets.lean` proves `hasHypercyclicExponential_seqLp` for every
finite exponent with $p\ge1$ and proves `hasHypercyclicExponential_c0`.
The definition in `Statement.lean` includes a quasinilpotent polynomial-transitive
operator $Q$, spectrum of $\exp(iQ)$ equal to $\{1\}$, and a norm-dense power
orbit of that exponential from every nonzero vector. The power-orbit assertion
is essential to the manuscript's realification argument; ordinary complex
polynomial cyclicity would not suffice for that deduction.

The local real proofs interleave real and imaginary coordinates, conjugate the
shifted operator, and normalize. They explicitly control the power/Gelfand
radius. The local complex $c_0$ theorem extracts the quasinilpotent transitive
$Q$ from the same null-sequence input and rescales it. Thus the requested
norm topology and quasinilpotence are present in the actual source, not supplied
by an unstated extrapolation.

## Supporting citations in the half-line manuscript

| Source | Verified use |
| --- | --- |
| [Komorebi Paper II at `05399dfff…`, power and polynomial defect bounds](https://github.com/KomorebiP/The-Komorebi-Program/blob/05399dfff2f86cd319351edd090df2ff3913fe3f/papers/paper-ii/editable/traditional/Paper_II_Traditional_Final.tex#L2212-L2280) | Set the intertwiner to the identity and the two operators to $S,X$. The noncommutative power identity gives the stated coefficient-weighted polynomial perturbation bound for contractions. |
| [Komorebi Space at `68eac893…`, theorem KS71](https://github.com/KomorebiP/The-Komorebi-Program/blob/68eac89310fa81448ae11439a6b1fc6dc592e716/monographs/komorebi-space/source/chapters/05c_iteration.tex#L13-L39) | Apply summable movement in the complete operator-norm space; the auxiliary residual can be identically zero. This supplies convergence and the tail bound. |
| [Badea, primary preprint v1](https://hexagonmath.org/pdf/2612.00458v1), Theorem 8.3 | The nilpotent-approximation power estimate and the resulting quasinilpotence criterion. |
| [Nayak, primary preprint v1](https://hexagonmath.org/pdf/2612.00541v1), Corollary 5.6 | The displayed fast-tail schedule and quasinilpotent limit argument. |

The Paper II link in the handover incorrectly highlighted lines 2052–2117,
which concern Smith congruence results. The intended estimate occurs at lines
2212–2280 in the same authenticated file, with Git blob
`ba30c0e5befbd41f2929152e294444bc2bbe4a6b`. The publication copy now cites that
range immediately after the estimate it supports. The detailed source check is
preserved in [the review note](../verification/review/halfline-source-check.md).

The Komorebi Space file has Git blob
`c4b974bda64b78a13ea6866740de178cf43e2f71`; its surrounding hypotheses and proof
were also read. Cross-exponent compatibility is established separately in the
manuscript and is not attributed to the abstract summable-movement theorem.

## Positioning and evidence limits

The release acknowledges the earlier finite constructions and the exact atomic
inputs. It makes no claim to be the first solution of a general invariant
subspace problem. The review checked the specific referenced statements needed
for the manuscripts; it did not exhaust all related literature or establish
publication priority. The preprints and repositories are primary sources, not
evidence of external peer review of this release.

