# Mathematical self-review

19 December 2026 · HalfLinePencils · TQ2–03 · Illustrated edition

Current source SHA-256 a5682b0cb8091607171225bdfe382bd5c2ceb5a462a40ad7db0308e2aa6fbdae. PDF SHA-256 b0182be2a7687f4deb80d03aa26af94e3f6b49773adc7c4c54afa1ba9f6a2fb9.

Source at 2cd000c5, SHA-256 d289fa30fd5c01db90c12a932bfc6bc71f95562729d03916d6608df7f64f2802. PDF SHA-256 821800599b91d0b5b42372bf64240cd465ffff1046b2df83cf7d9cca11d47355.

Source at a6035143, SHA-256 07dadaf8b7cdc094afea4e4f1360d665e600b181cd728a75370164ef852ee673. PDF SHA-256 679c8076864f119e0ca41d151e741ea32afb969c3e61f9a00a343b6a66b100b6.

Source at aa679e1a, SHA-256 3a208e1abd970675d7f7229209cb195220e82c569450b83ca34d27dc21b5f040. PDF SHA-256 1fea2af8b403aa00141e1b7745407b57a26770d39bf705ebe6fd41044f634422.

Source at a307de32, SHA-256 6aec05514b165e1443e31bc18013423f78bd2adf21fd7f91fa68e37c3b4a7f10. PDF SHA-256 a3c9e5f3e75d3da0f0bf621dac18a46a13d5720b1620b7c7eb1541cbbb3d62ce.

Source at 36fe1eeb, SHA-256 1ea0eceea6cd096b52a6f51d0543cd2920f05c02720ffa2613722fadeb3f5a02. PDF SHA-256 f6521233c262246df69aa9ee121fed225b463ff1c64432d2b81e37e93bbacfe0.

First illustrated source SHA-256 c90f66bd5dca61af376e2f4de4e17fe8cc9cfc946fc0e4824bb971738c8f9864. PDF SHA-256 bc20a5a6694baeb1e1bf1bdccf6981d60d88a317e04b210a3665c297de450fd5.

Earlier 18-page source SHA-256 45289b91c512fccaf5e3b171a79559ed32413cb1b738257e01f3c9b10fe4f266. PDF SHA-256 4cb0b3181b28b7302859e842cac576ad7b71009c1c09878fe3d03c1845cfcf99.

## Assessment

The manuscript gives a simultaneous realization for each admissible multiset, finite list of moments, and prescribed integral rank-one map with both factors in the intersection of the two endpoint spaces. My self-review verdict for the manuscript is **proved as written**. This covers Theorems 1.1 and 1.2, Lemma 8.1, and Corollaries 1.3 and 9.1. The [simultaneous theorem](lean/RearrangementTheorem.lean) in Lean covers the common operator and its integral transpose across the scale of fully symmetric spaces. The [proof map](FORMALIZATION.md) gives the precise hypotheses and conclusions.

The original [question](https://arxiv.org/pdf/1805.03277v2#page=10) concerns a single nonzero rank-one perturbation that preserves quasinilpotence. [Kmita and Lizama](https://hexagonmath.org/pdf/2612.03694#page=2) had already answered that question negatively on Hilbert space. Their Theorem A also includes finite spectral moments, spectral multiplicities, and divergence of simple-eigenvalue power sums at the other nonzero couplings. Their §8 considers gauges as well. I make no priority claim for those assertions. The present proof addresses the common operator on a whole function-space scale, prescribed local counts along subsequences, and common hyperinvariant spaces.

## Dependency checks

| Step | Check made in the manuscript |
|---|---|
| §§2–3, rearrangement | The contraction estimate follows from the initial integral formula. The matched-sum description uses finite matchings even for a bounded input with no decay. The shift lemma uses the completion only after the first full block shift if necessary. |
| §3, tail inversion | For k greater than n, the column norms have a summable bound. For k at most n, the subdiagonal bounds are summable. The entries crossing a fixed block boundary pattern tend to zero. The remaining strictly internal part is nilpotent with a uniformly bounded finite inverse series. |
| §4, finite coupling | Both row and column norms are estimated. A fixed block diagonal meets any row or column in at most one block. The last-column cancellation uses the omitted k−1 factors. The conjugating matrix can be ill-conditioned but is fixed before the small boundary weight is chosen. |
| §4, scalar prescription | The initial Taylor jet includes a further moment equal to one. The new powers lie above that jet and above the old degree. The nonzero coefficient at index D−1 prevents a trivial correction. The arbitrary zeros are carried by Ω throughout. |
| §4, row interpolation | The order is to fix the truncation, choose ρ, enlarge the old cut, decrease η, and then enlarge d. In the coefficient sum, the diagonal costs the tail from d, the terms above the diagonal form a geometric sum, and the remaining terms use the tails from multiples of d. Only afterwards are the provisional weights replaced. |
| §5, localization | First fix ρ and then choose a target disk with supremum modulus below ρ. The point ζ avoids both the zero divisor and the highest coefficient's zero set. The integer rounding in M is absorbed into a bounded logarithm. The local map is injective since its dJ-th power is affine with nonzero slope. |
| §5, count | The normalized local error is at most 1/64 before passage to the limit and at most 1/32 afterwards. The target offsets cost at most 1/8, and 1/32 + 1/8 is below 1/2. Each level has one zero counted with multiplicity. The levels are distinct. Only bounded moduli of choices of logarithms on K are required. |
| §6, no circular choice | Each new disk is chosen after the scale is known. At the next step, enlarge the control radius to contain the preceding images. Future perturbations on each such image then total at most one. The finite old polynomial and power tests have already been fixed when the extension tolerance is chosen. |
| §6, common realization | Lifts respect products but may lose the identity. The polynomial comparisons use zero constant terms. The means agree with the transposed step matrices in the bilinear integral, furnishing consistent endpoint actions. The factor 2ⁿ on the row exactly compensates for the cell length. |
| §7, scaled separation | The leaf payoff is 2⁻ⁿ μₙ. Good paths have probability at least one half. The budget is at most one quarter of that payoff after fixing n large enough. Forcing one path choice costs at most a factor of two. The compact test requires lower bounds on separate blocks, so the two original functions may have disjoint supports. |
| §7, endpoint passage | Finiteness of the rearrangement integral forces at least one decreasing rearrangement to vanish at infinity. Approximate just that side. Integral duality transfers the transpose and supplies the weak density statement. Order continuity is used for the full-dual conclusion. |
| §8, spectrum | The numerator in the rank-one inverse is nonzero at every scalar root. Its principal part has finite-rank coefficients. Zero persists by injectivity of T and the rank-one inverse test. |
| Lemma 8.1, multiplicity | The resolvent identity lowers the order by one at each vanishing entry. The detector row kills the range and separates the last chain vector. The implication from Ly in the chain span to y in the span excludes longer chains. For r = 1, the span is a line, and the same detector forces Ly = 0. Lean verifies this calculation and the transfer of zero orders through inversion. |
| §8, specified factors | I replaced a basis-extension argument with two explicit changes of variables. For A, the h-coordinate scales by h(e∗)/h(e). For Q, the new b-coordinate is the old g-coordinate. Swapping the two vectors or rows gives the respective inverse, and Q fixes e because the pairings agree. Neither denominator is the prescribed moment. The same formulas therefore handle the zero-pairing case. |
| §9, hyperinvariance | Each row kernel is exactly the range of λI−B. The derivative test gives a nonzero diagonal, and the eigenvalue equation gives zero off the diagonal. These tests also prove independence of the quotient classes. The same rows and vectors work for every X. |

## Scope and provenance

The sequence of disk requests must be fixed in advance. Only a subsequence is guaranteed, and the threshold can depend on the compact set of couplings. A finite list of moments does not specify the entire determinant. The common prescribed factors lie in both endpoint spaces. The arbitrary rank-one statement for a particular order-continuous space allows a separate similarity. At infinity, we assert weak-star density. Neither positivity of T nor transitivity of T+F is asserted.

The half-line embedding uses the [v1.1.1 source, §5](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/6ca2fd64d19f9ea38201be93db2a2b0adf555c44). The rearrangement method follows the [fully symmetric manuscript](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/tree/2b729c98d3650028fa4adcf3acd011051580e3ae/fully-symmetric) and its attribution to the anonymous Universal Tails manuscript. The references to Universal Tails and the original coupled-block construction follow the cited project sources. I have not independently audited those manuscripts or undertaken an exhaustive priority search.

## Production review

I proofread the new AMS manuscript, including the displayed equations, references, and theorem numbering. The notation for the finite coupling entries changed from uᵢ to σᵢ to distinguish them from the stage exponents. In §6, the cut sizes changed from mₙ to rₙ to distinguish them from moments. These are consistent renamings. No change of a sign, inequality direction, constant, or quantifier was made as a typographical repair. The substantive changes to the previous note are the enlarged spectral prescription, disk argument, common similarity, and subspace result.

In the 18-page revision, I clarified the finite changes of weights, specified the integer choice in the multiplier construction, made the smallness condition on ηβ explicit, and added a direct proof of the generalized eigenspace formula. These are mathematical edits separate from the prose and typography pass. I checked the new argument against the scalar resolvent identity, including the sign and the simple-root boundary case. I found no additional unresolved local notation or cross-reference issues.

The earlier 18-page PDF had 11 bookmarks and 72 links. I rendered all 22 pages of the illustrated edition and checked the twelve drawings against their captions and the surrounding argument. I checked the finite matching example, the reciprocal disk and boundary point, the normalized radii in the Rouché comparison, the visit indices, and the three levels of averages in the descent tree. The examples illustrate the proof and supply no additional hypotheses.

In the first illustrated edition, after removing the figure blocks, their introductory sentences, and a page break, I compared the source from the start of the document through the last proof with the 18-page edition. The sources matched exactly, as did the bibliographies. I corrected the PDF title metadata and updated the closing note to describe the expanded companion.

The first illustrated PDF was built with Tectonic and cached packages. The final log showed no unresolved references or overfull or underfull boxes. That PDF contained 11 bookmarks and 84 links. I checked the internal page destinations, including the links to all twelve figures. That check does not establish future availability of external URLs.

## Expanded Lean verification

The first illustrated edition preserved the 24 Lean modules and their replay log. The expanded Lean development constructs the scalar function and realizes the spectral and gauge conclusions for a weighted shift up to similarity on bounded sequences. That model has invariant subspaces. The half-line construction and the [proof map](FORMALIZATION.md#the-simultaneous-half-line-theorem) now cover both actions on each space. The audit checks the Lean statements with their stated hypotheses. The review of their correspondence with the paper is a self-review.

## Audit of the 236-module companion

In the 142-module edition, I checked the correspondence with §§3–5 of the illustrated paper. I added eleven modules for the L¹ proof. IntegralRun now records the zero test, HalfLineScalar retains the separation test, and HalfLineSpectrum includes cyclicity and the two corollaries for Question 2. I rebuilt the affected modules and replayed all 142 together. That audit reported 4,092 local declarations, including 3,023 theorem constants. These counts include generated declarations. In the 49-module development, an initial replay rejected a compiler-generated unsafe helper for the finite column recursion. I replaced that definition with primitive recursion on the natural numbers and recompiled the dependent modules. The same replay and axiom checks then passed. The dyadic enumeration also required an explicit natural number recursor to eliminate an unsafe auxiliary declaration. I rebuilt the dependent files and ran the same checks again.

I kept the 215 previously checked mathematical modules and compiled 21 additional modules. I checked the interpretation of the two endpoints, the rearrangement at flat levels and infinite distribution values, and the order of quantifiers in the new theorem. The joint kernel replay covers 5,181 local declarations, including 3,861 theorem constants. These counts include generated declarations. The only axioms reached were propext, Classical.choice, and Quot.sound.

| Obligation | Self-review result |
|---|---|
| Actual shift and norm | Passed. The coordinate action uses unit internal weights. The boundary profile has a positive factor, the stated lower envelope, and a vanishing antitone sequence. Arbitrary positive finite replacements are allowed. Tests include a single nonzero coordinate. |
| Shift lemma | Passed by a different argument. A quotient functional killing the polynomial orbit vanishes on the tail. The proof includes block length one, a starting coordinate inside a block, and inputs of finite matching cost outside the completion after the specified delay. |
| Transfer and normalization | Passed under the change-of-basis assumptions. The kernel checks the transpose identity, the interchange of absolutely convergent sums, the required divisibility, and contraction on both endpoints. |
| Recovery of the two blocks | The discarded part of the row gives the exact residual. The back block uses the transpose of the inverse, with indices at least one full block beyond the front cut. |
| Provisional error | The extra moment is indexed at zero. The diagonal contribution starts only when i+k reaches d. The proof chooses η before d. It uses the uniform coefficient bound and the row estimate. The coefficient bound follows from the analytic hypotheses on the logarithm and its truncated coefficient functions. |
| Final weights | For fixed d, the new Taylor series and the coordinate bound imply the decay needed for replacement. The weighted rows agree exactly. |
| Coefficient extraction | Passed. The negative determinant has coefficient −1 at index zero. The summation uses the actual Taylor coefficients after reciprocal substitution. The support proof includes z = 0 and preserves degrees n with n+a < d. |
| Finite matrix identities | Passed. The last-column formula is for the normalized matrix. The constant slice uses H = D−1. The sign in the defect is A−W. |
| Prolongation | Passed under the old cut hypotheses. The argument covers m = 1 and d = m+1. The comparison with the old row is uniform in all larger block sizes. |
| Orbit iteration | Passed. Each transition records the new weights, row, and exponent. The case of identically zero prescribed moments still includes the nonzero extra moment. |
| Restricted matrices | Passed with the constructed prefixes, cancellations, and old power bound. The exponent in the normalized defect is H+1−i. The last column of the inverse restricted to rows 0 through L has distance at least L when H ≥ 2L. The perturbation proof does not assume commutation. |
| Signed diagonal | Passed. The normalized endpoints are −1/δ and 1/δ. The prefix bound exp(27) controls both products and reciprocals and is independent of L. |
| Powers and inverse | Passed. The d-step identity is on the specified supported blocks. The zero power is included in the uniform old power estimate. The transpose is bilinear. The inverse identities are two-sided. |
| Row and moments | Passed for one physical step. The truncation is chosen before the cut. The transported difference costs less than 5ξ/8. The moments use the copied input and the same transported row. |
| Endpoint estimates in (4.2) | Passed. The same transition gives both matrix bounds and the summable row bound. The power is taken after flattening. The bridge ceiling precedes the block size. |
| Physical iteration | Passed for the sequence models. Both changes of basis are inverse. The shift agrees at interior indices and across boundaries. Cuts after H are admissible. The row agrees on every bounded input. |
| Separation in Lemma 4.1 | Passed for the sequence models. Recovery uses indices below Ld in the first orientation and indices at least (L+1)d in the second. The threshold is b/(2M). Each step has its own positive margin. |
| Adaptive choices in §6 | Passed for the scalar allowances on a scheduled physical run. The sum begins after the step which supplied the margin. Each selected power remains among the constraints. Splitting and the sparse power condition passed in sup operator norm. |
| Sequence moments | Passed. The norm bound is uniform in the stage and power. A cut of size m agrees for k < m, including zero. |
| Half-open cells | Passed for the enumeration, refinement, exhaustion, and copying identities. Points on a shared endpoint belong to the cell on the right. |
| Row limit | Passed for the same representative in L¹ and uniformly. The extra moment gives a strictly positive lower bound on the integral of its norm. |
| Cell averages | Passed for the iterates on the common starting vector, eventual integral moments, and the finite transpose identity. |
| Repeated lifts | The action on a dyadic step function stabilizes at every common finer level. Iterated actions give the same moments on the starting function. |
| Limits of step actions | Both orientations satisfy the two endpoint bounds for each increment on step inputs. The integral transpose identity holds at every stage on these inputs. |
| Extension to L¹ | Passed. The repeated actions are linear, extend by density, and converge in operator norm. A common sparse power estimate gives spectral radius zero for both limits. |
| Fixed factors on L¹ | Passed for SpectrumData and the gauges. The point zero is handled by two resolvent equations. The prescribed factors need not have nonzero pairing. |
| Stability of separation on L¹ | Passed. The charge bounds hold for every selected polynomial at all later stages. The finite transpose gives a uniform bound for the direct lift. |
| L¹ cyclicity | Passed. The capped sum is unchanged by copying. The two coordinates are forced in separate blocks. The same test has payoff at least a/4 and norm at most two before passage to the limit. |
| Question 2 on L¹ | Passed. The empty prescription gives the two singleton spectra. The projection specialization has no parameters. |
| Endpoints and consistency | Passed. DualEndpoint, EndpointPencils, and CommonActions identify the actions, transfer powers, and establish agreement on overlaps. |
| Integral testing | Passed. AssociateNorm proves the absolute-integral bound in both directions. IntegralOrbits and IntegralAssociate prove weak density of every tail. |
| Norm testing | Passed. LebesgueOrder derives the small-support estimate from order continuity. NormOrbits proves density in both orientations. |
| L¹ dual and L∞ | Passed. The Riesz representation on a weighted Hilbert space gives a density. The essential bound, approximation in L¹, and isometric inverse are checked. |
| K-functional and rearrangements | Passed. The distribution identity includes infinite level measures. Clipping attains the infimum at every positive t. The real integral is finite there. |
| Fully symmetric spaces | Passed. Both conversions are checked. The concrete L¹ and L∞ spaces satisfy the rearrangement axiom, and the two actions agree almost everywhere on the intersection. |
| Simultaneous prescription | Passed. The common root set, counts, and subsequences precede the quantifier over fully symmetric spaces. The two input factors are L¹ classes that belong to L∞. The zeroth moment is forced by their pairing. |
| Hyperinvariant subspaces | Passed. The common indices work for every realization. The resolvent tests agree on overlaps and give separate dimension and codimension witnesses. |

The 236-module edition at aa679e1a changed only the verification text on page 22 of the PDF. The first 21 pages matched the preceding edition pixel for pixel.

## Proofreading of the illustrated paper

I reviewed the prose, punctuation, and figure captions on all 22 pages. I checked serial commas and the punctuation of clauses joined by “and.” I compared the revised LaTeX source with aa679e1a. All 973 inline math expressions, 51 displayed formulas, and 12 TikZ drawings match in order. The cross-references, citations, bibliography, and 236 Lean modules are unchanged. I inspected all 22 rendered pages and checked that each figure appears on the page that first refers to it. The PDF has 11 bookmarks and 94 links. This is a self-review.

## Expanded illustrations

The 25-page edition includes 21 vector figures. Removing the nine new figure blocks, including their references and captions, from the source at 2cd000c5 reproduces the LaTeX source at a6035143 exactly. The previous twelve drawings remain in their original order. The new numbers refer to the [current guide](README.md#guide-to-the-figures).

| Figures | Check |
|---|---|
| 2 and 4 | On the input (2, 1), the two maps give (2, 0) and (1, 0). Applying them again gives (2, 0) and (0, 0), respectively. For three unit steps, the initial area 5 + 3/2 equals the excess 2 plus the rectangle 9/2. |
| 6 and 8 | The three disjoint classes cover all 36 positions below the diagonal in the nine-row example. For L = 3 and D = 12, the first restriction starts three steps from the diagonal, and the second starts eight steps away. |
| 10 and 14 | The arrow follows j − l = 2, so the moment index is at least 2d. For the signed substitution, the two coefficients are (σ² − σ)/2 and (σ² + σ)/2 at σ = −1, 0, 1. |
| 17 and 18 | The error can use at most one quarter of the unit after averaging retains at least one half. In the scalar example, the seven reciprocals of 1 + ik for −3 ≤ k ≤ 3 lie on the circle of center 1/2 and radius 1/2. This illustrates the change of variable in §8. |
| 20 | The vector moves under Q and then A. The row is pulled back along A and then Q, preserving the pairing even at zero. |

I inspected all 25 rendered pages. Every figure appears on the page of its first reference. The final PDF contains 11 bookmarks and 105 links. The verification note is on page 25. The Lean sources and their replay log are unchanged.

## Final proofreading

I reviewed the 25-page paper, including all 21 captions. I clarified the local notation for the weight cutoff in §4 and the description of the generalized eigenspace in §8. The only change within a theorem, lemma, or corollary was a comma in Theorem 1.2. The 1,082 inline math expressions, 51 displays, 21 TikZ drawings, cross-references, citations, and bibliography match 2cd000c5. All figures remain on the pages listed in the guide. The 236 Lean modules and their kernel replay log are unchanged. This was an editorial self-review.

## Source and review limits

The initial review used the primary version of Kmita and Lizama, Hexagon 2612.03694v1, in particular Theorem A and §§4–8. The later check confirmed the listing. The PDF host refused a repeat fetch, so the theorem and notation comparison relies on the earlier primary reading. In their notation the acting space H is Hilbert. Here X varies, the scalar row is integration against g, and the determinant variable is reciprocal to the spectral variable. Their Hilbert estimates alone would not give the endpoint estimates used here. The paper reconstructs the relevant steps.

I rechecked [Tcaciuc, §4](https://arxiv.org/pdf/1805.03277v2#page=10), [Claude, Lemmas 3.1–3.2](https://hexagonmath.org/pdf/2612.00240v1#page=2), and the title and setting of [Universal Tails](https://rio2016.5ch.io/test/read.cgi/math/1796352648/-100). The earlier Hilbert-space answer is known after translation of notation. The comparison establishes no global priority for the extension. None of these checks is an independent referee report.
