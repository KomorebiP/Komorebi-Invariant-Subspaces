# What the kernel checked

**Lean proves the fixed-factor theorem for the forward operator on complex L¹(0,∞).** [Cells.tcaciuc_projection](lean/HalfLineSpectrum.lean) gives a nonzero rank-one projection F and an operator T with no nontrivial closed invariant subspace such that T and T + F are quasinilpotent. This declaration has no input hypotheses. [Cells.tcaciuc_two](lean/HalfLineSpectrum.lean) allows any prescribed nonzero vector and nonzero continuous linear functional.

**Lean proves the simultaneous theorem with the rearrangement hypothesis of §2.** [rearrangement_theorem](lean/RearrangementTheorem.lean) uses the two a.e. classes of the prescribed factors and a list of moments of positive order. The [guide to the simultaneous theorem](FORMALIZATION.md#the-simultaneous-half-line-theorem) gives the definitions and the order of the choices.

| Result | Inputs | Conclusion |
|---|---|---|
| [Cells.prescribe_one](lean/HalfLineSpectrum.lean) | Fixed nonzero factors on L¹(0,∞), admissible multiplicities, compatible moments, requests and gauges | An injective quasinilpotent operator on L¹ with no nontrivial closed invariant subspace, dense polynomial tails, the full perturbed spectrum, multiplicities, prescribed moments, localized counts and gauge conclusions |
| [Scalar.prescribe](lean/Scalar.lean) | Admissible multiplicities, finite moments and shrinking open targets with counts | An entire normalized determinant with the specified zero orders, coefficients and simple level sets |
| [Gauge.prescribe](lean/Gauge.lean) | The same data, two nonzero rank-one factors on bounded complex sequences, and a countable family of gauges | A single injective quasinilpotent operator with the prescribed perturbed spectrum, geometric and algebraic multiplicities, moments, localized counts, sector infinitude and divergence for every gauge and every positive power |
| [Cells.integral_run](lean/IntegralRun.lean) | A normalized entire function, requests and prescribed moments | Common finite maps and initial function on the half-line, eventual integral moment matching and a bounded nonzero integrable limit density |
| [Cells.limits_on_steps](lean/StepLimits.lean) | The run above and a dyadic step input | Both repeated actions converge uniformly and in L¹ with explicit geometric bounds |
| [Reduction.prescribe](lean/Reduction.lean) | A bounded pairing, separating witnesses for the prescribed factors, and a construction of `Models` for the normalized input function | The spectral results on the first space, an adjoint operator on the paired space and weak density of every nonzero orbit tail on both. Full dual representation gives norm density on the corresponding side. |

Throughout, μ(w) is the desired multiplicity at the spectral point w. The scalar determinant G has order μ(w) at 1/w, for w ≠ 0. The admissibility condition requires μ(0) = 0 and only finitely many nonzero entries outside every disk centered at zero. A finite or empty multiset is allowed. The moment list includes c(0), which equals the pairing of the prescribed factors. A further moment of value one prevents degeneracy even when all the specified moments vanish.

The sequence space in Gauge.prescribe is `BoundedContinuousFunction ℕ ℂ` with the sup norm and discrete domain. The model is a weighted forward shift followed by an invertible change of variables. Coordinate tails are invariant for the shift and their images are invariant for the resulting operator. This explains why this theorem gives no counterexample to the invariant subspace problem by itself.

The quantifier over compact coupling sets follows the subsequence choice. For each target sequence the same subsequence works for every compact subset of ℂ ∖ {0, 1}. A gauge is positive and nondecreasing on the positive reals. The proof forces arbitrarily large finite subsums on individual shrinking targets. It needs no disjointness of the disks. `Gauge.Cone` covers every nonempty open sector excluding zero and stable under positive real dilation.

[Kernel replay](checks/driver.txt) · [Mathematical self-review](REVIEW.md) · [Manuscript](paper/HalfLinePencils.pdf)

## Correspondence with the paper

| Location | Lean declarations in the TQ namespace | What is proved |
|---|---|---|
| §§5–6 | [Resolvent](lean/Resolvent.lean) · hits_local, hits_disk, Transform.expansion | Disk covering from a boundary gap and identification of the resolvent series |
| §6 | [Spectral](lean/Spectral.lean) · small_powers, majorant, disk_control, fixed_moment | Sparse powers force spectral radius zero. Uniform power and moment estimates yield domination. Increment bounds telescope. Fixed moments persist. |
| §6, equation (6.3) | Spectral · controlled_det, limiting_det | Construct an entire surjective exponent, bound its difference from every stage on the designated disk and identify the limiting determinant. |
| §7 | [Branches](lean/Branches.lean) · Tree.estimate, Branches.positive, Tested.cyclic | Binary averaging, positive separation, injectivity, the closed-quotient argument and norm density starting at any iterate with full continuous-dual tests |
| §8 | Resolvent · rank_one_unit, rank_one_spectrum, Transform.roots, Transform.eigen | Rank-one inverse test, scalar detection of nonzero spectral points and eigenvectors |
| §8 | Spectral · spectral_test, collapse, logarithmic_levels, all_other, rank_multiplication | Scalar reduction, collapse and infinitely many distinct eigenvalues in the empty-multiset case. The multiplication rule covers projections and square-zero maps. |
| Theorem 1.1 | [Pencil](lean/Pencil.lean) · persists, prescribe, exceptional | Equality of spectral sets including zero, and the exceptional coupling assertion from the limiting hypotheses |
| Lemma 5.2 | [Multiplicity](lean/Multiplicity.lean) · chart_deriv, chart_simple, simple_in_patch, multiplicity_patch | Given the chart estimates, obtain q distinct points with one-dimensional generalized eigenspaces. A Cauchy estimate replaces the manuscript's Rouché argument for simplicity. |
| Lemma 8.1 | Multiplicity · entry_step, drop_order, entry_zeros, chain_basis, chain_complete, order_multiplicity | For any complex Banach space, an order-r zero at an unperturbed resolvent point gives a generalized eigenspace of dimension r. All higher kernels stabilize. No stage assumptions occur in this theorem. |
| Theorem 1.1 | Multiplicity · prescribed_order, prescribed_multiplicity | Inversion and the nonzero exponential preserve the order of the prescribed zero factor. |
| §8, prescribed factors | [Similarity](lean/Similarity.lean) · avoid_two, common_parameters, moveVector_apply, align_pair | Choose the auxiliary row and vector in a common pairing. On each realization the explicit product is invertible, matches both factors and intertwines the two rank-one maps, including when the common pairing vanishes. |
| Theorem 1.2 | [Localization](lean/Localization.lean) · Chart.count, compact_logs, localized, localized_scale | One subsequence suffices for all compact coupling sets. The same individual eigenvalues work on every quasinilpotent realization of the determinant. |
| Corollary 9.1 | [HalfSpaces](lean/HalfSpaces.lean) · independent_by_rows, cutSpace_properties, spectral_cuts | The hyperinvariant subspaces reflect inclusion. The subspaces and their quotients have explicit linearly independent families. |
| Corollary 9.1 | Localization · infinite_simple, common_cuts | Shrinking chart regions with positive counts give infinitely many simple points, which yield the power-set family. |
| §§6–8 | [Assembly](lean/Assembly.lean) · cut_test_limit, Stages.realize, chart_limit, supply_limit, stage_prescription | Construct the limits from sequences, obtain the data for the determinant and the separation test, and transfer initial local estimates to the limiting charts. |
| §2 and §7 | [Endpoint](lean/Endpoint.lean) · fill, estimate, endpoints, test, split | A nonnegative matrix with row and column sums at most one has a doubly stochastic majorant. Birkhoff's theorem then bounds the matching functional and the parent payoff error for complex finite matrices. |
| §§3–4 | [Shift](lean/Shift.lean) · decay, summable_row, quasi, orbit, realize | Construct the initial positive weights and summable row. The weighted shift is injective and quasinilpotent and has the exact determinant. |
| §4 | [Divisor](lean/Divisor.lean) · enumerate, order, realize | Construct the canonical product, with the correct number of copies at each reciprocal zero. |
| §4 | [Jets](lean/Jets.lean) · seed, series_coeff, moments, forced_moments, from_cuts | The logarithmic Taylor polynomial fixes the moments and the additional coefficient. Later corrections preserve them. |
| Lemma 5.1 | [Placement](lean/Placement.lean) · step | Given the nonzero correction polynomial and parameters, choose a large degree and construct an injective analytic chart while controlling earlier disks and coefficients. |
| §§5–6 | [Schedule](lean/Schedule.lean) · construct, Run.supply, polynomial_schedule, Cuts.stages | Interleave the requests, select the charts and derive the stage hypotheses from one-step estimates. The purely polynomial schedule has an explicit construction. |
| §§4–6 | [Scalar](lean/Scalar.lean) · close_exponents, counts, prescribe | Construct the entire determinant directly from the prescribed scalar data. |
| §7 | [Descent](lean/Descent.lean) · tree, Estimates.test, slots, scaled_slots | Derive the good-leaf estimate and later-cut bounds from local inequalities and a bound on the sum of the normalized losses. Combine two independent child matchings in one parent. |
| §§7–8 | [Pairing](lean/Pairing.lean) · finite_match, weak_dense, from_tests, align, Separates.transport | Match finitely many test values exactly. Prove weak density in Lean's WeakBilin topology, transfer to the transpose and preserve separation under paired changes of variables. |
| §8 | [Realization](lean/Realization.lean) · transport, simple, conclude, prescribe | Conjugate the sequence model to both prescribed factors, including zero pairing. Identify the eigenspaces, multiplicities and localized counts. |
| Corollaries 1.3 and 9.1 | [Gauge](lean/Gauge.lean) · force, all_powers, prescribe, cuts | Obtain sector divergence, retain all original requests and derive the hyperinvariant family at other nonzero couplings. |
| §§4–8 | [Reduction](lean/Reduction.lean) · DualCuts.limits, assemble, prescribe | Construct the limits for one dual pair from cut data and give the conditional theorem with prescribed factors. |
| §4, final weights | [TailWeights](lean/TailWeights.lean) · preserve, bound, small, replace | Starting with a rapidly decreasing provisional row sequence, change the late weights so they tend to zero. Preserve every weighted row coordinate exactly and bound the total change in the rows by an arbitrarily small tolerance. |
| §4, separation | [Separation](lean/Separation.lean) · compact, converges, continuous_value, finite_tests | Prove compactness of the set of bounded sequence pairs with bounded matching cost and two visible blocks. For matrices with controlled tails, construct their pairings from finite sections. Pointwise positive tests then give a finite family and a single positive margin. |
| §§4 and 6 | [Splitting](lean/Splitting.lean) · powers, divisible, evaluate, ideal, split | Bound powers uniformly near a compression. Construct the splitting polynomial in X²ℂ[X] and prove the perturbation estimate for two disjoint selected blocks, with constants independent of the matrix size. |

## Weighted block shifts and separation

The following declarations are in the TQ.Orbit and TQ.MatchSpace namespaces.

| Paper | Lean source | Result |
|---|---|---|
| Lemma 3.1 | [Orbit](lean/Orbit.lean) · shrink, vanishes, kills_zero, block_small | A functional that annihilates the normalized columns from a given index onward vanishes on the corresponding coordinate tail. |
| §3 | [BlockRatio](lean/BlockRatio.lean) · cubic, cross_bound, profile_small | Prove the cubic estimate in the smaller index, with arbitrary positive changes at finitely many boundaries, and decay across late boundaries. |
| §3 | [MatchingSpace](lean/MatchingSpace.lean) · bound_iff, representation, trunc_limit | Realize the completion by finite coordinate tests. Identify its norm, recover the sequence and prove convergence of truncations. |
| §3 | [BlockAction](lean/BlockAction.lean) · gamma_eq, build, Action.power, Action.smooth | Construct the shift, calculate all powers on coordinate vectors and show that one block of shifts takes finite-cost data into the completion. |
| Lemma 3.1 | [ShiftCyclic](lean/ShiftCyclic.lean) · cyclic, adjusted | The polynomial orbit closure equals the coordinate tail. The delayed version needs only a finite matching bound. The weight hypothesis includes the output form of TailWeights.replace. |
| §§2–4 | [MatchingEndpoint](lean/MatchingEndpoint.lean) · bound_sections, infinite_endpoint, pairing | Equate the two finite matching tests. Pass endpoint bounds to infinite matrices with convergent coordinate sums. Realize the bilinear pairing by a continuous functional. |
| §4 | [PowerTests](lean/PowerTests.lean) · detected, continuous_response, finite_powers | A late nonzero row entry detects a power of degree at least the block length. Compactness gives a finite list with one positive margin. |
| §4 | [ChartTests](lean/ChartTests.lean) · paired_bound, Recovers.visible, transported | Transport the matching bound through both changes of coordinates. Derive the required gap in the two supports from finite approximations of coordinate rows. |
| §4 | [ConjugatedPowers](lean/ConjugatedPowers.lean) · power_model, absolute, response_model | Prove absolute summability of the double series and identify the test with the original bilinear pairing of the conjugated power. |
| (4.4) | [NormalizedTests](lean/NormalizedTests.lean) · Contractive.endpoints, contract, separate | Produce a finite set of polynomials divisible by the required power of X. Each is a contraction for every matching bound and on both sequence endpoints. |
| (4.5) to (4.4) | [FlagRecovery](lean/FlagRecovery.lean) · separate_of_flags | Derive the finite coordinate estimates from triangular factorizations and two restricted row bounds. |
| §4, summing the errors | [RowCorrection](lean/RowCorrection.lean) · estimate, choose | Bound the three parts of the sum and prove the parameter order. |
| §4, provisional rows | [ProvisionalRows](lean/ProvisionalRows.lean) · choose_rows, replace_rows | Pass to row norms under the coordinate estimate and use the new Taylor series to justify weight replacement. |

### How the proof of Lemma 3.1 works

Fix a nonzero bounded row w. A test is finitely supported and its moduli are bounded by distinct entries of |w|. A vector acts on every such test by the bilinear sum. Phases recover each finite matched sum. The closed span of the coordinate vectors in the bounded functions on the discrete test set is the completion. The space called **Ambient** is larger. The subspace **tail w 0** is the completion. The shift acts on the ambient space, and its restriction has the stated coordinate action.

I used an annihilator argument in Lean. The paper uses a triangular inverse. For a starting index s, the normalized entries involve the ratio

    R(n,k) = G(s+n+k) G(s) / (G(s+n) G(s+k)),

where G is the product of boundary weights below the coordinate. A periodic diagonal change of scale handles jumps within a block. Jumps across a late boundary tend to zero for each fixed offset. The cubic estimate controls the remaining jumps. This gives a nonnegative majorant of the form w(k) + w(n) for the rescaled off-diagonal entries, where w here denotes an auxiliary summable sequence.

For the normalized input u and scaled functional coefficients v, bound all finite sums of |u(j)| |v(n+j)| by C, uniformly in late n. The lemma **shrink** replaces C by 3C/4 on the same tail. Iteration forces every late coefficient to vanish. The diagonal then forces the earlier coefficients down to the starting index. Separation by a continuous functional on a closed quotient gives the closure equality. This proves the asserted orbit result without claiming a formal proof of the particular inverse constructed in the paper.

### Exact inputs to the separation theorem

In **separate**, p is the block length d of §4. The operator is P B U, where B is the forward shift, U P is the identity and V is the algebraic transpose of P. The three matrices have finite rows and uniform absolute row and column bounds. The lemma needs no conjugation of complex scalars in the row pairing. The two conditions **Recovers** ask for finite row combinations whose errors in the sum of absolute coefficients, multiplied by the input bound, are strictly below the visibility threshold.

For the first observed block, the allowed rows of U have indices below the cut L. For the last observed block, the allowed rows of V have indices at least L+p. Thus some nonzero transformed input coordinate i and row coordinate j satisfy i+p ≤ j. The proof derives pointwise and uniform separation. It does not assume a nonzero tested moment. Empty admissible sets are allowed.

### Recovering the two observed blocks

[Flag.transfer](lean/FlagRecovery.lean) starts from matrices G, H and J with GH = I and H = JU. Fix a set of retained indices. Assume each retained row of J is supported there. Expand the coordinate using GH and keep only the retained rows of H. Substitution of JU expresses this finite sum using retained rows of U. The error is exactly the discarded part of the row of G applied to H. [Flag.recover](lean/FlagRecovery.lean) bounds its sum of absolute coefficients by the discarded row sum times the bound on H.

For [separate_of_flags](lean/FlagRecovery.lean), take P equal to the paper's basis map U′ and take U = P⁻¹ and V = Pᵀ. The cut L below counts coordinates, so it equals the block cut in the paper times d.

| Observation | Retained indices | G | H | J |
|---|---|---|---|---|
| First block, using U | less than L | C | C⁻¹ | C⁻¹P |
| Last block, using V | at least L+d | (C⁻¹)ᵀ | Cᵀ | (P⁻¹C)ᵀ |

These are the intended substitutions. Lower block triangularity of C⁻¹P and P⁻¹C gives the two support conditions. The discarded row sums are bounded by the corresponding restricted matrix norms in (4.5). Lean checks the conclusion under these algebraic identities, support properties and row bounds. The finite polynomial identities for C are checked below. The block estimates and both triangular identities are now proved in §4 of the companion. [FirstRecovery](lean/FirstRecovery.lean) and [LastRecovery](lean/LastRecovery.lean) give the two corresponding recovery steps.

### The last column and the two tails

[PrefixCancellation](lean/PrefixCancellation.lean) derives the entries of the Krylov basis and its inverse from the same prefix products. At distance k the polynomial entry is a scalar times Xᵏ. The scalar is a Taylor coefficient of the reciprocal prefix for the basis, and of the direct prefix for the inverse. If the full product agrees with 1 below degree L, the reciprocal prefix for the discarded entry at distance k < L agrees through degree k with a polynomial of degree at most k−1. Hence that entry vanishes. The sign convention is A−W.

[DiagonalBounds](lean/DiagonalBounds.lean) assumes nonvanishing on the closed disk of radius R and a common boundary bound B for the products and reciprocals. Each scalar is bounded by B/Rᵏ. A monomial estimate M(R/4)ᵏ on the evaluated powers therefore bounds each block by BM/4ᵏ. Every fixed row or column meets each distance at most once. Starting at distance L gives the bound (4/3)BM/4ᴸ. The two rectangular restrictions and the defect share this bound when H ≥ 2L. The full matrices use L = 0.

[uniform_tails](lean/UniformTails.lean) chooses one length threshold for these three bounds in any complex normed algebra. Assume ‖aⁿ‖ ≤ M(R/8)ⁿ for the padded old operator and ‖u−a‖ ≤ R/(8M). The proof bounds ‖aᵏuⁿ‖ by M(R/8)ᵏ(R/4)ⁿ by induction on n. This permits noncommuting perturbations. Taking k = 0 supplies the estimate used above. For the normalization of the paper take R = δ/2. The result controls the sums of block norms, including the products of bounds needed in (4.5), uniformly in the dimension. The following construction supplies the prefix and power hypotheses.

### Choosing the diagonal and the block operators

The code uses normalized entries σᵢ with end values −1/δ and 1/δ. [DiskFactors](lean/DiskFactors.lean) truncates the germ of exp(−log(1−(z/δ)²)/n) through degree L−1. The nth power of the copy cancels the two outer factors through this same degree. Cauchy estimates on the circle of radius 3δ/4 imply that on the smaller disk of radius δ/2 the copy differs from 1 by at most 12/n. For large n, it has no zeros on the disk of radius δ/τ. Factoring over ℂ and padding to length L gives the interior entries.

[choose_diagonal](lean/PrefixBounds.lean) concatenates n copies between the signed endpoints. A complete copy and its reciprocal have norm at most exp(24/n) for n ≥ 24. A partial copy costs at most exp(1) and the two end factors together cost at most exp(2). The common bound exp(27) is fixed before L. This proof uses a larger constant than the manuscript. No optimization of the constant is required.

[CutPowers](lean/CutPowers.lean) bounds every shift segment at an arbitrary positive geometric rate, absorbing the finitely many early weights into a single constant. It expands the powers of the actual truncated step in the orbit frame. [old_bound](lean/CutTranspose.lean) controls all admissible cuts, the padded operators and their finite bilinear transposes. [with_tails](lean/PhysicalTails.lean) uses the maximum of the two evaluated block norms and sums it in both directions. Its estimates include both rectangular restrictions and the normalized last column. The smallness threshold for the prolongation parameter is independent of the cut.

### The inverse and the corrected row

[InverseFormula](lean/InverseFormula.lean) treats G = C⁻¹V as a lower triangular matrix with a single polynomial g on its diagonal. The strictly lower part gI−G is nilpotent. A finite sum gives a polynomial numerator for the inverse, with denominator gᴰ and g(0) = 1. Evaluating the reciprocal at t uses exactly d terms since tᵈ = 0. The inverse works on both sides, and the proof also establishes the lower triangularity of V⁻¹C after substitution.

[BoundedInverse](lean/BoundedInverse.lean) factors 1−gᴰ as Xu(X). First it bounds u(t) by a fixed K ≥ 1. Then it bounds the powers of t at rate 1/(2K). The resulting geometric series controls V(t)⁻¹ in both endpoint orientations uniformly in d. The choice of this bound follows the diagonal and precedes the provisional shift weights.

[ComparisonIdentity](lean/ComparisonIdentity.lean) proves equality on every bounded input. Through index H the products of the initial weights cancel exactly and the comparison row equals the average of the outer rows of V(t) composed with χ. From H+1 through J the row vanishes. [ComparisonTail](lean/ComparisonTail.lean) gives a uniform geometric estimate for the remaining terms and chooses J before the old cut. [RowTransport](lean/RowTransport.lean) proves the row product law and transfers the summed errors through the inverse.

[physical_step](lean/PhysicalStep.lean) makes the choices in a single construction. If C bounds the change of basis and its inverse and κ = ξ/(8C), the error is less than C(2κ+κ)+ξ/4 = 5ξ/8. This proves the third inequality in (4.2) for the block row measured by the sum of its functional norms. The starting vector is copied into the two outer blocks. Physical.moment verifies the series for every power with the transported row, Physical.old_moment identifies the unchanged coefficients and Physical.power proves the exact d-step identity on the image of the supported blocks.

### The provisional row errors

[RowCorrection](lean/RowCorrection.lean) numbers the moments from zero, so entry n is the coefficient of degree n of the negative old determinant. Entry zero represents the extra moment at −1. Write q = ηβ and r = 2⁻ᵈ. For r < q < 1 the total weighted error is bounded by

    A B [ r + q/(1 − q) + (r/q)/(1 − r/q) ].

Here A bounds the sum of |P(l,k)| ρᵏ / βˡ. B bounds the sum of 2ⁿ ρ |m(n)| / ρⁿ with the shifted indexing. Entireness at 2/ρ supplies B. [cauchy_envelope](lean/RowCorrection.lean) bounds the coefficients of the exponential of the truncated logarithm uniformly in the truncation order. It assumes analyticity up to the indicated circles and a bound M on the original logarithm. Cauchy's inequality on the outer circle bounds the truncated series on the inner one by 2M. Two more applications bound the coefficients in the two variables. This inequality and ρ ≤ R/2 supply A uniformly by two geometric series. The three terms account for the diagonal after cancellation, l > j and l < j, respectively. The estimate holds even for different finite summation sets at each coordinate. [choose](lean/RowCorrection.lean) first fixes η below any given positive ceiling, then proves the desired estimate for all sufficiently large d.

[ProvisionalRows](lean/ProvisionalRows.lean) proves that k ≤ al and d > a make the convolution finite. It identifies the difference of the two sums with the surviving terms used in the bound. **choose_rows** applies the coordinate and product bounds to get a summable sequence of row norms with total below κ. **provisional_product** derives the product bound from positive weights eventually equal to β. For fixed d, **entire_rows** uses the Taylor series of the new negative determinant to give the decay required by [TailWeights.replace](lean/TailWeights.lean). **replace_rows** then preserves the weighted rows exactly while making the total change arbitrarily small. **separate_rows** uses that very same choice of weights in the separation theorem. It returns the row identities and finite tests simultaneously.

The old determinant controls the provisional error as d grows. The new determinant controls the late rows once d has been fixed. The next results supply the coefficient and coordinate estimates used above and construct the corresponding functionals.

## The extension in orbit coordinates

[scheduled](lean/OrbitSchedule.lean) constructs a run for any normalized entire Ω, any finite list of moments, any admissible collection of requests and any plan assigning finite settings to each stage and old model. The initial polynomial is the logarithmic seed. Every stage has a row on bounded sequences. The row evaluates on the successive orbit vectors to give the prescribed coefficients through K, with one more coefficient equal to one. The same run supplies the charts of §5 for all requests.

The distinction between coordinates matters. In [Interpolation.next](lean/OrbitSchedule.lean), the adjusted weights and the actual row carry over to the next stage. The row is pulled back through the orbit basis. The new basis maps in these coordinates are the identity. Each stage has its own coordinates. Convergence of the pulled-back operators in a single physical realization does not follow from this construction.

| Paper | Source and entry point | What is proved |
|---|---|---|
| §4, coefficient support | [GradedJets](lean/GradedJets.lean) · graded.row, stable | If the coefficient of vʲ has degree at most aj in s and the constant row vanishes, analytic composition at zero preserves the bound. The first j+1 Taylor terms suffice. |
| §4, moment convolution | [ReciprocalProduct](lean/ReciprocalProduct.lean) · scaled_coeff, discrepancy, preserve | For d > a the substitution s = 1/z, v = εzᵈ gives a polynomial increment even at zero. Extracting the coefficient of degree jd+i+1 gives the finite sum used for the error. Degrees n with n+a < d are unchanged. |
| (4.3) | [LogUpdate](lean/LogUpdate.lean) · matching, uniform, bump_inputs, update_moments | The truncated logarithm gives the required initial rows after exponentiation. A single disk and coefficient bound work for every truncation order. The increment has the form required by the scheduler. |
| (4.6) | [Prolongation](lean/Prolongation.lean) · Cut.coordinates, OnHead.l1 | Construct the prolonged orbit and its dual, prove nilpotence at d, and bound every supported functional by its orbit coordinates. The constant is independent of d. Its norm equals the sum of the moduli of its entries. |
| §4, corrected rows | [InterpolatedRows](lean/InterpolatedRows.lean) · interpolate, Interpolation.tests | Choose η before d. The adjusted functionals are supported on the block, their norms are summable, and their total distance to the comparison rows is below 2κ. They supply the weight profile for separation given the two matrix factorizations and bounds. |
| §4, block powers | [CoupledPowers](lean/CoupledPowers.lean) · cut_power, Interpolation.realizes | Every d-step path crosses one block boundary. For inputs supported on the first d coordinates of each block this gives the exact shift. The row series on each orbit power has the required sum after any algebraic change of block coordinates. |
| §4, old cut | [CutEstimates](lean/CutEstimates.lean) · compression, extend_orbit, row_change, col_change | Verify the compression and preserve the initial orbit. The prolongation changes absolute row and column sums by at most ρ in the sense that the difference matrix has both sums bounded by ρ. |
| §4, row at the cut | [CutLimit](lean/CutLimit.lean) · old_cut, cut_limit | Identify the old row on the compression. For any tolerance, one cut threshold works for all larger block lengths in the old model. |
| §4, parameter order | [InterpolationStep](lean/InterpolationStep.lean) · interpolate_step | Combine the analytic and operator identities for the same update. Choose ρ, then a sufficiently late admissible cut, then η subject to an additional ceiling, then any sufficiently large d. |
| §§4–5, initialization | [FirstCoupling](lean/FirstCoupling.lean) · initial, kernel_slice, first_step | Construct the initial model. A polynomial matrix with the specified shift at zero gives the constant slice and therefore the uniform bounds used above. |
| §4, finite matrices | [KrylovCoupling](lean/KrylovCoupling.lean) · inverse, Wnil, defect_col, lower, concrete | Construct the Krylov basis and its two-sided inverse. Verify the last-column defect, the lower triangular relation, the intertwining identity and the matrix value at zero. Apply the first step. |
| §§4–5, iteration | [OrbitSchedule](lean/OrbitSchedule.lean) · stages, scheduled | Instantiate Schedule.Extension in orbit coordinates. Retain the chosen weights, rows and moment identities at each transition. Construct the scheduled run. |

### Notation and scope

The polynomial called p in the logarithm argument is P−1. The function f is the negative determinant, so its coefficient at zero is −1 and its coefficient of degree n+1 is mₙ. The formula for the updated determinant includes z = 0. The formula with division by εʲ is used for positive η and ρ.

In the finite coupling, H = D−1 and δ = β/32. The entries of σ in the code are the paper's diagonal entries divided by δ. The matrices A and W in the Krylov module are Z₀/δ and Z/δ. The verified defect has only one possible nonzero column, equal to the discarded iterate of A. The formula holds for every diagonal. It supplies no smallness estimate by itself.

The functional in [Interpolation.realizes](lean/CoupledPowers.lean) is evaluated by a convergent series on the stated orbit. The conjugacy there is an algebraic equivalence of the full product of blocks. Physical.moment now makes the specific substitution in Lemma 4.1 and sums the transported row against the conjugated orbit.

## The three estimates and the iteration in sequence coordinates

The entry points are [stage_estimates](lean/StageEstimates.lean), [Link.bounds and physical_run](lean/PhysicalRun.lean). The first chooses compatible data for a single stage. The second proves (4.2) for the actual successor in a transition. The third constructs a run with such a transition at every index. Here is how the hypotheses pass from one proof to the next.

1. **Both endpoint norms.** [BlockEndpoints](lean/BlockEndpoints.lean) controls a polynomial in the prolonged shift and its finite transpose. The sup test uses bounded inputs. The ℓ¹ test uses all finite partial sums of the masses in the blocks. [BridgeEstimate](lean/BridgeEstimate.lean) bounds the first difference by ρ plus a fixed multiple of η. The multiplier may depend on the cut and on ρ. The ceiling on η is chosen before d.
2. **The dth power.** [FiniteBlocks](lean/FiniteBlocks.lean) distinguishes zero extension from extension by the identity. [OuterShift](lean/OuterShift.lean) isolates the outgoing weight and the shift on the remaining blocks. [SignedDiagonal](lean/SignedDiagonal.lean) bounds the difference at the two outer positions by the prolongation error and handles the interior with the uniform power estimate. [PowerEstimate](lean/PowerEstimate.lean) combines this bound with the last-column defect. In the simultaneous choice β = ξ/64 and the provisional weight at H is β/(2C). The bound on the interior precedes ρ. The tail tolerance can be made arbitrarily small.
3. **One sequence of coordinates.** [SequenceBlocks](lean/SequenceBlocks.lean) identifies index jd+i with coordinate i in block j for i < d. Both directions are linear and inverse on supported blocks. [SchurBounds](lean/SchurBounds.lean) tests finite phases and coordinate vectors to bound every absolute row and column sum. The row error is summable with total less than ξ. [PhysicalEstimates](lean/PhysicalEstimates.lean) verifies that S preserves support. Hence the dth power of the flattened operator is the flattening of the dth power. The scalar ε = ηρᵈ is positive.
4. **Admissible cuts.** [AdmissibleRows](lean/AdmissibleRows.lean) converts a map respecting all sufficiently late cuts into a matrix with finitely supported rows. [FrameCoordinates](lean/FrameCoordinates.lean) proves reconstruction in the prolonged basis. [PhysicalBasis](lean/PhysicalBasis.lean) composes this basis with V(t), proves both inverse identities on sequences and supplies the matrix bounds. [NextModel](lean/NextModel.lean) constructs a successor with all cuts (n+1)d for n ≥ H and pulls its row through the inverse.
5. **Identifying the successor.** [BoundaryShift](lean/BoundaryShift.lean) verifies the two cases of the scalar shift. The weight is one inside each block and ε times the adjusted weight at a boundary. [CoordinatesIdentity](lean/CoordinatesIdentity.lean) identifies the resulting model operator with the flattened conjugated operator on arbitrary sequences. On bounded sequences the new functional agrees with the transported series, in particular on each coordinate vector.
6. **Iteration.** [PhysicalSchedule](lean/PhysicalSchedule.lean) permits the tolerances, cut threshold, number of retained moments and ceiling on η to depend on the stage and previous model. The same chosen exponent supplies the analytic increment. At every stage of [physical_run](lean/PhysicalRun.lean) the series has the prescribed moments and the extra moment of value one. The run supplies the charts for each request. The conclusion compares a successor with the repeated old compression. [LebesgueLimits](lean/LebesgueLimits.lean) gives convergence after dyadic transport.

## Separation for the constructed successor

[Link.separate](lean/SeparationStep.lean) applies to every link of [physical_run](lean/PhysicalRun.lean). For positive b and M, set the tail tolerance at or below b/(2M). The theorem returns the copied vector, the retained moments, admissible cuts and the tests of (4.4) for the same successor as [Link.bounds](lean/PhysicalRun.lean). The observations are the first d coordinates and coordinates Hd through Hd+d−1. The input pair has both sup norms at most M, a coordinate of magnitude at least b in each of the respective observations and matching cost at most M on every finite initial section.

The conclusion of [Link.tests](lean/PhysicalTests.lean) gives a finite family of polynomials divisible by Xᵈ. Each acts contractively on the matching spaces and at both endpoints. For every admissible pair, one test gives an absolutely convergent pairing with real part at least μ. The same positive μ works for all pairs at this step. Its value and the family may vary at subsequent steps.

* [RowTranspose](lean/RowTranspose.lean) uses the cut structure to transpose the matrices and proves the reversed product identity by finite summation. The pairing is bilinear.
* [MatrixEntries](lean/MatrixEntries.lean) and [RestrictedEntries](lean/RestrictedEntries.lean) transfer the two restricted matrix bounds from (4.5) to sums over scalar coordinates. The first observation needs a row sum and the second a column sum.
* [TriangularBlocks](lean/TriangularBlocks.lean) verifies that C⁻¹V and V⁻¹C preserve the required tails after substitution. The repeated frame changes act within each block. [FlagProducts](lean/FlagProducts.lean) bounds the two products needed for the factorizations.
* [FirstRecovery](lean/FirstRecovery.lean) recovers the first observation from indices below Ld. [LastRecovery](lean/LastRecovery.lean) uses the transpose to recover the second from indices at least Ld+d. Each discarded contribution is bounded by v max(1,r), where r and v are the full and restricted bounds. Both v and rv are below the chosen tolerance.
* [PhysicalTests](lean/PhysicalTests.lean) applies [Interpolation.tests](lean/InterpolatedRows.lean) to those two factorizations. The proof uses the adjusted weights from the same interpolation. A separate use of the choice of d proves preservation of the requested finite list of moments in [SeparationStep](lean/SeparationStep.lean).

## Choosing the errors at successive stages

[Budget.adaptive_run](lean/AdaptiveRun.lean) specializes the physical transition to the choices in §6. Each state stores the current model, the smallest margin seen so far capped at one, a required size for the next cut, a finite family of polynomials and a finite list of powers. The initial cut has at least three coordinates. Each later cut contains at least the first H+1 full blocks of the preceding step. In particular the cut sizes grow at least threefold.

* [PolynomialBudget](lean/PolynomialBudget.lean) starts with the zero polynomial, keeps every old test, and adds the new separating tests and a split polynomial for every ordered pair of old tests. Every member is divisible by X². A single positive tolerance can meet the finitely many polynomial restrictions before the cut is chosen.
* [PowerBudget](lean/PowerBudget.lean) selects a positive power for each stage. The same exponent makes every admissible old compression and its finite transpose small, for every allowed padding length. The stage tolerance also meets all the scalar restrictions for the powers recorded at earlier stages.
* [AdaptiveStage](lean/AdaptiveStage.lean) chooses the separation thresholds 1/(n+1) and 4^(n+1) for the transition out of stage n. The separation margin and tests become known at the end of that transition and enter the new state. The stage charge is 4⁻ⁿ times the current capped margin divided by 256.
* [LaterErrors](lean/LaterErrors.lean) proves that every earlier selected exponent remains active. For the margin μ obtained at level j = n+1, the sum of all subsequent charges is at most 4⁻ʲ μ/128. [Budget.quarter](lean/AdaptiveRun.lean) shows that for each fixed nonnegative matching bound J, the product of J with that tail is at most 2⁻ʲ μ/4 at all sufficiently late levels.

## Operator estimates on bounded sequences

[SequenceGrowth](lean/SequenceGrowth.lean) applies the adaptive tolerances to the operators on bounded sequences with the sup norm.

1. [BoundedModel](lean/BoundedModel.lean) constructs a continuous linear operator acting by the model on every bounded input. The proof bounds a coordinate by taking an admissible compression containing it. [CompressedPowers](lean/CompressedPowers.lean) proves that the cut retains precisely the first m output coordinates of each positive power. It then deduces the norm comparison and applies the selected small power to the full operator.
2. [RepeatedOperators](lean/RepeatedOperators.lean) proves the norm and power identities for repetition with zero padding. [SignedOperators](lean/SignedOperators.lean) constructs the projections onto positions 0 and H. The signed comparison has the same upper norm bound as the repeated compression, because the positions are disjoint. The two strict operator comparisons in (4.2) now hold in the continuous linear endomorphism algebra.
3. [Visit.transport and Visit.split](lean/SequenceGrowth.lean) verify ordinary polynomial transport and (6.1) for all the relevant polynomials from the previous family. [Visit.growth and sparse_steps](lean/SequenceGrowth.lean) prove the one-step model norm estimate and the sparse power condition in Schedule.Cuts for the uncompressed sequence models in the sup norm.

[BothLimits](lean/BothLimits.lean) handles both orientations. The bounds used by the lifts to the target spaces come from [ExactSpaces](lean/ExactSpaces.lean).

## Moments and the dyadic starting vector

[ModelMoments](lean/ModelMoments.lean) identifies the kth orbit vector of a sequence model as its kth basis column multiplied by the accumulated weight. The norm of the initial column cannot increase when that vector is copied into the two outer positions. [RowGrowth](lean/RowGrowth.lean) uses the full row series on each bounded input. The two half rows together cost exactly the norm of the cut functional. The new functional therefore has norm bounded by the old norm plus the stage tolerance.

[MomentMatching](lean/MomentMatching.lean) gives one bound for every moment at every stage. The constant multiplying the norm of the kth power is the initial column norm times the sum of the initial row norm and two. For k below the cut size, the kth orbit vector is already supported inside the cut. The cut row then gives exactly the kth moment. This equality holds eventually for every fixed k.

[CellOrder](lean/CellOrder.lean) numbers the cells in each initial interval by a bijection. The two observed positions go to the even and odd children of each old cell. The padding and intermediate coordinates fill the rest of the interval. [DyadicCells](lean/DyadicCells.lean) uses half-open intervals. The right endpoint at level n is the cut size divided by 2ⁿ. Every nonnegative point eventually belongs to exactly one cell at each later level. [CopiedFunction](lean/CopiedFunction.lean) proves pointwise equality of the step functions obtained by copying the starting vector. It also proves the copying identity for any vector supported in an old cut.

## Integral moments and the nonzero row

[IntegralRun](lean/IntegralRun.lean) gives the following result for any entire Ω with Ω(0) = 1, any requests and any finite list of moments. One run supplies the analytic charts and the finite maps on the half-line. Their common starting vector is the indicator of [0,1). For each fixed k the integral of the kth iterate against the stage density equals the kth model moment at every sufficiently late cut. This includes the prescribed moments and the extra moment of value one. The limit density g is bounded and integrable. Its integral over [0,1) is b(0).

* [DensityVectors](lean/DensityVectors.lean) multiplies the cut row by 2ⁿ. The old density is copied to the two child cells before the difference is taken. [CellIntegrals](lean/CellIntegrals.lean) proves measurability and computes the integral of the norm exactly as 2⁻ⁿ times the sum of the absolute coordinates.
* [DensitySteps](lean/DensitySteps.lean) bounds the integral of the absolute increment by the stage charge and the pointwise increment by 2·2⁻ⁿ. [DensityLimit](lean/DensityLimit.lean) combines geometric convergence and Fatou’s lemma. The same limit has pointwise error at most 4·2⁻ⁿ and L¹ error at most 2·2⁻ⁿ. These bounds concern Lebesgue measure on the real line. All functions vanish on the negative half-line.
* [CutPairing](lean/CutPairing.lean) evaluates the bilinear integral on step functions. [CellAverages](lean/CellAverages.lean) recovers the coordinates by normalized cell integrals. [LiftedMoments](lean/LiftedMoments.lean) then identifies every iterate of the finite map on the common vector. [IntegralTranspose](lean/IntegralTranspose.lean) proves the transpose identity for arbitrary inputs integrable on each of the finitely many cells. There is no complex conjugation.
* [DensitySeed](lean/DensitySeed.lean) identifies the integral over [0,1). [NonzeroDensity](lean/NonzeroDensity.lean) bounds the absolute value of the (K+1)st orbit function by a single constant C independent of the cut. Passing the extra moment through the L¹ error bound gives 1 ≤ C ∫ |g|, even when every prescribed moment is zero.

These maps act on measurable representatives. [EndpointGraph](lean/EndpointGraph.lean) and [CommonActions](lean/CommonActions.lean) prove compatibility of the limits and agreement of the lifts.

## Repeated lifts on dyadic step functions

[CutRefinement](lean/CutRefinement.lean) distinguishes the cell-average map at a fixed level from the action of the repeated matrices on finer step spaces. Suppose f belongs to level m and the matrix comes from level n ≤ m. Repeat and pad the matrix to level m and apply it to the coordinates of f. The result is unchanged as a function when evaluated at any finer level. This proves that the action on the union of step spaces is well defined. It preserves that union. The iterates on the common starting vector still give exact integral moment matching at every sufficiently late level.

[StepLimits](lean/StepLimits.lean) proves the transpose identity for the repeated actions at each stage on any two dyadic step functions. The cut at the next level consists of whole blocks. This matters when a repeated matrix is transposed. The comparison with the repeated old matrix therefore holds in both orientations. For either action, the L¹ norm of the increment is bounded by the charge times the L¹ norm of the input. The analogous estimate holds pointwise with any uniform bound on the input.

For each dyadic step function f bounded by M, both actions converge uniformly and in L¹. At stage n either limit has uniform error at most 2·2⁻ⁿ M and L¹ error at most 2·2⁻ⁿ ‖f‖₁. These estimates apply on the union of the step spaces. The next step extends them by density.

## Spectral prescription on the Lebesgue half-line

[Cells.prescribe_one](lean/HalfLineSpectrum.lean) takes any nonzero vector x and nonzero continuous linear functional φ on complex L¹(0,∞), admissible multiplicities μ, a list c(0), …, c(K) with c(0) = φ(x), localized requests and a countable family of gauges. Its hypotheses contain no lift, separation or existence assumption. The output is a bounded operator A on this L¹ space such that

* A is injective and has no nontrivial closed invariant subspace. For every nonzero v and every k ≥ 0 the polynomial orbit of Aᵏv is norm dense.
* A has spectral radius zero. Zero stays in the spectrum at every complex coupling.
* At coupling one, the spectrum consists of zero and exactly the points where μ is nonzero. At those nonzero points the algebraic multiplicity is μ and the eigenspace is one-dimensional.
* The prescribed moments φ(Aᵏx) equal c(k) through K, and the next moment equals one.
* The localized counts and the sector and gauge conclusions hold for the same operator.

The space in Lean is Lp ℂ 1 for Lebesgue measure restricted to [0,∞). The value at zero has no effect on its equivalence classes. The proof uses the following steps.

1. [StepDensity](lean/StepDensity.lean) constructs the submodule of dyadic functions and identifies its integral norm with the norm in L¹. [DenseRange](lean/DenseRange.lean) first approximates an integrable function by a continuous function of compact support. Sampling at left endpoints then gives arbitrarily close dyadic approximations by uniform continuity and exhaustion.
2. [StepOperators](lean/StepOperators.lean) proves linearity and extends each repeated action to L¹. The norm is controlled by the sup operator norm of the transposed matrix. [LebesgueLimits](lean/LebesgueLimits.lean) proves convergence in operator norm for both sequences.
3. [LiftPowers](lean/LiftPowers.lean) verifies the power identities on every refinement using the whole-block property. [SharpGaps](lean/SharpGaps.lean) retains the smaller tolerance ξ of the selected transition. [SparseLifts](lean/SparseLifts.lean) then gives a single sequence of exponents for the model and both lifted actions. Both L¹ limits are quasinilpotent.
4. [LebesgueRows](lean/LebesgueRows.lean) constructs the integral functionals and proves operator norm convergence. [LebesgueStages](lean/LebesgueStages.lean) supplies every field of Stages for the common starting function. [HalfLineScalar](lean/HalfLineScalar.lean) realizes the analytic prescription on L¹ with the indicator of [0,1) and the constructed density.
5. [SpectrumAtZero](lean/SpectrumAtZero.lean) transports the moments and determinant through an invertible similarity. A second argument shows that zero is spectral at coupling two by the simple eigenvalues approaching zero. If zero were in the resolvent at any coupling s, the rank-one test relative to that operator would force both −s and 2−s times the same scalar to equal one. [HalfLineSpectrum](lean/HalfLineSpectrum.lean) uses this argument for the fixed factors. It does not assume that the base operator is injective.

## Cyclicity on the Lebesgue half-line

The proof uses a direct variant of §7. Test the input x against an arbitrary continuous linear functional ψ. Normalize both norms to one. At level j every cell has length δⱼ = 2⁻ʲ. For finite arrays write

    |v|ⱼ = δⱼ ∑ᵢ |vᵢ|,      [v,w]ⱼ = δⱼ Re ∑ᵢ vᵢ wᵢ.

On each cell I take wᵢ = ψ(1ᵢ)/δⱼ, where 1ᵢ is its indicator. Then ‖w‖∞ ≤ 1 and [v,w]ⱼ is exactly the real part of ψ evaluated at the step vector v. [UnitSteps](lean/UnitSteps.lean) proves these identities and finds a step function u of norm at most one with Re ψ(u) > 1 − 1/64. No representation theorem for the continuous dual is required.

### The two coordinates

Choose a step function z within 1/64 of x in L¹. Take n large enough to represent z and u at level n−1. Write zⱼ and uⱼ for their copies at level j. [VisibleBlocks](lean/VisibleBlocks.lean) proves that the capped sum δⱼ ∑ᵢ min(|zⱼᵢ|,b) is unchanged under refinement for each b ≥ 0. At the original finite level it is bounded by b times the total cell length. Consequently we may require the capped sum at level n−1 with b = 1/n to be at most 1/4. We also take δₙ < 1/32.

[ReferenceSteps](lean/ReferenceSteps.lean) uses the loss

    Dⱼ(v,w) = 4 |v−zⱼ|ⱼ + 4 (1−[uⱼ,w]ⱼ) + δₙ |v|ⱼ.

[RetainedSlots](lean/RetainedSlots.lean) restricts the arrays to two disjoint blocks. Their average mass is at most the original mass. The same estimate holds for distance from a copied reference function. The two pairings against the children of u average to the parent pairing. Thus the average loss cannot increase as we descend.

If Dₙ < 1, the first child's distance from zₙ₋₁ is less than 1/2. If all its coefficients had modulus below 1/n, the triangle inequality and the capped sum would give ‖z‖₁ < 3/4, a contradiction. The pairing of the second child against uₙ₋₁ exceeds 1/2. This forces a coordinate of w of modulus at least 1/n in that block. Finally δₙ |v|ₙ < 1 bounds the unscaled sum of |vᵢ| by 4ⁿ, which also bounds every finite matching against w. These are the exact hypotheses of the finite separation test.

### One polynomial with two bounds

Let Aⱼ denote the finite cut and Bⱼ its transpose. Put a = δₙ μₙ, where μₙ is the new margin at transition n−1. Let bⱼ be twice the charge θⱼ for transition j. Then θⱼ + bⱼ₊₁ ≤ bⱼ, bⱼ tends to zero and 2 bₙ ≤ a/4. For every level M ≥ n, [GainInduction](lean/GainInduction.lean) yields a polynomial q in the stored family with

    [v,q(B_M)w]_M ≥ a (1−D_M(v,w)) − (bₙ−b_M) |v|_M,
    ‖q(B_M)‖∞ ≤ 1 + bₙ − b_M.

At the initial level [LeafPayoff](lean/LeafPayoff.lean) uses the separating test when Dₙ < 1. Otherwise the zero polynomial suffices. [IntegralRun](lean/IntegralRun.lean) retains the initial zero test explicitly. [SeparationEstimates](lean/SeparationEstimates.lean) bounds the signed power on the finite transposes using the column estimates. [PolynomialDescent](lean/PolynomialDescent.lean) combines the two independent child tests. Their ideal parts have disjoint output blocks, so the norm is bounded by the larger child bound. The perturbation changes the paired value by at most θⱼ times the parent mass. This proves both inequalities by induction.

### The limit and the prescribed factors

[PositiveStep](lean/PositiveStep.lean) takes a step vector y within min(1/64,a/32) of x at a late level M with b_M < a/16. Its mass is at most two and its loss is at most one half. Thus the payoff is at least a/4. [StepPolynomials](lean/StepPolynomials.lean) transfers the norm bound to q(T_M) on L¹. The same q satisfies ‖q(T_M)‖ ≤ 2 and ‖q(T)−q(T_M)‖ ≤ b_M. Hence

    Re ψ(q(T)x) ≥ a/4 − 2 ‖x−y‖₁ − b_M > 0.

Every selected polynomial has a factor X². Removing one X gives a positive test on Tx. [LebesgueCyclic](lean/LebesgueCyclic.lean) transfers the tests through the same invertible operator that aligns the prescribed factors in [HalfLineSpectrum](lean/HalfLineSpectrum.lean). A kernel vector would contradict the positive test. The quotient argument gives norm density starting at every iterate of every nonzero vector.

With μ identically zero, [tcaciuc_two](lean/HalfLineSpectrum.lean) gives spectrum {0} for both T and T + F. The declaration tcaciuc_projection chooses factors with φ(x) = 1 and proves F ≠ 0 and F² = F for F = φ.smulRight x. These statements concern one concrete L¹ space. The integral transpose on that space and the simultaneous realization require additional work.

## A sufficient condition for approximation of general pairs

The last section of [LebesgueCyclic](lean/LebesgueCyclic.lean) proves two abstract lemmas for §7. The L¹ proof above is independent of them.

Fix x and y and approximating sequences uᵢ and vⱼ in two complex vector spaces. Let S be a family of bilinear forms with finite K = sup |f(x,y)| over f in S. Suppose f(uᵢ,y) tends to f(x,y) for each f and f(uᵢ,vⱼ) tends to f(uᵢ,y) for each fixed i. Suppose also that a test on the two truncations can be combined with a second test on the two remainders. More precisely, for any f,g in S and any scalars a,b of modulus at most one there must be h in S with

    h(x,y) = a f(uᵢ,vⱼ) + b g(x−uᵢ,y−vⱼ).

[Truncations.tails](lean/LebesgueCyclic.lean) proves that for each ε > 0 one can choose i and j so that |g(x−uᵢ,y−vⱼ)| < ε for every g in S. First choose f with |f(x,y)| > K−ε. Choose i and then j to retain this strict inequality for |f(uᵢ,vⱼ)|. Rotate the two summands independently. Their moduli sum to at most K, which leaves less than ε for the second term.

[Truncations.converge](lean/LebesgueCyclic.lean) applies the estimate to varying errors gₙ in S. If gₙ(uᵢ,y) tends to zero for each i and gₙ(z,vⱼ) tends to zero for each j and z, then gₙ(x,y) tends to zero. [PairConvergence](lean/PairConvergence.lean) applies this criterion to the lifted operators. [AssociateLimits](lean/AssociateLimits.lean) gives the form needed when a single measurable density is supplied.

## Reading the hypotheses

**Stages.** B and f denote the lifted cut operators and rows on one realization E. A denotes the uncompressed models on a possibly different space. The structure requires Cauchy sequences B and f, agreement of each moment eventually with its cut evaluation, the model series identity, common bounds, sparse powers, entire normalized stages, growing control radii, circle lower bounds and one-step increment estimates. The proof produces T and φ by completeness. The extra moment at N + 1 prevents either factor from vanishing.

**CutTest.** For a pair in §7 choose a sufficiently large starting level n. The payoff a is the scaled margin 2⁻ⁿ μₙ and J is the rearrangement integral. At height k the root is at M = n + k and leaves represent descents to n. Set b(k) equal to the sum of θⱼ over j greater than n + k. The difference b(k) − b(k+1) is exactly the next cost. The third tree entry is the fraction of good leaves. Root cost can be raised to J since the error multipliers are nonnegative. The error includes polynomial and one-sided approximation. Each maximizing polynomial has a factor z. The root inequality must persist for sufficiently late cuts, as follows from telescoping the same polynomial estimates used in §7. Descent.Estimates.test derives the later-cut bound by telescoping, and cut_test_limit passes the inequality through operator norm convergence. The full-dual hypothesis applies on order-continuous spaces via the associate identification in the paper.

**StageSupply.** [Run.supply](lean/Schedule.lean) now constructs this input for each interleaved request. For arbitrary index and size thresholds it supplies a later target region and one stage chart. The size bound reserves room for q logarithms and an additive allowance tending to infinity. The chart gives an analytic injection, a stage logarithm, a disk bound, a target region and the image containment needed for the subsequent corrections. There is no root count in this input. The exponential correction, compact-set uniformity, root count, simplicity and transfer to other realizations are derived.

**Multiplicity.** For L = wI − B, the predicate requires the kernel of Lᵐ to be finite-dimensional with dimension m and to contain the kernel of every power of L. This is the generalized eigenspace definition used by the proofs. The manuscript also relates it to the finite-rank Riesz projection at an isolated pole.

**Prescribed factors.** In common_parameters the spaces D and H carry vectors and rows. Only the four separation witnesses are required. In the notation of §8, x and y are e and e∗, the input rows a and b are g and g∗, and the code's R and c are the paper's A and b. The last inequality for the chosen h and v is the expansion of g∗(Av) ≠ 0. In align_pair the same four scalar inequalities and equality of the pairings suffice for every complex normed space on which the rows are continuous. The output specifies the action on every vector. The proof does not assume completeness, a nonzero common pairing or a choice of bases.

## The simultaneous half-line theorem

The main declaration is `TQ.Bands.Krylov.Block.Budget.Cells.rearrangement_theorem` in [RearrangementTheorem](lean/RearrangementTheorem.lean). Its two nonzero factors e and g are elements of mathlib’s L¹ on the Lebesgue half-line with proofs of membership in L∞. Changing either on a null set leaves the input class unchanged. The remaining data are the admissible multiplicities μ, an integer K, the moments c₁ through cₖ, shrinking open targets with counts, and a family of gauges. The function m used in the conclusion sets m₀ = ∫ eg and has mᵢ = cᵢ for i > 0. The conclusion also states the moment equations separately for 1 ≤ i ≤ K. The [representative version](lean/HalfLinePencils.lean) and [core version](lean/ScaleTheorem.lean) are available for the other input conventions.

For those inputs Lean produces one pair S of L¹ operators. The two actions and their common simple eigenvalues are fixed before X is quantified. Here is how to read the conclusion.

| Declaration | What it establishes |
|---|---|
| [Simultaneous](lean/SimultaneousPencil.lean) | The constructed pair, its common scalar prescription and all moment coefficients |
| [Endpoints](lean/EndpointPencils.lean) | Norm tails on L¹, weak-star tails on its dual and the perturbation data at both endpoints |
| [OnScale](lean/ScaleAction.lean) | The integral functional, tails in both orientations, norm cyclicity for order-continuous norms, spectral conclusions and inclusion of all common simple roots |
| [PencilData](lean/PencilTransfer.lean) | Quasinilpotence, zero in every coupled spectrum, exact spectrum at coupling one, the generalized eigenspace dimensions, geometric simplicity, moments and local counts |
| [rootsAt and root_counts](lean/CommonRoots.lean) | Simple scalar level points and common subsequences for the disk requests |
| [shared_indices and OnScale.cuts](lean/ScaleTheorem.lean) | A single sequence of points for the cuts, inclusion in both directions, closedness, hyperinvariance and witnesses to dimension and codimension |
| [common_membership](lean/HalfLinePencils.lean) | The cuts agree on functions belonging to two spaces |

### What is assumed about a space

[FullySymmetric](lean/SymmetricSpaces.lean) gives measurable representatives of elements of a complex normed space. They respect addition and scalar multiplication almost everywhere and determine the elements uniquely. The space contains the bounded integrable functions and lies in the sum L¹ + L∞. Its submajorization axiom says that if x belongs to the space and the integral of f* over (0,t) is at most the corresponding integral of x* for every t > 0, then f belongs to the space with norm at most ‖x‖. Here f is any measurable member of the sum. The theorem assumes completeness and nontriviality. The weak and norm orbit conclusions are proved for the resulting actions on the same space.

The measure is Lebesgue measure restricted to [0,∞). The point zero is null. [InfinityDual](lean/InfinityDual.lean) constructs an isometric linear equivalence from mathlib’s L∞ to the continuous dual of L¹ with the bilinear integral convention. To prove surjectivity, [WeightedHilbert](lean/WeightedHilbert.lean) takes w in L² nonzero almost everywhere and applies Riesz representation to v ↦ φ(wv). If h represents this functional, [HilbertBound](lean/HilbertBound.lean) tests on the part of h where |h| > ‖φ‖ |w|. This proves that the quotient of the conjugate of h by w has essential bound ‖φ‖. [WeightedDensity](lean/WeightedDensity.lean) approximates arbitrary L¹ inputs by products wv. [LebesgueGraph](lean/LebesgueGraph.lean) identifies the common graph with equality almost everywhere.

### Why the two definitions of full symmetry agree

[DistributionLevels](lean/DistributionLevels.lean) defines the distribution d(s) as the measure of {u | s < |f(u)|}. For t > 0 the rearrangement f*(t) is the infimum of the nonnegative s with d(s) ≤ t. [RearrangedModulus](lean/RearrangedModulus.lean) proves s < f*(t) exactly when t < d(s). This handles flat levels and also allows d(s) = ∞.

For c ≥ 0, [ExcessIntegral](lean/ExcessIntegral.lean) applies the layer-cake formula to the positive parts of f* − c and |f| − c. On (0,t) the first distribution at height r > 0 is min(t,d(c+r)). At c = f*(t) it equals d(c+r). [AreaBounds](lean/AreaBounds.lean) proves that the integral of f* up to t is at most ‖a‖₁ + t ‖b‖∞ for every decomposition f = a + b. [Clipping](lean/Clipping.lean) caps the modulus of b at f*(t) while preserving its phase. [OptimalDecomposition](lean/OptimalDecomposition.lean) proves attainment and the infimum formula. [FunctionalIdentity](lean/FunctionalIdentity.lean) verifies finiteness, identifies the ordinary real integral and gives the equivalence with the decomposition inequality `KBelow`.

[FullSymmetry](lean/FullSymmetry.lean) builds the [Exact](lean/ExactSpaces.lean) and [Functions](lean/LebesgueModel.lean) data from the submajorization axiom. It also proves the converse. The theorem uses these conversions internally. [OneModel](lean/OneModel.lean) and [InfinityModel](lean/InfinityModel.lean) instantiate the definition on both concrete endpoints. [EndpointIdentities](lean/EndpointIdentities.lean) checks the lifted actions, their transpose identity and agreement on the intersection.

[AssociateNorm](lean/AssociateNorm.lean) proves `associate_iff`. For C ≥ 0 a measurable y has integrable products and ∫ |xy| ≤ C ‖x‖ for every x exactly when it represents a continuous integral functional of norm at most C. The estimate in the reverse direction uses [multiplication by a measurable phase](lean/PhaseAction.lean). Thus the topology in `OnScale.weak` uses all the tests from the paper's integral associate, including unbounded densities. The main theorem needs no second space as input. [HalfLineTheorem](lean/HalfLineTheorem.lean) also gives both adjoint identities for any specified [integral pair](lean/IntegralPair.lean) in these coordinates.

### How the construction meets the space axioms

1. **Two limits.** [JointDescent](lean/JointDescent.lean) and [ReverseGain](lean/ReverseGain.lean) handle the retained samples in the two orders. [BothLimits](lean/BothLimits.lean) gives separation for the two L¹ limits. [EndpointGraph](lean/EndpointGraph.lean) proves compatibility on the intersection. [CommonAlignment](lean/CommonAlignment.lean) and [PairedConstruction](lean/PairedConstruction.lean) put the two prescribed factors in place using a common change of variables.
2. **One action on overlaps.** [EndpointActions](lean/EndpointActions.lean) defines the action on a sum vector by testing against the transposed core map. This gives the direct L¹ action and precomposition on its dual. [ExactSpaces](lean/ExactSpaces.lean) constructs the bounded lift from the endpoint estimate. [LiftAlgebra](lean/LiftAlgebra.lean) handles products, powers, differences and polynomials. [CommonActions](lean/CommonActions.lean) gives almost-everywhere agreement of the lifted maps and their resolvents.
3. **Weak density.** [HighValues](lean/HighValues.lean) bounds the size of a high level set for each density. [AssociateSum](lean/AssociateSum.lean) splits the density into integrable and bounded parts. The [truncations](lean/AssociateCuts.lean) and [disjoint pasting estimate](lean/Pasting.lean) give [convergence](lean/AssociateLimits.lean) on arbitrary integral tests. [IntegralSampling](lean/IntegralSampling.lean) gives a positive margin in both orientations. [IntegralSeparation](lean/IntegralSeparation.lean) controls the averaging error, passes to the limit and removes one power of the variable. [IntegralOrbits](lean/IntegralOrbits.lean) transports the test through the similarity. [IntegralAssociate](lean/IntegralAssociate.lean) applies it to the entire integral associate.
4. **Norm density.** [LebesgueOrder](lean/LebesgueOrder.lean) starts with decreasing moduli tending almost everywhere to zero. It derives the needed norm estimates for small supports. [DualWitness](lean/DualWitness.lean) and [OrderContinuity](lean/OrderContinuity.lean) enable testing against every continuous functional. [NormOrbits](lean/NormOrbits.lean) concludes norm density of every tail and absence of nontrivial closed invariant subspaces in both orientations.
5. **Uniform choices.** A shared determinant determines the sets `rootsAt G s` by G(1/w) = (s−1)/s and G′(1/w) ≠ 0, with w and s nonzero. The cluster and gauge statements are proved for these sets before passage to X. The same points in each disk therefore work on every space, for every coupling in the specified compact set once the index is large enough. The cuts use the same scalar sequence on every space.

The earlier [Reduction](lean/Reduction.lean) gives a conditional implication from abstract models. The final proof constructs the compatible actions and proves separation directly. Its hypotheses contain no `Reduction.Models` or stage-supply assumption.

## How the finite estimates fit together

For the two distinguished blocks, let L and R denote their projections and let a be the repeated old compression. [Splitting.ideal](lean/Splitting.lean) substitutes (R − L)a for the scaled power of the new operator. The two terms isolate L and R because the projections commute with a, are idempotent and annihilate each other. [Splitting.split](lean/Splitting.lean) bounds the error for the actual scaled power. [Endpoint.split](lean/Endpoint.lean) bounds its effect on the paired values when the row and column sums obey the endpoint estimates. The norm on matrices used in the application must be chosen to control both sums.

[Descent.scaled_slots](lean/Descent.lean) gives the cost inequality for two retained children. [Descent.Estimates.test](lean/Descent.lean) converts local inequalities and bounds on the normalized losses to the later-cut inequalities used by [Reduction.DualCuts](lean/Reduction.lean). The simultaneous construction uses [SlotMatching](lean/SlotMatching.lean), [SplitPair](lean/SplitPair.lean) and [JointDescent](lean/JointDescent.lean) for the actual cuts.

The verification note on page 25 summarizes the 236-module companion. [scheduled](lean/OrbitSchedule.lean) gives the orbit-coordinate result. [physical_run](lean/PhysicalRun.lean) gives the iteration in sequence coordinates. [Link.separate](lean/SeparationStep.lean) supplies the finite tests at each step. The L¹ proof uses the transposed matrix estimates above. [SimultaneousPencil](lean/SimultaneousPencil.lean) applies the two orientations on an integral pair. [ScaleTheorem](lean/ScaleTheorem.lean) uses the associate constructed from the single given space.

## Audit procedure

KernelAudit.lean inspects the public, server and private module data. It rejects local axioms, unsafe or partial declarations, missing external dependencies and imported axioms outside propext, Classical.choice and Quot.sound. It replays the local declarations with the Lean kernel in an environment containing their external imports and checks for their presence afterward. This is a replay using the same kernel and imported mathematics. Source digests and the PDF checks are recorded alongside the log.
