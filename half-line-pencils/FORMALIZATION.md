# What the kernel checked

The highest-level result is [TQ.stage_prescription](lean/Assembly.lean). It starts with a sequence of lifted cuts, integral rows, uncompressed model operators and finite-stage separation estimates. It constructs the limiting operator and functional, identifies the spectrum with algebraic multiplicities, and proves norm cyclicity for each tail. The hypotheses still have to be realized by the construction in the paper.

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

## Reading the hypotheses

**Stages.** B and f denote the lifted cut operators and rows on one realization E. A denotes the uncompressed models on a possibly different space. The structure requires Cauchy sequences B and f, agreement of each moment eventually with its cut evaluation, the model series identity, common bounds, sparse powers, entire normalized stages, growing control radii, circle lower bounds and one-step increment estimates. The proof produces T and φ by completeness. The extra moment at N + 1 prevents either factor from vanishing.

**CutTest.** For a pair in §7 choose a sufficiently large starting level n. The payoff a is the scaled margin 2⁻ⁿ μₙ and J is the rearrangement integral. At height k the root is at M = n + k and leaves represent descents to n. Set b(k) equal to the sum of θⱼ over j greater than n + k. The difference b(k) − b(k+1) is exactly the next cost. The third tree entry is the fraction of good leaves. Root cost can be raised to J since the error multipliers are nonnegative. The error includes polynomial and one-sided approximation. Each maximizing polynomial has a factor z. The root inequality must persist for sufficiently late cuts, as follows from telescoping the same polynomial estimates used in §7. The Lean proof passes the inequality through operator norm convergence. The full-dual hypothesis applies on order-continuous spaces via the associate identification in the paper.

**StageSupply.** For arbitrary index and size thresholds it supplies a later target region and one stage chart. The size bound reserves room for q logarithms and an additive allowance tending to infinity. The chart gives an analytic injection, a stage logarithm, a disk bound, a target region and the image containment needed for the subsequent corrections. There is no root count in this input. The exponential correction, compact-set uniformity, root count, simplicity and transfer to other realizations are derived.

**Multiplicity.** For L = wI − B, the predicate requires the kernel of Lᵐ to be finite-dimensional with dimension m and to contain the kernel of every power of L. This is the generalized eigenspace definition used by the proofs. The manuscript also relates it to the finite-rank Riesz projection at an isolated pole.

**Prescribed factors.** In common_parameters the spaces D and H carry vectors and rows. Only the four separation witnesses are required. In the notation of §8, x and y are e and e∗, the input rows a and b are g and g∗, and the code's R and c are the paper's A and b. The last inequality for the chosen h and v is the expansion of g∗(Av) ≠ 0. In align_pair the same four scalar inequalities and equality of the pairings suffice for every complex normed space on which the rows are continuous. The output specifies the action on every vector. The proof does not assume completeness, a nonzero common pairing or a choice of bases.

## Remaining formal obligations

1. Derive the rearrangement and duality estimates, the shift lemma and the full extension of §4. These include the finite coupling, coefficient estimates and compact separation.
2. Build the common half-line lifts and instantiate Stages, CutTest and the transposed tests. Represent integral-duality density on the non-order-continuous endpoints.
3. Construct the input zero factor, initial Taylor prescription and the analytic injections of Lemma 5.1. Derive StageSupply for the interleaved requests and formalize the sector and gauge deduction.
4. Instantiate the similarity formulas using the integral pairing on the common core. Transfer the limiting conclusions through conjugation, including the transpose statement, and combine the realizations in one existential statement over the function-space scale.

The existence theorem in the paper is therefore still subject to its written construction. No declaration in Lean asserts that all these inputs exist without hypotheses.

## Audit procedure

KernelAudit.lean inspects the public, server and private module data. It rejects local axioms, unsafe or partial declarations, missing external dependencies and imported axioms outside propext, Classical.choice and Quot.sound. It replays the local declarations with the Lean kernel in an environment containing their external imports and checks for their presence afterward. This is a replay using the same kernel and imported mathematics. Source digests and the PDF checks are recorded alongside the log.
