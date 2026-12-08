# Historical continuation notes

These notes are preserved from the input handover. For the current package and replay status, use the repository README and `verification/current`.

# Lean proof of the simultaneous real and complex Lp theorem

`KomorebiLp.all_finite_lp` proves `KomorebiLp.AllFiniteLpConclusion`. For each \(1\le p<\infty\), over either scalar field, it gives a contraction on Lebesgue \(L^p(0,1)\) with spectral radius zero and no proper nonzero closed invariant subspace.

The same real matrix sequence now supplies the approximants on every real and complex \(L^p(0,\infty)\) with \(1\le p<\infty\). `CommonLimits.operator_spec` proves norm convergence to the stated kind of operator, `op_render` verifies the matrix action on cell values, `agrees` proves equality almost everywhere on intersections, and `restricts_real` proves that the complex limit restricts to the real limit.

This release continues `Komorebi_Lp_Lean_Verified.zip`, SHA-256 `5104f9e8b5f078f759ce9dc3bea0790d00593fc6656484326f64d249e0a16b9f`.

## Positive unit-interval extension

[`PositiveTheorem.positive_simultaneous_lp`](KomorebiLp/PositiveTheorem.lean) formalizes [the written extension](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex). The checked family is positive, contractive, quasinilpotent, and compatible for \(1\le p\le\infty\) on the unit interval over both scalar fields. Every nonzero polynomial orbit is norm dense at finite exponents and weak-* dense at infinity. The endpoint operators are weak-* continuous for the integral pairings with \(L^1\).

`PositiveSchedule` uses the weighted finite reach margins and coefficient bounds to choose perturbations. `PositiveProjection` proves strong convergence of the cell averages for finite \(p\). `PositiveOrbit` uses \(L^1\) approximation of the testing vector at infinity. At finite exponents, `FiniteLpFunctional` uses Radon–Nikodym densities only on bounded step-function tests. `PositiveFiniteOrbit` uses the original functional's operator norm to pass from these tests to the limit. `PositiveRealLimit` obtains real polynomial witnesses by taking real parts of the complex coefficients.

See [VERIFICATION.txt](VERIFICATION.txt) for the build and axiom audit of the combined Lebesgue theorem. The complex counting-measure \(\ell^p\) theorem for \(1\le p<\infty\) is checked separately on Lean 4.37.0-rc2. [Signed weighted certificate](../lean-atomic/KomorebiAtomicSignedCertificate.lean)

## Closing the concrete proof

1. `DyadicWiring.include_eq` copies a normalized coordinate into the first and last slots with factor \(2^{-1/p}\). `repeatStage_compat` gives exact intertwining for the repeated operator. `AmbientTails.embedding_step` extends the equality between successive representations to the whole half-line space.
2. `TowerSchedule` uses the earlier finite margins, the splitting coefficient bounds and the fast power bounds to choose successive tolerances. `DyadicTower.exists_norm_limit` constructs the quasinilpotent norm limit. [CORPUS_BRIDGE.md](CORPUS_BRIDGE.md) relates these steps to the refinement identities and summable movement estimates in the Komorebi corpus.
3. `ScalarFiber.dual_bad_mass_of_weights` bounds the mass of the bad dual pairings using primal norms for every finite exponent. `TowerSelection.reach_at_depth` proves that the four costs have means at most \(1/8\), applies the finite Reach lemma on at least half the paths, and invokes the endpoint splitting estimate. `HalfLineResult.pairing` then obtains the witnesses in every sufficiently late stage, yielding the unconditional theorem on the half-line.
4. `UnitTransfer.equiv` proves the surjective weighted linear isometry from the interval to the half-line using the Jacobian of \(s\mapsto s/(1+s)\). Conjugation preserves the operator norm, spectrum and invariant-subspace conclusion.

## Simultaneous construction

`CommonMultiplier.ordered_action` identifies the ordered companion-list action with evaluation of a single real matrix. `CommonSuccessor.exists_step` determines the next dimension \(D\) before choosing the real seam error bound \(\tau/D^2\). The entrywise comparison then bounds the seam perturbation by \(\tau\) in every geometry. `CommonBudget.exists_common` and `CommonStageReach.uniform_margin` give one polynomial coefficient budget and one positive Reach margin for the two fields and all finite exponents.

`CommonSchedule.states` uses these simultaneous bounds at every step. `CommonTower.stages_eq` identifies the stages in the existing tower proof with that shared schedule. `JointDensity.joint_render` produces one dyadic approximation in both norms on any intersection. `CompatibleLimits.operator_limit_ae_eq` passes agreement of the finite outputs to the norm limits using uniqueness of convergence in measure.

## Finite construction and previous checkpoints

The finite step of the written construction is now assembled for each fixed finite exponent and either scalar field.

- `OrderedBlocks.exists_ordered_multipliers` orders the small real and conjugate-pair blocks, keeps the two marked endpoints and pads the list to the required dimension. `charpoly_map_roots` proves the product of characteristic factors. `nilpotent_truncated` proves the required power vanishes over the real truncated ring. `MultiplierBlock.exists_multiplier` evaluates this matrix at the old nilpotent operator and verifies its rows, endpoint actions, commutation and norm error on the actual \(\ell^p\) slots.
- `FiniteCoupling.exists_coupled_successor` constructs a contractive cyclic nilpotent successor and returns its cyclic basis and uniform finite endpoint separation margin. The endpoint power identities feed the Bézout reach argument in `CyclicReach.reach_kernel`. `UniformReach.endpoint_margin` converts the resulting qualitative separation into a positive margin for bounded inputs and functionals whose endpoint norms are bounded below.
- `CoefficientBudget.exists_coefficient_budget` proves a uniform bound on the chosen polynomial coefficients for a fixed old block. `square_cost` bounds the cost of \(X^2q\) used by `Assembler` by twice the splitting budget for \(q\). `FiniteSplit.exists_split_budget` uses the finite coefficient bound to realize independent endpoint actions up to the \(32L\tau\) error, including the one-dimensional starting block. `FiniteSplit.norm_endpoints_sub_le` controls repeated splitting by the maximum of the two child errors.

The previous checkpoint established the following interfaces used by the construction.

1. `MultiplierProduct.exists_multipliers` clears every coefficient below the old nilpotence order using small complex multipliers that occur with their conjugates, with the two marked real endpoints. `GridShape.grid_basis` proves cyclic grid generation from the first subdiagonal and an old cyclic basis. `Sewing.exists_small_cyclic_seam_of_commuting` constructs \(S\) from a grid generated by commuting nilpotent operators \(X,Y\). It proves arbitrary closeness to \(X\), the identity \(S^d=\varepsilon Y\), nilpotence, and cyclicity.
2. `Wiring.assembled` builds the operator over finite \(\ell^p\) slots from its entry data. `Wiring` proves its rows below the diagonal, action on the first and last slots, commutation with the repeated old block, and the \(3\delta\) bound from the entry bounds. `RealBlocks.pow_eq_zero_of_mapped_multiplier_product` transfers nilpotence back from the factored characteristic polynomial over a larger coefficient ring. `Split.split_polynomial` constructs a contraction in the square ideal of \(S\) and proves the \(32L\delta\) bound for approximating two endpoint actions from the local norm and polynomial identities. `Propagation.split_tree` sums the local errors at arbitrary depth.
3. `DyadicStages.dyadicEquiv` identifies the actual finite half-line stage with its normalized finite \(\ell^p\) coordinates. `dyadicChart_refine_single` and `normalization_ratio` prove the two child coordinates and their common factor \(2^{-1/p}\). `DyadicDense.dense_growing_stages` proves density for finite \(p\), including \(p=1\). `DenseApprox.stage_approximation` gives vectors in the stages converging in norm and bounded by the input norm. `DenseApprox.norming_vector_in_stage` finds a finite-stage vector that almost norms a given unit functional. `Ambient.Representation.ofStep` produces coherent representations from successive norm-preserving algebra maps, and `ambientAlg` extends them over a dense union.
4. `Assembler.StageEstimates.exists_certificate` constructs the operator and its `TowerCertificate` from finite-stage estimates. The conclusion about every nonzero polynomial orbit then follows from the pairing argument and Hahn–Banach. The spectral-radius bound uses the fast tails of the nilpotent approximants.

## Reproduction

Build with Lean 4.34.1 and the Mathlib revision in `lake-manifest.json`. Run `lake build` and `lake env lean PrintAxioms.lean` and compare with `VERIFICATION.txt`. The exact finite checker exercises the real matrices at old dimensions three and four and is independent of the Lean dependency chain.
