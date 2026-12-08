# Lean development: simultaneous operators on Lebesgue spaces

This project accompanies the positive interval and signed half-line constructions in the unified manuscript. It uses Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The public positive theorem covers all exponents from 1 through infinity over both scalar fields; the half-line theorem covers finite exponents.

For release reproduction, from the repository root run `python3 scripts/replay_lean.py lp`. The driver checks the compiler and dependency pins, builds the library, runs `PrintAxioms.lean`, and rejects any reported axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The current and archived evidence are distinguished in the root `verification` directory. The historical `VERIFICATION.txt` below is an imported build record, not a fresh-run receipt.

| Module | Result |
|---|---|
| `Multipliers` | One step of coefficient clearing preserves the earlier coefficients and cancels the requested one. |
| `RealBlocks` | Companion characteristic polynomial, conjugate factor identity, lower-block characteristic factorization, homogenization in the nilpotent coefficient ring, and the implication of Cayley–Hamilton. |
| `Seams` | Advancing by one full block length crosses a single weighted connection. |
| `Reach` | First nonzero convolution coefficient, simultaneous stationary indices, and the lower bound with a distinguished summand. |
| `Fibers` | The finite path mass estimate and the scalar dual bounds for finite \(q>1\) and \(q=\infty\). |
| `Limit` | Polynomial evaluation under small perturbations, positivity from a limit witness, Hahn–Banach, and density of each nonzero polynomial orbit. |
| `Decay` | Convergence and norm error for a geometric sequence of perturbations, and spectral radius zero from nilpotent approximants with fast tails. |
| `Dyadic` | Measurability, volume, disjointness, and bisection of the concrete dyadic cells. |
| `Statement`, `Assembler`, `MainBridge` | The concrete existence statements and the construction of the limit and its certificate from estimates on the stages. |
| `SmallFactors`, `RootPairs`, `MultiplierProduct` | Iterated cancellation, root bounds, conjugate pairing with multiplicity, and the full multiplier product congruence. |
| `TriangularBasis`, `GridShape`, `Sewing` | Basis from the first subdiagonal of the block matrix and a small cyclic perturbation with the prescribed power. |
| `SlotOperators`, `Wiring`, `Split`, `Propagation` | Norm-preserving repetitions, the multiplier block assembled from its diagonals, the contractive polynomial that approximates both endpoint actions, and error accumulation over the binary tree. |
| `StepSpace`, `DyadicStages`, `ChartRange`, `DyadicDense`, `DenseApprox` | The isometric coordinates of the actual half-line stages, exact refinement, density for every finite exponent, and contractive approximation in the sense \(\|v_n(x)\|\le\|x\|\). |
| `Ambient` | Iteration of norm-preserving successor amplifications and extension to the ambient operator algebra. |
| `Truncated`, `OrderedBlocks`, `OrderedRows`, `MatrixAction`, `Banded`, `MultiplierBlock` | The ordered real companion matrix, its split characteristic factors and nilpotence, and its action with the required endpoint identities and norm bound. |
| `CyclicBasis`, `CyclicReach`, `UniformReach`, `FiniteCoupling` | The cyclic nilpotent successor and its uniform positive margin on the finite endpoint tests. The algebraic reach argument follows the pinned source cited below. |
| `CoefficientBudget`, `FiniteSplit` | A bound depending only on the old block for choosing polynomials and approximating both independent endpoint actions by a contractive polynomial. |
| `DyadicLayout`, `DyadicWiring`, `AmbientTails` | Refined coordinate order, exact intertwining of repetition with inclusion, and norm-preserving ambient representation. |
| `TowerBlock`, `TowerSchedule`, `TowerSplitting`, `DyadicTower` | The concrete stages, perturbations, accumulated splitting bounds, and the quasinilpotent norm limit. |
| `ScalarFiber`, `SlotFibers`, `BinaryObservers`, `BottomObservers`, `TowerObservers`, `TowerSelection` | Primal reweighting for the dual tests, path moment identities, and uniform positive pairing on a mass of at least one half. |
| `HalfLineResult`, `UnitTransfer` | Unconditional existence for each finite exponent on the half-line and on the unit interval, with real and complex scalars. |
| `CommonMatrix`, `CommonSuccessor`, `CommonBudget`, `CommonStageReach` | A single real successor with uniform norm bounds, polynomial coefficient budgets, and endpoint separation margins. |
| `CommonSchedule`, `CommonTower`, `CommonLimits` | One sequence of real matrices for all finite exponents and both fields, agreement on intersections, and restriction of the complex family to the real family. |

The theorem `KomorebiLp.all_finite_lp` proves the individual result on Lebesgue \(L^p(0,1)\) for every \(1\le p<\infty\) over both fields. In the half-line model, `CommonLimits.operator_spec` proves the same properties for the norm limits of a common real matrix sequence. Theorems `CommonLimits.agrees` and `CommonLimits.restricts_real` prove compatibility of those limits across exponents and scalar fields. See [CONTINUATION.md](CONTINUATION.md) for the proof dependencies and [CORPUS_BRIDGE.md](CORPUS_BRIDGE.md) for the Komorebi source cross-check.

`KomorebiLp.PositiveTheorem.positive_simultaneous_lp` formalizes the [positive unit-interval extension](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex). It gives compatible positive quasinilpotent contractions on real and complex Lebesgue \(L^p[0,1]\) for \(1\le p\le\infty\). At every finite exponent each nonzero polynomial orbit is norm dense. At infinity the operator is weak-* continuous and each nonzero polynomial orbit is weak-* dense for the integral pairing with \(L^1\).

| Module | Checked result |
|---|---|
| `WeightedSuccessor`, `PositiveMatrixTower`, `PositivePathSplit` | Positive weighted successors, a common finite matrix sequence, and finite-depth polynomial splitting with the sum of the step errors. |
| `PositiveCells`, `PositiveAffineNorm` | Affine change of variables, exact repetition on the two halves, the actual contractive cell actions, and agreement between exponents. |
| `PositiveLebesgueTower` | A compatible positive quasinilpotent contraction on complex Lebesgue \(L^p[0,1]\) for \(1\le p\le\infty\). |
| `PositivePreadjoint`, `PositiveAffinePairing`, `PositiveWeakLimit` | Actual affine stage preadjoints and weak-* continuity of the common norm limit on complex \(L^\infty[0,1]\). |
| `PositiveReach`, `PositiveSchedule`, `PositivePolynomialLimit` | Weighted separation margins, adaptive tolerances, and polynomial evaluation at the norm limit with controlled error. |
| `PositiveStepFunctions`, `PositiveProjection`, `PositiveStepPairing` | Contractive cell averages, strong convergence at finite exponents, and the relation between matrix pairings and integrals. |
| `PositivePathPairing`, `PositiveSeparation`, `PositiveOrbit` | The weighted estimate on good paths and weak-* density at the complex endpoint. |
| `FiniteLpFunctional`, `PositiveFiniteOrbit` | Integrable densities for the restrictions of continuous functionals to step functions, and norm cyclicity at every finite complex exponent. |
| `PositiveRealLimit`, `PositiveTheorem` | The real restriction, real polynomial witnesses, real weak-* continuity, and the combined theorem. |

The finite companion and cell-partition sources under `KomorebiLp/PositiveCompanion` are adapted from [Tradacete's Lean project at b11b1de](https://github.com/pedrotradacete/InvariantSubspacePositiveOperators/tree/b11b1dedded21cfb798c612180bd9423eb8c4a70). The continuous sampling argument in `PositiveProjection.render_dense` follows the density proof in its `Levels.lean`. The [Apache-2.0 license](KomorebiLp/PositiveCompanion/LICENSE) is retained with the port.

## Replay

With elan, Git, and network access, run these commands from the directory containing `lakefile.toml`.

```text
lake exe cache get
lake build
lake env lean PrintAxioms.lean
```

`PrintAxioms.lean` exposes the proof dependencies of the central declarations. The package uses the same Lean and Mathlib versions as the pinned Anthropic development. `CyclicReach` uses its Bézout argument for finite reachability, expressed here using a cyclic basis over an arbitrary `RCLike` field. The project imports Mathlib directly. [Pinned Anthropic development](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces)
