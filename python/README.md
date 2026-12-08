# Exact finite verification companion

This companion reconstructs finite objects from the manuscript definitions and
checks their identities with exact arithmetic. It uses Python's standard library
only. **The computations do not prove the infinite-dimensional existence or
cyclicity theorems.** Their purpose is to make the finite algebra, indexing,
normalizations, error budgets, and earlier obstruction examples reproducible.

The recorded run completed all **eight check groups** and **eight arithmetic
benchmarks**, with no failures. The run used Python 3.12.16 and took approximately
3.7 seconds on the recorded Linux host. See
[results.json](results/finite-002/results.json),
[stdout.txt](results/finite-002/stdout.txt),
[stderr.txt](results/finite-002/stderr.txt), and
[manifest.json](results/finite-002/manifest.json).

## Run it

From the release directory:

```bash
mkdir -p python/results/local
python3 python/verify.py --unit-tests --output python/results/local/results.json
```

Python 3.10 or later is sufficient; there are no packages to install. Use a new
output directory if you want to retain a previous local result. The program
returns a nonzero exit status if a check fails and writes the failure to its JSON
report. It also reports source hashes before and after execution. Assertions use
an explicit checking function and remain enabled under `python -O`.

To run only the small arithmetic benchmarks:

```bash
python3 -m unittest discover -s python -p test_exact.py -v
```

To check that the delivered code and logs still match the recorded run:

```bash
python3 python/check_provenance.py
```

The last command checks file hashes. It does not rerun the mathematics.

## What is checked

| Check group | Exact finite domain | Assertion checked |
|---|---|---|
| Weighted matrix endpoints | All 81 matrices in `{-1,0,1}^{2×2}`; 3 positive weight vectors; 25 vectors in `{-2,-1,0,1,2}²`; `p = 1,2,3,4,6` | 30,375 weighted row/column inequalities, together with attainment of the two endpoint norm formulas. |
| Atomic coordinate charts | Old dimension 2; middle dimensions 1, 3, 7; 9 vectors; `p = 1,2,3,4` | 108 embedding-isometry cases; actual-coordinate reference identity; zero-constant polynomial identity and a negative test with a nonzero constant. |
| Finite group weights | Rational groups `N = 0,…,64`; square-root endpoint groups `N = 0,…,16` | 82 groups: product formulas, total mass, normalized weights, and the displayed finite bounds. |
| Disjoint readings | Group starts at `N = 0`; binary depths 1 through 6; 5 deterministic patterns; `p = 1,2,3,4` | 120 instances of the recursive reading inequality, with nonzero middle contributions included. |
| Polynomial perturbation budgets | 3 contraction pairs, including noncommuting pairs; powers 0 through 12; polynomial degrees 0 through 8; 12 budget stages | 78 listed power, polynomial, and schedule cases; a separate nilpotent-reference consequence. |
| Obstruction examples | 25 cone pairs; 289 sampled commuting matrices; one three-copy grid; 41 finite tail stages | 356 cases illustrating isolated splitting, the next higher-degree ideal, and tails versus a prescribed shrinking margin. |
| Signed successor | Old dimensions 1, 2, 3, 4; `τ = 1/3`; successor dimensions 3, 12, 60, 80 | 4 real rational grids: coefficient cancellation, Jordan chain, exact nilpotence order, range flags, endpoint signs, polynomial lifts, and middle rescaling. |
| Positive companion | Old dimensions 1, 2, 3; `m = max(2,d)`; successor dimensions 4, 7, 13; nonuniform weights | 3 companions: the polynomial identity, geometric inverse, positivity, strict triangularity, cyclicity, guard ordering, order-two reach, and endpoint error budgets. The `d = 3` case includes two independent endpoint-action examples. |

Case counts describe different kinds of finite assertions and should not be
added together as if they were a single population. The exact specimens,
parameters, bounds, and runtime for each group are included in `results.json`.

## Mathematical conventions

Matrices act on column vectors. The induced weighted `ℓ¹` norm is

\[
 C_w(A)=\max_j\frac{\sum_i w_i|A_{ij}|}{w_j},
\]

and the induced supremum norm is
\(R(A)=\max_i\sum_j|A_{ij}|\). The matrix checks evaluate

\[
 \sum_i w_i|(Ax)_i|^p
 \le R(A)^{p-1} C_w(A)\sum_iw_i|x_i|^p.
\]

Integer powers let both sides be compared as fractions, without approximating
an `ℓᵖ` norm. The general-exponent justification is the rowwise Hölder argument
in the manuscript; this finite enumeration does not replace that argument.

For the signed successor, the code constructs the actual grid vectors
\(g_{ij}=X^iY^je_0\). It checks their triangular support and diagonal entries,
computes an exact inverse of the grid matrix, and checks that the successor acts
on that basis as one weighted Jordan chain. Thus the tested objects are ordinary
coordinate matrices, rather than a Jordan matrix assumed to represent them.
Both \(S^{dD}=0\) and \(S^{dD-1}\ne0\) are evaluated directly. The range tests use
the independently verified chain coordinates.

At `d = 3,4`, cancellation uses nine factors `1 + z²/9`. Each conjugate pair is
implemented as a real two-slot block with upper entry `−(1/3) A²` and lower
entry `(1/3) I`. Only the squared imaginary part is needed, so these matrices
have rational entries. The code does not round complex roots. The endpoint
selectors use the opposite signs
\((Y^2-SY)/2\) and \((Y^2+SY)/2\). Their explicit error bounds are obtained by
expanding differences of products. The chosen `τ` is fixed, and the computed
examples do not establish the arbitrary-tolerance quantifier.

For the positive companion, the coupled group is ordered **first by old index,
then by copy number**. The minus copy precedes one guard coordinate; copy zero
of the coupled group is the plus copy. The code reconstructs

\[
 B_\eta^m=Z(B_\eta^{m-1}+\eta^mI),\qquad
 h_\eta(z)=\eta^{-m}z^m\sum_{r=0}^{md-1}(-\eta^{-m}z^{m-1})^r
\]

and evaluates `h_eta(B_eta) = Z`, `h_eta(t) = 0`, and `h_eta(U_eta) = Y`
exactly. It fixes `η` before choosing `κ`, using a degree-weighted coefficient
budget to control `h_eta(U_eta + κF) − Y`. Nonuniform weights are fixed first;
both marked copies receive half the old weights. The guard is tested through
the span of the powers beginning at degree two. Positivity of the successor
does not require its splitting polynomials to have positive coefficients.

The `p = 1` group weights contain square roots. `Radical` stores exact rational
linear combinations of square roots of square-free integers. Equality is
symbolic. Inequalities use enclosing rational intervals computed by integer
square roots at 96 binary digits; there is no floating-point tolerance. An
interval that could not certify the requested inequality would fail the check.

The perturbation suite verifies the noncommutative identity

\[
 A^k-B^k=\sum_{i=0}^{k-1} A^{k-1-i}(A-B)B^i
\]

before checking the norm estimate. Polynomial bounds use
\(\sum_j j|q_j|\). The finite scheduling fixture also includes a rational
geometric bound for its omitted tail; its dimensions are a fixture, not a
construction of the infinite atomic tower.

The tail obstruction is represented by rational masses. If the `ℓ³` and dual
`ℓ^{3/2}` norm powers of a coordinate both equal `w_j`, their restricted norm
product equals the sum of those masses. This checks the finite telescoping
identity without approximating cube roots. The example does not assert actual
cancellation for every polynomial and does not refute the weighted recurrence.

## Coverage and limitations

The original atomic proof and signed-successor note were reviewed directly.
The finite checks were written from their definitions. The positive companion
suite follows the main manuscript's lemma labelled `lem:step`.

All matrices and sampled vectors are real. The companion does not enumerate
complex inputs, all real exponents, arbitrary dimensions, or arbitrary positive
tolerances. The small-dimensional starts `d = 1,2`, the zero order-two ideal,
and nonzero middle blocks are included deliberately.

The companion does not implement finite Lipschitz interpolation, compute a
uniform compactness margin, generate the full sequence of fields, construct the
limiting infinite operator, or prove dense orbits. It does not run Lean or
authenticate external theorem statements. Those obligations belong to the
written proofs and the separately supplied formal replay.

The arithmetic benchmarks include a pivot-swapping inverse, a singular matrix,
noncommuting products, a hand-computable nilpotent polynomial, the orientation
of the weighted column norm, and exact radicals. These provide useful checks
against representation mistakes. The implementation and its tests were
self-reviewed; no independent computer-algebra implementation is claimed.

## Files and provenance

- `exact.py`: small rational matrix and exact-radical implementation.
- `checks.py`: all eight finite suites with explicit domains and assertions.
- `test_exact.py`: eight hand-computable arithmetic benchmarks.
- `verify.py`: command-line runner, result writer, and before/after source hashes.
- `contract.json`: assertion, input populations, bounds, and exclusions.
- `check_provenance.py`: portable hash check for the recorded run.
- `results/finite-002/`: final run, stdout/stderr, and version-2 provenance record.

The recorded run used the bounded computation-audit runner with a 240-second
wall-clock limit, 210-second CPU limit, 1 GiB address-space limit, one CPU core,
one thread, and a 1 MiB output cap. It completed within these limits. The
manifest records `run.status = "completed"`, unchanged source hashes, exit
status zero, and hashes of its result and logs. The computation-audit validator
also accepted it against the delivered source files.

No Git revision is available for this extracted release; the manifest reports
that explicitly and uses SHA-256 input hashes. This is an observed run of the
delivered Python sources, not evidence that an upstream historical build ran.
