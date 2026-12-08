# Theorem map and evidence boundaries

Author: Komorebi P. · Unified manuscript edition 1.1.0 · December 7, 2026.

All written arguments are in the
[complete manuscript](../manuscript/Komorebi_Invariant_Subspaces_Complete.pdf)
([LaTeX source](../manuscript/Komorebi_Invariant_Subspaces_Complete.tex)).
A polynomial orbit uses coefficients in the scalar field of its space.
“Every nonzero vector is cyclic” refers to norm density at finite exponents
and on $c_0$, and to weak-star density at the bounded endpoints.

## Positive simultaneous interval theorem

**Statement.** One positive real operator on $L^1(0,1)$, with its restrictions
and complexification, gives compatible quasinilpotent contractions on every
$L^p(0,1)$ for $1\le p\le\infty$. Every nonzero polynomial orbit is norm dense
for finite $p$. At infinity the operator is weak-star continuous and every
nonzero polynomial orbit is weak-star dense for the $L^1$ pairing.

**Written location.** The positive interval theorem
(`thm:main`) in Section 1, proved in Sections 2–4.

**Formal statement.** `KomorebiLp.PositiveTheorem.positive_simultaneous_lp` in
[PositiveTheorem.lean](../lean-lp/KomorebiLp/PositiveTheorem.lean). Its
`Conclusion` structure states the quantified norm, positivity, spectrum,
compatibility, scalar-restriction, and density properties. Its output is
`Nonempty Conclusion` with no supplied stage-certificate hypothesis.

**Construction.** Weighted positive finite successors and a common matrix
schedule give affine cell actions and compatible operator-norm limits.
Finite separation on binary descendants gives dense polynomial orbits.
The bounded endpoint also uses the limit of the weighted preadjoints.

## Simultaneous signed half-line theorem

**Statement.** Compatible quasinilpotent contractions on real and complex
$L^p(0,\infty)$ for every finite $p\ge1$, all with norm-dense polynomial orbits
from every nonzero vector. Positivity is not asserted for this family.

**Written location.** Section 5, including its labeled half-line theorem
(`thm:halfline`), signed finite grid, separation, common tower, limiting
argument, and change of variables. The transport to the unit interval is
exponent dependent; simultaneity is asserted on the common half-line model.

**Formal statements.** `KomorebiLp.CommonLimits.operator_spec`, `.agrees`,
and `.restricts_real` in
[CommonLimits.lean](../lean-lp/KomorebiLp/CommonLimits.lean).
Section 8.2 explains the formal route, including its primal reweighting
argument at the $L^1$ endpoint.

## Atomic sequence spaces

These constructions choose an operator separately for each space and field.
Section 6 states the sequence-space theorem (`thm:atomic`) and gives the
complete finite input and weighted recurrence. Section 7 provides realification,
the alternative null-sequence input, and the full transpose argument.

| Space | Formal declaration in namespace `KomorebiAtomic` | Formal proof input |
| --- | --- | --- |
| Complex $\ell^p$, finite $p\ge1$ | `exists_signed_seqLp_dense_polynomial_orbits` | Signed finite grid, order-two interpolation adapter, full weighted certificate |
| Real $\ell^p$, finite $p\ge1$ | `exists_real_seqLp` | Upstream dense-power construction, realification, normalization |
| Real $c_0$ | `exists_real_c0` | Upstream dense-power construction and realification |
| Complex $c_0$ | `exists_complex_c0` | Upstream null-sequence theorem and normalization |
| Real $\ell^\infty$ | `exists_real_weakStar_ellInfinity` | Banach transpose of the real $\ell^1$ operator |
| Complex $\ell^\infty$ | `exists_complex_weakStar_ellInfinity` | Banach transpose of the signed complex $\ell^1$ operator |

Source files:
[SignedCertificate](../lean-atomic/KomorebiAtomicSignedCertificate.lean),
[RealSeqLp](../lean-atomic/KomorebiAtomicRealSeqLp.lean),
[C0](../lean-atomic/KomorebiAtomicC0.lean), and
[WeakEllInfinity](../lean-atomic/KomorebiAtomicWeakEllInfinity.lean).

The signed complex theorem constructs its `WeightedStageCertificate`; the
final existence statement does not assume one. General certificate interfaces
are conditional abstractions, not unconditional existence results by themselves.

The direct signed real and $c_0$ constructions are written arguments. Their
unconditional Lean existence proofs use the alternative inputs listed above.
Section 8.3 retains that distinction. For real spaces the power-norm/Gelfand-radius
control is part of the source proof, so quasinilpotence does not rest solely
on a statement about the real spectrum.

In the atomic recurrence, the notation $p=\infty$ denotes the $c_0$ construction.
The $\ell^\infty$ result comes from Banach transposition. At both bounded
endpoints the invariant-subspace conclusion uses weak-star closure; the
norm-separability obstruction in Section 7.3 concerns norm closure.

## Python scope

The Python companion checks explicit finite identities and inequalities in
exact arithmetic. Its [contract](../python/contract.json) names every finite
range. It does not compute the infinite operators or prove density by samples.
The written arguments give the limiting proofs; the formal statements follow
the dependency paths above.

## Reading the evidence

The successful Lean and finite Python executions were performed for release
1.0.0 and are retained with their actual timestamps and hashes. The execution
sources are unchanged in edition 1.1.0, and these runs were not repeated for
the editorial integration.

The present
[assembly check](../verification/current/manuscript-assembly.json),
[proofreading pass](../verification/review/combined-proofread.md),
[coverage pass](../verification/review/combined-coverage.md), and PDF records
concern the combined manuscript. The expression-preservation check is
syntactic, not a semantic proof audit.

The [release status](../RELEASE_STATUS.md) and [final review](FINAL_REVIEW.md)
identify the observed outcomes. The
[archived mathematical review](../verification/archived/release-1.0.0/docs/FINAL_REVIEW.md)
retains the earlier proof and execution review. Neither an axiom audit nor
finite testing establishes novelty or external peer review.
