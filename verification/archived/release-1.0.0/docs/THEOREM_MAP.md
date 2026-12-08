# Theorem map and evidence boundaries

Author: Komorebi P. · Release review: December 7, 2026.

The manuscripts use real or complex scalars as stated. A polynomial orbit is
the set of all polynomial values applied to one vector, with coefficients in
that vector space's scalar field. “Every nonzero vector is cyclic” concerns
the indicated topology. At the bounded endpoints the topology is weak star.

## Positive simultaneous interval theorem

**Statement.** One positive real operator on $L^1(0,1)$, with its restrictions
and complexification, gives compatible quasinilpotent contractions on every
$L^p(0,1)$ for $1\le p\le\infty$. Every nonzero polynomial orbit is norm dense
for finite $p$. At infinity the operator is weak-star continuous and each
nonzero polynomial orbit is weak-star dense for the $L^1$ pairing.

**Written proof.** Theorem 1 and Sections 2–4 of
[the main manuscript](../manuscript/Komorebi_Invariant_Subspaces.pdf).

**Formal statement.** `KomorebiLp.PositiveTheorem.positive_simultaneous_lp` in
[PositiveTheorem.lean](../lean-lp/KomorebiLp/PositiveTheorem.lean). Inspect its
`Conclusion` structure for the quantified norm, positivity, spectrum,
compatibility, scalar-restriction, and density properties. Its output is
`Nonempty Conclusion`, with no supplied stage-certificate hypothesis.

**Construction.** Weighted positive finite successor → common matrix schedule
→ affine cell actions → compatible norm limits → finite separation on binary
descendants → dense polynomial orbits. The bounded endpoint also uses the
limit of the weighted preadjoints.

## Simultaneous half-line theorem

**Statement.** Compatible quasinilpotent contractions on real and complex
$L^p(0,\infty)$ for every finite $p\ge1$, all with norm-dense polynomial orbits
from every nonzero vector. Positivity is not asserted for this signed family.

**Written proof.**
[Coupled nilpotent blocks on real and complex Lebesgue spaces](../manuscript/Komorebi_Coupled_Nilpotent_Blocks.pdf).

**Formal statements.** `KomorebiLp.CommonLimits.operator_spec`, `.agrees`,
and `.restricts_real` in
[CommonLimits.lean](../lean-lp/KomorebiLp/CommonLimits.lean).

## Atomic sequence spaces

These constructions choose an operator separately for each space and field.
The detailed recurrence is in
[the atomic companion](../manuscript/Komorebi_Atomic_Sequence_Spaces.pdf).

| Space | Formal declaration in namespace `KomorebiAtomic` | Proof input |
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
final existence statement does not assume one. The general certificate
interfaces are conditional abstractions and must not be cited as unconditional
existence results on their own.

The direct signed real and $c_0$ constructions are written arguments. The
unconditional Lean theorems for these spaces use the alternative inputs listed
above. The release does not claim that Lean follows the direct signed route
in these two cases. For real spaces the power-norm/Gelfand-radius control is
part of the source proof, so quasinilpotence does not rest solely on a claim
about the real spectrum.

## Python scope

The Python companion checks explicit finite identities and inequalities in
exact arithmetic. Its [contract](../python/contract.json) names every finite
range. It does not compute the infinite operators or prove density by samples.
The manuscripts supply the limiting arguments; Lean checks their formal
realizations along the dependency paths above.

## Reading the verification evidence

`verification/archived/` contains records supplied in the original handover.
`verification/current/` contains this release's actual runs, including source
hashes and failure/success receipts. The [release status](../RELEASE_STATUS.md)
is the concise statement of what passed in the present review. A successful
axiom audit checks the declarations that were printed and their dependencies;
it does not establish novelty, human peer review, or correspondence to an
unstated informal theorem.
