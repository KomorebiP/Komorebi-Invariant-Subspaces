# Lean development: counting-measure sequence spaces

Author: Komorebi P.

These modules use a **separate** Lake environment from `../lean-lp`:
Lean `4.37.0-rc2`, Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`, and
CoolRmal's [`transitive-operators`](https://github.com/CoolRmal/transitive-operators)
at commit `370686330be62860af62527c9f4aa1683fb56afe`.
Older handover notes call this upstream work "Lin"; the public attribution here
uses the verified repository handle CoolRmal.

Consult `../verification/current` for the fresh release replay. Historical log
lines are preserved separately and do not by themselves constitute a new replay.

## Public statements

| Statement | Scope and construction |
| --- | --- |
| `KomorebiAtomic.exists_signed_seqLp_dense_polynomial_orbits` | Complex counting-measure `ℓᵖ`, separately for every finite `p ≥ 1`; the signed-grid construction supplies its stage certificate. |
| `KomorebiAtomic.exists_real_seqLp` | Real counting-measure `ℓᵖ`, every finite `p ≥ 1`; realification of CoolRmal's dense-power construction. |
| `KomorebiAtomic.exists_real_c0` | Real `c₀`; realification of CoolRmal's construction. |
| `KomorebiAtomic.exists_complex_c0` | Complex `c₀`; normalization of CoolRmal's construction. |
| `KomorebiAtomic.exists_real_weakStar_ellInfinity` | Real bounded sequences with the `ℓ¹` weak-star pairing; Banach transpose of the real `ℓ¹` operator. |
| `KomorebiAtomic.exists_complex_weakStar_ellInfinity` | Complex bounded sequences with the `ℓ¹` weak-star pairing; Banach transpose of the signed-grid complex `ℓ¹` operator. |

All these statements assert a quasinilpotent contraction and density of every
nonzero polynomial orbit in the stated topology. The real sequence-space
statements explicitly include `gelfandRadius T = 0`, besides the real
spectral-radius conclusion. They do not assert a simultaneous counting-measure
operator across exponents.

`WeightedStageCertificate.onC0` is a conditional interface. The unconditional
`c₀` statements above use CoolRmal's theorem; this release does not identify that
interface with a completed direct signed-grid `c₀` certificate. The written
supplement treats the direct construction separately.

## Reproduction

Install Git, Python 3.10+, and elan. From the **release root**, clone the exact
upstream checkout and run:

```sh
git clone https://github.com/CoolRmal/transitive-operators.git ../transitive-operators
git -C ../transitive-operators checkout --detach 370686330be62860af62527c9f4aa1683fb56afe
python3 scripts/replay_lean.py atomic --lin-project ../transitive-operators
```

The driver checks the Git revision and tracked-source cleanliness, the compiler
and Mathlib pins, builds four required upstream targets, and checks the local
modules in dependency order with fresh output. It checks the signed-grid
proof-term dependencies and rejects final theorems using axioms outside
`propext`, `Classical.choice`, and `Quot.sound`. Logs and JSON status receipts go
under `build/`, or the directory supplied with `--logs`.

The adapter `KomorebiOrderTwoInterpolation.lean` is included here. The driver
also uses the required `KomorebiLp.*` finite-grid modules from `../lean-lp` as
source, recompiling them under the atomic toolchain. It does not reuse the
other toolchain's `.olean` files. The current local replay has 55 modules: the
54 modules in the historical endpoint replay, plus the separately supplied
`KomorebiAtomicRescaling` helper. It includes `CheckSignedDependencies`.

```sh
python3 scripts/replay_lean.py atomic --plan
```

The plan command only inspects dependencies; it is not a kernel check. The
PowerShell wrapper calls the same complete driver.

## Attribution

CoolRmal supplies the finite interpolation and weighted sequence-space
infrastructure and the alternative dense-power/null-sequence constructions.
The imports expose these dependencies, and `CheckSignedDependencies.lean`
checks the construction route for the signed-grid finite-exponent theorem.
The upstream Apache-2.0 text is included as `LICENSE-Lin-Apache-2.0.txt`.
See the root third-party notices for the finite-grid dependencies.
