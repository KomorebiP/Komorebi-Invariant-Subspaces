# Combined manuscript: proof-content coverage review

**Manuscript author:** Komorebi P.  
**Review date:** December 7, 2026 (America/Chicago)  
**Review type:** Internal AI integration and coverage review; not external peer review.  
**Status:** PASS — proof-bearing contents retained; no unresolved integration defect found within this review's scope.

## Reviewed snapshot and scope

Reviewed `manuscript/Komorebi_Invariant_Subspaces_Complete.tex`, edition 1.1.0,
against all three original release manuscripts and `release/docs/THEOREM_MAP.md`.
The combined source reviewed here has SHA-256
`bd38f0a5a08d3a2bc989465e00fd45cf2793388d83895fa2960d30c66456efa2`.
Its actual hash matches `verification/current/manuscript-assembly.json`.

The archived source copies used by the assembly script match the original
release sources byte for byte, as established by matching SHA-256 digests:

| Original source | SHA-256 |
| --- | --- |
| `Komorebi_Invariant_Subspaces.tex` | `8a7569c0b1c8f6fca6698b895ed5f91a65c9ddb400824585c97bd1d9e972f200` |
| `Komorebi_Coupled_Nilpotent_Blocks.tex` | `624e72f78494acae75c7e39e436b25e7c94f6260d45990d3ab0da4b846286ec7` |
| `Komorebi_Atomic_Sequence_Spaces.tex` | `12fe52182e5cff8706da54e25f7afde2f85d498e44eb37189f4ab6ead7f4bada` |

The review inspected the assembly script, the expression-preservation report,
the resulting TeX, and independent text diffs of the protected proof blocks.
It checked proof coverage, theorem quantifiers, the order of limiting
arguments, construction-specific notation, endpoint topologies, and the new
transitions. It did not rerun Lean builds or finite Python suites, modify the
manuscript, or independently revalidate the external bibliography.

## Coverage map

| Proof-bearing source material | Combined location | Finding |
| --- | --- | --- |
| Main positive interval theorem and proof, original Sections 2–4 | Theorem `thm:main`, Sections 2–4 | Retained. Independent text comparison of the proof finds only the two added section labels. |
| Complete half-line theorem | Theorem `thm:halfline` | The statement is textually identical to the source statement, including the common real matrix sequence, finite-exponent range, both fields, interval corollary, and separable infinite-dimensional real Hilbert-space corollary. |
| All four half-line mathematical sections | Sections 5.1–5.4 | Retained in full. Changes are section demotion/labels, citations, and repaired internal references. |
| Half-line change of variables and individual interval corollary | Section 5.5 | Retained, with explicit wording that the simultaneous statement concerns the common half-line model. |
| Atomic finite input and complete weighted recurrence, original Sections 2–6 | Sections 6.1–6.5 | Retained in full. Changes are headings/labels, citations, and explicit definitions of the difference notation, endpoint projections, and old-stage dimension. |
| Main realification and complex null-sequence input | Section 7.1 | Retained; text changes are confined to the heading and its label. |
| Main full dual identification and transpose proof | Section 7.2 | Retained; text changes are confined to the heading and its label. This subsumes the shorter atomic transpose summary. |
| Norm-separability obstruction at bounded endpoints | Section 7.3 | Retained from the atomic conclusion and half-line scope note, now stated together for both bounded endpoints. |
| Half-line formalization explanation, including primal reweighting | Section 8.2 | Retained in full; the only prose change is the repaired reference to the written dual estimate. |
| Different formal dependencies for signed complex, real, and null-sequence constructions | Sections 8.1 and 8.3 | Retained consistently with the theorem map. |

The removed main Section 5.1 was an overview whose mathematical content is
present in the complete atomic proof. Its complex Hilbert-space comparison
also remains in the introduction. Removing that overview does not remove a
unique hypothesis, constant, conclusion, or proof step.

## Fragile mathematical dependencies checked

### Half-line construction

The signed grid retains conjugate-pair real blocks, the endpoint multipliers,
the cyclic grid basis, the seam perturbation, and the identities
`S^(dD) = 0` and `S^d = epsilon Y`. The finite separation proof retains its
range flags, coefficient lower bounds, threshold recurrence, and uniform
margin. The splitting proof retains the order-two polynomial actions and
the constants `32 L(t) tau`, `15 L(t) tau`, and the normalization by
`1 + 16 L(t) tau`.

The common schedule, full later-slot repetitions, density of the dyadic
stage spaces, compatibility on intersections, and fast nilpotent-power
estimates remain intact. The complete four-condition good-path argument
remains, including the separate case `q = infinity`, the conditioning factor
two, the absence of dual-norm approximation, and the transfer of positive
pairings to the limit. None of these arguments was replaced by a reference
to the positive interval proof.

### Atomic construction

The latest editorial clarifications explicitly identify `P_-` and `P_+`
as the first- and last-slot projections, and `d = dim E_m` at the
new-field range condition. These definitions match the surrounding
construction and do not change a hypothesis, theorem, or bound. Calling
`I_2(A)` the full ideal also covers the zero-ideal cases without the
earlier inappropriate description as unbounded. The added `xurl` package
concerns line wrapping only.

The atomic finite input still adapts the signed grid to a zero reference
middle, a linear order-two lift, and the range flags needed by interpolation.
Both the real-data adapter and the multiplication by `S` that enforces order
two are present. The ordinary and auxiliary norms, compact cutoffs,
test-ball errors, global auxiliary Lipschitz estimates, and fixed-group
operator bound `B_N` remain separate and explicit.

The full-space operator `R_n` still acts by `A_n` on its head and by
`G_m A_m G_m^(-1)` on every subsequent disjoint difference block, with zero
on the corresponding middle block. These future blocks are retained in the
power estimate and in the polynomial access argument. They have not been
replaced by a finite-rank zero extension.

The order of limits is unchanged: fix the group `N`, let the stage index
`j` tend to infinity in the polynomial-orbit comparison, obtain the group
distance bound, and only then take arbitrarily late occurrences of a fixed
target `b_N = b`. The separate weight calculations for `1 < p < infinity`,
`p = 1`, and `c_0`, including eventual detection and the one-time rescaling
of a nonzero input, remain complete.

### Realification and endpoints

The realification still includes the coordinate interlacing map, the bounds
on it and its inverse, normalization, inclusion of the dense power orbit
in the real polynomial orbit, and the power-norm comparison transferring
quasinilpotence. The complex `c_0` normalization argument also remains.

The transpose proof retains the full identification of the dual of
`ell^1`, the bilinear polynomial identity, adjoint power norms,
weak-star continuity, and the annihilator argument for density. The
separability obstruction is retained and cannot be read as contradicting
the weak-star conclusions.

### Formal endpoint argument

The formal half-line discussion retains the primal reweighting inequality,
`u = 1 - (1 - t)^p`, the choice `eta = t/64`, the bound on bad mass
`m <= 1/16`, and the conditioned bound `1/8`, including applicability at
`p = 1`. The different dependency paths for the direct signed real and
`c_0` written proofs and their unconditional formal existence theorems
remain explicit.

## Quantifiers, transitions, and reference integrity

- The positive interval result is simultaneous for all `1 <= p <= infinity`
  and retains positivity, compatibility, both scalar fields, norm density at
  finite exponents, and weak-star continuity and density at infinity.
- The signed half-line result is simultaneous only for finite exponents;
  the new opening explicitly makes no positivity assertion.
- The atomic results continue to select operators separately for each
  exponent and field. The direct recurrence's notation `p = infinity`
  still means `c_0`; the `ell^infinity` result remains a transpose result.
- The transport map depends on `p`; the new transport subsection does not
  claim that the transported half-line family is simultaneous on the interval.
- The local-notation paragraph correctly distinguishes the weighted interval
  unit ball, the chosen-`p` half-line unit ball, and the full atomic
  order-two ideal. The three matrix realizations remain separate.
- Former half-line references to Section 2 and Section 4 now point to the
  intended finite-separation and limit-separation subsections. The former
  atomic links to a separate signed manuscript now point to the included
  signed construction. The weak-star figure still refers to the positive
  interval pairing proof where appropriate.
- The newly consolidated verification prose distinguishes recorded source
  release runs from the present editorial assembly. Its replay counts,
  finite-suite counts, and pinned versions agree with the original release
  status and reproducibility records inspected for this review.

## Disposition

No corrective manuscript edit is requested by this review. The
proof-bearing contents of all three source manuscripts are retained, and
no unresolved integration defect was found. This disposition concerns the
specified combined-source snapshot and its faithful integration of the
already-reviewed sources; it is not a new external referee report or a
fresh execution of the formal and finite computational checks.
