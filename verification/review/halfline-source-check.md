# Half-line manuscript: pinned source authentication

Checked 2026-12-07. Reviewed file:
`release/manuscript/Komorebi_Coupled_Nilpotent_Blocks.tex`.
This was a bounded source and checker-description review. No mathematical source
or Python execution input was modified.

## 1. Komorebi Paper II: authentic source, incorrect original line anchor

The repository commit
[`05399dfff2f86cd319351edd090df2ff3913fe3f`](https://github.com/KomorebiP/The-Komorebi-Program/commit/05399dfff2f86cd319351edd090df2ff3913fe3f)
and the exact file
`papers/paper-ii/editable/traditional/Paper_II_Traditional_Final.tex`
were fetched through GitHub. The returned file blob is
`ba30c0e5befbd41f2929152e294444bc2bbe4a6b`.
Its title page identifies Komorebi P., the traditional final edition dated
5 October 2026, and the subtitle *Refinement Towers, Weighted Transfer, and
Integral Separation of Operator Packets*.

The half-line manuscript's paragraph at line 100 originally ended with a link
to **lines 2052–2117** of that exact revision. Those lines concern Smith
congruence solvability, solution counts, and branching data. They do not support
the polynomial perturbation estimate. This is a citation-locator defect, not
evidence that the displayed perturbation estimate is false.

The intended result does occur in the same pinned file. The authenticated
[correct source range is lines 2212–2280](https://github.com/KomorebiP/The-Komorebi-Program/blob/05399dfff2f86cd319351edd090df2ff3913fe3f/papers/paper-ii/editable/traditional/Paper_II_Traditional_Final.tex#L2212-L2280).
It contains the author labels `thm:power_defect`, `cor:defect-norm`, and
`cor:polynomial_defect`. With the source's intertwiner set to the identity,
its fine operator set to the manuscript's `S`, and its coarse operator set to
`X`, these statements give

\[
 \|p(S)-p(X)\|
 \le \|S-X\|\sum_{j\ge1}j|p_j|
 \qquad (\|S\|,\|X\|\le1).
\]

The common scalar field, bounded operators, submultiplicative norm, and
contraction hypotheses are satisfied in the half-line application. Its
coefficient budget with weights `j+1` also bounds the displayed sum with
weights `j`. Thus the source-to-manuscript implication is **verified at the
corrected locator**.

The current sentence to which the citation belongs is:

> The polynomial perturbation bound shows that evaluating each canonical
> \(p_{A_\pm}\) at \(S\) in place of \(X\) costs at most \(L(t)\tau\).

Recommended local correction: place the Paper II link immediately after this
sentence, use the corrected range `#L2212-L2280`, and label it “Komorebi Paper II,
power and polynomial defect bounds.” Retain the subsequent construction of
`G_0` and its normalization unchanged. This recommendation was sent to the
coordinator for the manuscript rebuild. The original mismatched locator is
preserved here as review evidence.

## 2. Komorebi Space: authentic source and applicable summable-tail result

The repository commit
[`68eac89310fa81448ae11439a6b1fc6dc592e716`](https://github.com/KomorebiP/The-Komorebi-Program/commit/68eac89310fa81448ae11439a6b1fc6dc592e716)
and the exact file
`monographs/komorebi-space/source/chapters/05c_iteration.tex`
were fetched through GitHub. The returned file blob is
`c4b974bda64b78a13ea6866740de178cf43e2f71`.

The manuscript's
[existing source anchor, lines 13–39](https://github.com/KomorebiP/The-Komorebi-Program/blob/68eac89310fa81448ae11439a6b1fc6dc592e716/monographs/komorebi-space/source/chapters/05c_iteration.tex#L13-L39),
contains theorem `KS71` and its convergence and tail-estimate proof. I also
read lines 1–60, including the hypotheses immediately preceding the theorem
and the remainder of its proof. The theorem assumes a complete metric space,
a nonnegative summable movement bound, and a nonnegative lower semicontinuous
residual tending to zero. It supplies a limit and the corresponding tail bound.

For the use at half-line manuscript line 124, take the complete operator-norm
space of bounded operators on a fixed `L^p`, the stage operators as the
sequence, and the stated summable movement bounds. Taking the residual
identically zero supplies the unused residual hypotheses. This yields exactly
the norm convergence and summable-tail estimate being cited. Compatibility
between different exponents and quasinilpotence are proved separately in the
half-line manuscript; they are not attributed to `KS71`.

Verdict: **source authenticated; the cited summable-movement implication is
verified**. The current anchor works. Widening it to `#L5-L43` would additionally
show the ambient hypotheses and the complete proof in one highlighted range,
but is optional.

## 3. “Exact finite checker” description

The manuscript's line 194 states:

> The exact finite checker tests the first real matrices where a nonzero
> \(t^2\) term is required. The written argument uses no computational premise.

This remains true for the delivered Python companion when “first” means the
smallest old nilpotent block dimension permitting `t^2 != 0`, namely `d = 3`.
In `signed_successor_checks`, old dimensions `d = 1,2,3,4` are actually
constructed. At `d = 3,4`, the code constructs real conjugate-pair blocks,
checks the exact cyclic grid and range flags, and evaluates the independent
order-two endpoint lifts. The `d = 3` old matrix is the rational Jordan shift
with subdiagonal `1/2`, so `t^2 e_0 = (1/4)e_2` is nonzero. The `d = 1,2`
zero-ideal starts are also checked.

The delivered suite additionally checks the weighted endpoint estimate,
noncommutative power and polynomial perturbation budgets, and positive
companions at `d = 1,2,3`. These are finite corroborating computations. They
are not premises in the written infinite proof. The statement is therefore
accurate; no correction is required. A more explicit optional description is:

> The exact finite checker verifies signed successors for old dimensions
> \(d=1,2,3,4\), including the first nonzero order-two ideal at \(d=3\),
> together with weighted endpoint and polynomial perturbation estimates.
> The written argument uses no computational premise.

The final evidence is `python/results/finite-002/results.json`, with eight
passed suites and eight passed arithmetic benchmarks. The earlier validation
of that run and its input/output hashes remains unchanged; this source check
did not edit or rerun its execution inputs.

## Acquisition and scope record

The project-local literature cache was queried for both exact commit IDs and
was absent. GitHub's exact-commit file fetches and commit metadata then
authenticated both revisions. The complete pinned Paper II text was searched
to locate the intended result; the relevant statements and their hypotheses
were read directly. Only short excerpts and content identifiers are recorded
here. No upstream Lean replay, broader historical attribution claim, or novelty
claim is made in this note.
