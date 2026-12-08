# Lean reproducibility and statement review

Author: Komorebi P.  
Release review date: December 7, 2026

## Verdict

**Both pinned Lean developments passed fresh replay. The Lean portion is ready
for a public source release with the supplied dependency pins and verification
receipts.** No Lean proof source was modified during this review.

This report covers build reproducibility, proof dependencies, top-level statement
scope, and source preservation. The handwritten manuscript review is a separate
part of the release assessment.

## Reviewed revision and coverage

The input archive has SHA-256
`18a5d608c9252174d12bdb072ed11145289f422c2a54b02eabddef3172b98680`.
All 146 payload entries in its checksum manifest exist and match. The archive
contains 127 Lean files. The release includes 126, all byte-for-byte identical
to their original counterparts; `KomorebiOrderTwoInterpolation.lean` has been
relocated into the atomic source directory. The redundant historical
`KomorebiEllThreeReplay.lean` is omitted. It specializes an upstream theorem
and is not in the main constructions' dependency chains.

The union of the two fresh replay source inventories is exactly the 126
packaged Lean files. Each final source hash was compared with the corresponding
fresh-run receipt. The imported CoolRmal source closure used by the four
upstream build targets comprises 73 modules; a comment-aware scan of that
closure found none of the checked placeholder, custom-axiom, or kernel-bypass
tokens.

The review was performed in a delegated worker with inherited project context.
It is a tool-assisted reproducibility and statement review, not an independently
commissioned human referee report.

## Fresh verification results

| Development | Pinned environment | Result |
| --- | --- | --- |
| Lebesgue spaces | Lean 4.34.1; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` | Successful 3,243-job build; 103 local source modules including audit entry points; 157 printed axiom records. |
| Counting-measure spaces | Lean 4.37.0-rc2; Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`; CoolRmal commit `370686330be62860af62527c9f4aa1683fb56afe` | Upstream targets built successfully; all 55 local modules checked; 63 printed axiom records; both signed-grid dependency checks passed. |

The official Linux x86-64 Lean executables reported commits
`5045d0056413266e57c625dcd7c365b10e377c52` and
`97c12b4b3a30da846df0acb6ea9bedffa21428ea`, respectively. The atomic upstream build
completed 18,500 jobs. Build-job totals include dependencies and tooling; they
are not theorem counts.

Every printed axiom record is contained in the allowed set:

- `propext`;
- `Classical.choice`;
- `Quot.sound`.

The combined positive theorem, the three public half-line declarations, and
all six principal atomic existence statements are required by the replay
validator. The stronger four-declaration Lebesgue gate was also checked against
the already completed fresh axiom log; its hash-bound receipt is
`verification/current/lean-lp/required-declarations.json`.

The current atomic replay includes `KomorebiAtomicRescaling`, a supplied helper
not included in the historical 54-module endpoint replay. Thus its 55 modules
consist of 54 proof/helper modules and one dependency-check module.

## What the final formal statements say

### Positive unit-interval family

`KomorebiLp.PositiveTheorem.positive_simultaneous_lp` has no stage-certificate
hypothesis: it proves `Nonempty Conclusion`. The structure explicitly contains
real and complex operators on the actual Lebesgue spaces, norm bounds,
spectral-radius conclusions, positivity, agreement on overlaps, and the real
restriction/complexification relation. It distinguishes norm-dense polynomial
orbits at finite exponents from weak-star continuity and density at infinity.

The measure is Lebesgue measure restricted to `[0,1]`; changing the null
endpoints gives the usual `(0,1)` spaces. The complex pairing is the actual
bilinear integral pairing. The real quasinilpotence interpretation is supported
by the compatible complex family and the explicit power-decay argument in
`PositiveRealLimit.restrict_spectralRadius`; it does not rely solely on a
vanishing radius computed from the real spectrum.

### Half-line family

`CommonLimits.operator_spec`, `CommonLimits.agrees`, and
`CommonLimits.restricts_real` jointly give the finite-exponent construction and
its simultaneous compatibility. Their `FieldView` parameter has proved real
and complex instances in `CommonTower.realView` and `CommonTower.complexView`.
It is not an unresolved existence premise.

### Counting-measure sequence spaces

`exists_signed_seqLp_dense_polynomial_orbits` constructs its certificate
internally and quantifies over every finite exponent at least one. The signed
proof-term checker confirms dependence on the signed grid, its sewing and
field lemmas, and the assembled certificate, while rejecting the specified
upstream construction shortcuts.

`exists_real_seqLp`, `exists_real_c0`, and `exists_complex_c0` use CoolRmal's
alternative dense-power/null-sequence results. Those dependencies must remain
credited. A direct signed-grid `c0` existence certificate is not supplied by
these public formal theorems; `WeightedStageCertificate.onC0` is a conditional
interface. The written direct construction is assessed separately.

The two weak-star infinity theorems use bounded sequences, identify their
pairing with the norm dual of scalar `ell^1`, and state the induced weak-star
topology explicitly. They do not assert norm density at infinity. The real
atomic statements include `gelfandRadius = 0` in addition to the real
spectral-radius conclusion. The atomic existence results choose an operator
for each space/exponent; they do not assert one simultaneous counting-measure
operator across exponents.

## Source and dependency checks

A comment-aware scan of all 126 packaged files found no explicit `sorry`,
`admit`, custom `axiom`, `sorryAx`, `debug.skipKernelTC`, `implemented_by`,
`unsafe`, or `native_decide` proof tokens. Local imports resolve without cycles.
The three uses of `allowUnsafeReducibility` only mark the ordinary dimension
function locally reducible. The actual kernel replays and transitive axiom
records provide the decisive evidence beyond the static scan.

All declared upstream commits were found as Git commit objects. The atomic
manifest/toolchain match the stated pins, and the fresh driver verified each
installed dependency's commit and clean tracked working tree. The retained
atomic Apache-2.0 license matches the pinned upstream license byte-for-byte.
The input archive lacked the positive companion license referenced by its
README; the release coordinator restored the exact pinned license and retained
the appropriate third-party notices.

## Reproduction improvements

The release adds the standard-library Python driver
`scripts/replay_lean.py`, a new atomic README and dependency record, updated
Lebesgue replay links/status framing, and a PowerShell compatibility wrapper.
The driver verifies pins, resolves local imports in dependency order, keeps the
two compiler environments separate, requires fresh atomic output, checks the
signed dependencies, and rejects unexpected axioms or missing final theorem
records. Its negative parser controls rejected a `sorryAx` record and a log
missing a required declaration.

From the release root:

```sh
python3 scripts/replay_lean.py lp
python3 scripts/replay_lean.py atomic --lin-project /absolute/path/to/pinned/upstream
```

Use `--plan` to inspect the source/import plan without running Lean. A plan is
not a proof replay. The two source trees retain separate pins; compiled
`olean` files must not be shared between the compiler versions. For CI that
rechecks local sources on every run, cache dependencies/toolchains separately
from the project's own compiled outputs.

## Recovered failure and remaining minor warnings

The first atomic launch overlapped with a preparatory Lake dependency checkout.
Git rejected an existing `proofwidgets` index lock before any local proof was
compiled. The preparatory operation was allowed to finish, and the entire
atomic replay was then run in a fresh log/output directory. It passed. The
initial failed receipt and the successful retry are both preserved under
`verification/current`, with the failed attempt explicitly labeled
`lean-atomic-preparation-failed`.

The atomic replay emitted 18 nonfatal warnings: deprecated names, unused tactic
arguments/variables, and style suggestions. They are retained in the raw log.
The source comment on `SignedWeights.nextOut` still names the older
`exists_seqStepOut`, while its actual body calls `exists_signed_step_out`.
The proof-term dependency checks confirm the actual signed route. This comment
has no effect on the checked theorem and is documented rather than silently
changing the replayed source snapshot.

## Evidence locations

The release contains:

- `verification/current/lean-summary.json`;
- `verification/current/lean-lp/` with command logs, source hashes, final status,
  and the strengthened required-declarations receipt;
- `verification/current/lean-atomic/` with command logs, source hashes,
  dependency pins, and final status;
- `verification/current/lean-atomic-preparation-failed/` with the resolved
  preparation failure;
- `verification/current/lean-static.json`, `lean-source-preservation.json`,
  `upstream-pins.json`, and `upstream-lin-scan.json`.

Historical verification logs are kept under `verification/archived` and are
not substituted for the fresh results above.
