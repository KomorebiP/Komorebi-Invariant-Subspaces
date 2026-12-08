import KomorebiAtomicSignedCertificate
import Lean

/-! Check the proof-term dependencies of the signed-grid existence theorems. -/

open Lean Elab Command

private partial def reachable (env : Environment) (pending : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name :=
  match pending with
  | [] => seen
  | head :: rest =>
    if seen.contains head then reachable env rest seen
    else
      let seen := seen.insert head
      let used := match env.find? head with
        | some (.thmInfo c) => c.value.getUsedConstants.toList
        | some (.defnInfo c) => c.value.getUsedConstants.toList
        | some (.opaqueInfo c) => c.value.getUsedConstants.toList
        | _ => []
      reachable env (used ++ rest) seen

run_cmd do
  let env ← getEnv
  for theoremName in [``KomorebiAtomic.exists_signed_ellThree,
      ``KomorebiAtomic.exists_signed_seqLp_dense_polynomial_orbits] do
    let seen := reachable env [theoremName] {}
    for premise in [``KomorebiAtomic.SignedWeights.certificate,
        ``KomorebiAtomic.exists_signed_step_out,
        ``KomorebiAtomic.exists_weighted_signed_coupling,
        ``KomorebiLp.AtomicFinite.exists_zero_middle_step,
        ``KomorebiLp.FiniteCoupling.sew_multiplier_of_bound,
        ``KomorebiAtomic.exists_uniform_oldField,
        ``KomorebiAtomic.exists_orderTwo_newField,
        ``KomorebiAtomic.interpolate_orderTwo] do
      unless seen.contains premise do
        throwError "The proof of {theoremName} is missing the dependency {premise}"
    for premise in [``TransitiveOperators.exists_seqStepOut,
        `TransitiveOperators.exists_seqRecord_seqLp] do
      if seen.contains premise then
        throwError "The proof of {theoremName} uses the imported construction {premise}"
    logInfo m!"Verified signed-grid dependencies for {theoremName}"
