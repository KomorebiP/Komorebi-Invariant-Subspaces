import KomorebiLp.Assembler
import KomorebiLp.DyadicDense

/-! Interfaces between the verified dyadic model and the limit theorem. -/

namespace KomorebiLp

open Filter
open scoped ENNReal Topology

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem halfLineLp_nontrivial (hp : p ≠ ⊤) : Nontrivial (HalfLineLp 𝕜 p) := by
  classical
  let Q := StepSpace.dyadicChart (p := p) (𝕜 := 𝕜) hp 0 1
  let y : PiLp p (fun _ : Fin 1 => 𝕜) := PiLp.single p 0 1
  have hy : y ≠ 0 := by simp [y]
  refine ⟨⟨Q y, Q 0, fun h => hy (Q.injective h)⟩⟩

theorem dyadic_approximants (hp : p ≠ ⊤) (d : ℕ → ℕ) (h0 : 0 < d 0)
    (hgrow : ∀ n, 3 * d n ≤ d (n + 1)) :
    ∃ v : ℕ → HalfLineLp 𝕜 p → HalfLineLp 𝕜 p,
      (∀ n x, v n x ∈ DyadicStages.stage 𝕜 p n (d n) ∧ ‖v n x‖ ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun n => v n x) atTop (𝓝 x) :=
  DenseApprox.stage_approximation (fun n => DyadicStages.stage 𝕜 p n (d n))
    (DyadicStages.stages_monotone d (fun n => (by omega : 2 * d n ≤ 3 * d n).trans (hgrow n)))
    (DyadicDense.dense_growing_stages hp d h0 hgrow)

theorem unitLp_of_stage_estimates (S : Assembler.StageEstimates 𝕜 (UnitLp 𝕜 p)) :
    LpConclusion 𝕜 p := by
  let : Nontrivial (UnitLp 𝕜 p) := unitLp_nontrivial 𝕜 p
  obtain ⟨T, ⟨W⟩⟩ := S.exists_certificate
  exact lp_of_tower T W

theorem halfLineLp_of_stage_estimates (hp : p ≠ ⊤)
    (S : Assembler.StageEstimates 𝕜 (HalfLineLp 𝕜 p)) :
    ∃ T : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p,
      ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 ∧ Limit.NoInvariant T := by
  let : Nontrivial (HalfLineLp 𝕜 p) := halfLineLp_nontrivial hp
  obtain ⟨T, ⟨W⟩⟩ := S.exists_certificate
  exact ⟨T, W.conclusion⟩

end KomorebiLp
