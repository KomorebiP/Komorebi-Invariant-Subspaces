import KomorebiLp.Statement
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Agreement of the operator limits on the intersections of the Lebesgue spaces. -/

namespace KomorebiLp.CompatibleLimits

open Filter MeasureTheory
open scoped ENNReal Topology

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
variable {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Two norm convergent lifts of the same functions have a common representative
in the intersection, even when the underlying measure is infinite. -/
theorem limit_ae_eq (u : ℕ → Lp 𝕜 p μ) (v : ℕ → Lp 𝕜 q μ) (x : Lp 𝕜 p μ) (y : Lp 𝕜 q μ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ n, u n =ᵐ[μ] v n) : x =ᵐ[μ] y :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hu)
    ((tendstoInMeasure_of_tendsto_Lp hv).congr_left fun n => (h n).symm)

/-- Apply norm convergent operator sequences to approximations of the same input.
Agreement of those outputs at finite stages passes to the two limits. -/
theorem operator_limit_ae_eq
    (A : ℕ → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ) (B : ℕ → Lp 𝕜 q μ →L[𝕜] Lp 𝕜 q μ)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ) (S : Lp 𝕜 q μ →L[𝕜] Lp 𝕜 q μ)
    (hA : Tendsto A atTop (𝓝 T)) (hB : Tendsto B atTop (𝓝 S))
    (u : ℕ → Lp 𝕜 p μ) (v : ℕ → Lp 𝕜 q μ) (x : Lp 𝕜 p μ) (y : Lp 𝕜 q μ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ n, A n (u n) =ᵐ[μ] B n (v n)) : T x =ᵐ[μ] S y := by
  have hu' := (isBoundedBilinearMap_apply.continuous.tendsto (T, x)).comp (hA.prodMk_nhds hu)
  have hv' := (isBoundedBilinearMap_apply.continuous.tendsto (S, y)).comp (hB.prodMk_nhds hv)
  exact limit_ae_eq _ _ _ _ hu' hv' h

theorem real_complex_limit_ae_eq
    (u : ℕ → Lp ℝ p μ) (v : ℕ → Lp ℂ q μ) (x : Lp ℝ p μ) (y : Lp ℂ q μ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ n, (fun t => ((u n t : ℝ) : ℂ)) =ᵐ[μ] v n) : (fun t => ((x t : ℝ) : ℂ)) =ᵐ[μ] y := by
  have hre := tendstoInMeasure_of_tendsto_Lp hu
  have hc : TendstoInMeasure μ (fun n t => ((u n t : ℝ) : ℂ)) atTop (fun t => ((x t : ℝ) : ℂ)) := by
    rw [tendstoInMeasure_iff_dist] at hre ⊢
    simpa only [Complex.isometry_ofReal.dist_eq] using hre
  exact tendstoInMeasure_ae_unique hc
    ((tendstoInMeasure_of_tendsto_Lp hv).congr_left fun n => (h n).symm)

end KomorebiLp.CompatibleLimits
