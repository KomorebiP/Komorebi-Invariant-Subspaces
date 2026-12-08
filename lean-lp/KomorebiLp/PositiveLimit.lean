import KomorebiLp.CompatibleLimits
import KomorebiLp.Decay
import KomorebiLp.WeakEndpoint
import Mathlib.MeasureTheory.Function.LpOrder

/-! The common limit, positivity and the two possible projection errors in the pairing proof. -/

namespace KomorebiLp.PositiveLimit

open Filter MeasureTheory
open scoped Topology ENNReal Polynomial

section NormLimit

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

structure Stages (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  op : ℕ → E →L[𝕜] E
  delta : ℕ → ℝ
  size : ℕ → ℕ
  root : ℕ → ℝ
  contract : ∀ n, ‖op n‖ ≤ 1
  step : ∀ n, ‖op (n + 1) - op n‖ ≤ delta n
  halve : ∀ n, delta (n + 1) ≤ delta n / 2
  nilpotent : ∀ n, op n ^ size n = 0
  size_pos : ∀ n, 0 < size n
  root_nonneg : ∀ n, 0 ≤ root n
  root_zero : Tendsto root atTop (𝓝 0)
  power_budget : ∀ n, (size n : ℝ) * (2 * delta n) ≤ root n ^ size n

/-- The summable movement and fast power budgets give a quasinilpotent limit. -/
theorem Stages.exists_limit [Nontrivial E] (D : Stages 𝕜 E) :
    ∃ T : E →L[𝕜] E, Tendsto D.op atTop (𝓝 T) ∧ ‖T‖ ≤ 1 ∧
      spectralRadius 𝕜 T = 0 ∧ ∀ n, ‖T - D.op n‖ ≤ 2 * D.delta n := by
  obtain ⟨T, hT, htail⟩ := Decay.geometric_tower_limit D.op D.delta D.step D.halve
  have hcontract : ‖T‖ ≤ 1 :=
    le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hT) D.contract
  have hfast := Decay.fastDecay_of_stages T D.op D.size D.root hcontract D.contract
    D.size_pos D.root_nonneg D.nilpotent
    (fun n => (mul_le_mul_of_nonneg_left (htail n) (by positivity)).trans (D.power_budget n))
    D.root_zero
  exact ⟨T, hT, hcontract, Decay.spectralRadius_eq_zero T hfast, htail⟩

/-- Norm limits of compatible stage preadjoints remain preadjoints, and the limiting
operator is continuous in the weak topology defined by the pairing. -/
theorem Stages.exists_weak_endpoint [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (D : Stages 𝕜 E) (B : E →L[𝕜] F →L[𝕜] 𝕜) (U : ℕ → F →L[𝕜] F)
    (step : ∀ n, ‖U (n + 1) - U n‖ ≤ D.delta n)
    (stage_pair : ∀ n x g, B (D.op n x) g = B x (U n g)) :
    ∃ (T : E →L[𝕜] E) (S : F →L[𝕜] F),
      Tendsto D.op atTop (𝓝 T) ∧ ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 ∧
      (∀ x g, B (T x) g = B x (S g)) ∧ Continuous (WeakEndpoint.weakAction B T) := by
  obtain ⟨T, hT, hnorm, hradius, _⟩ := D.exists_limit
  obtain ⟨S, hS, _⟩ := Decay.geometric_tower_limit U D.delta step D.halve
  have hpair := WeakEndpoint.pairing_of_tendsto B hT hS stage_pair
  exact ⟨T, S, hT, hnorm, hradius, hpair, WeakEndpoint.continuous_of_preadjoint B T S hpair⟩

end NormLimit

section Lebesgue

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]

/-- Agreement at every stage gives agreement on intersections, including the top exponent. -/
theorem compatible_of_stages (D : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Stages 𝕜 (Lp 𝕜 p μ))
    (hn : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], Nontrivial (Lp 𝕜 p μ))
    (h : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] n
      (x : Lp 𝕜 p μ) (y : Lp 𝕜 q μ), x =ᵐ[μ] y →
      (D p).op n x =ᵐ[μ] (D q).op n y) :
    ∃ T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ,
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], Tendsto (D p).op atTop (𝓝 (T p)) ∧
        ‖T p‖ ≤ 1 ∧ spectralRadius 𝕜 (T p) = 0) ∧
      ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
        (x : Lp 𝕜 p μ) (y : Lp 𝕜 q μ), x =ᵐ[μ] y → T p x =ᵐ[μ] T q y := by
  classical
  let hlimit (p : ℝ≥0∞) [Fact (1 ≤ p)] := by
    letI := hn p
    exact (D p).exists_limit
  let T (p : ℝ≥0∞) [Fact (1 ≤ p)] := (hlimit p).choose
  have hT (p : ℝ≥0∞) [Fact (1 ≤ p)] := (hlimit p).choose_spec
  refine ⟨T, fun p _ => ⟨(hT p).1, (hT p).2.1, (hT p).2.2.1⟩, ?_⟩
  intro p q _ _ x y hxy
  exact CompatibleLimits.operator_limit_ae_eq _ _ _ _ (hT p).1 (hT q).1
    (fun _ => x) (fun _ => y) x y tendsto_const_nhds tendsto_const_nhds (fun n => h p q n x y hxy)

theorem map_nonneg_limit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : ℕ → Lp ℝ p μ →L[ℝ] Lp ℝ p μ) {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : Tendsto U atTop (𝓝 T))
    (h : ∀ n x, 0 ≤ x → 0 ≤ U n x) (x : Lp ℝ p μ) (hx : 0 ≤ x) :
    0 ≤ T x :=
  ge_of_tendsto' ((ContinuousLinearMap.apply ℝ (Lp ℝ p μ) x).continuous.tendsto T |>.comp hT)
    (fun n => h n x hx)

end Lebesgue

section Pairing

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The projected pairing can be estimated on either side of a compatible projection. -/
theorem projected_pairing_eq_left (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (A P : E →L[𝕜] E) (Q : F →L[𝕜] F)
    (hPQ : ∀ x g, B (P x) g = B x (Q g))
    (hP : ∀ x, P (P x) = P x) (hA : ∀ x, P (A x) = A (P x))
    (x : E) (g : F) : B (A (P x)) (Q g) = B (A (P x)) g := by
  rw [← hPQ, hA, hP]

theorem projected_pairing_eq_right (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (A P : E →L[𝕜] E) (Q : F →L[𝕜] F)
    (hPQ : ∀ x g, B (P x) g = B x (Q g))
    (hA : ∀ x, P (A x) = A (P x))
    (x : E) (g : F) : B (A x) (Q g) = B (A (P x)) g := by
  rw [← hPQ, hA]

theorem pairing_norm_le (B : E →L[𝕜] F →L[𝕜] 𝕜) (x : E) (g : F) :
    ‖B x g‖ ≤ (‖B‖ * ‖x‖) * ‖g‖ :=
  ((B x).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))

theorem exists_positive_of_pairing_estimates (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (T A : E →L[𝕜] E) (p : 𝕜[X]) (x : E) (g : F) (z : 𝕜) (m : ℝ)
    (hm : 0 < m) (hz : m ≤ RCLike.re z)
    (hproj : ‖B (A x) g - z‖ ≤ m / 4)
    (heval : (‖B‖ * (‖Polynomial.aeval T p - A‖ * ‖x‖)) * ‖g‖ ≤ m / 4) :
    0 < RCLike.re (B ((Polynomial.aeval T p) x) g) := by
  have hnorm := pairing_norm_le B ((Polynomial.aeval T p - A) x) g
  have hbound := hnorm.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((Polynomial.aeval T p - A).le_opNorm x) (norm_nonneg B))
      (norm_nonneg g)).trans heval)
  have hb : B ((Polynomial.aeval T p - A) x) g = B ((Polynomial.aeval T p) x) g - B (A x) g := by
    rw [sub_apply, map_sub, sub_apply]
  rw [hb] at hbound
  have h₁ := (RCLike.abs_re_le_norm (B ((Polynomial.aeval T p) x) g - B (A x) g)).trans hbound
  have h₂ := (RCLike.abs_re_le_norm (B (A x) g - z)).trans hproj
  rw [map_sub] at h₁ h₂
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).1]

end Pairing

end KomorebiLp.PositiveLimit
