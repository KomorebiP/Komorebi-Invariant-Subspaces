import KomorebiLp.Ambient
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate in the stage subspaces while respecting the norm of the input. -/

namespace KomorebiLp.DenseApprox

open Filter Set
open scoped Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem capInSubmodule (K : Submodule 𝕜 E) (x y : E) (hy : y ∈ K) :
    ∃ z ∈ K, ‖z‖ ≤ ‖x‖ ∧ dist x z ≤ 2 * dist x y := by
  by_cases h : ‖y‖ ≤ ‖x‖
  · exact ⟨y, hy, h, by linarith [dist_nonneg (x := x) (y := y)]⟩
  have h' : ‖x‖ < ‖y‖ := lt_of_not_ge h
  have hy' : 0 < ‖y‖ := (norm_nonneg x).trans_lt h'
  let c := ‖x‖ / ‖y‖
  have hc : 0 ≤ c := div_nonneg (norm_nonneg x) hy'.le
  have hc' : c ≤ 1 := (div_le_one₀ hy').mpr h'.le
  have hcy : c * ‖y‖ = ‖x‖ := div_mul_cancel₀ _ hy'.ne'
  let z := (c : 𝕜) • y
  have hnorm : ‖z‖ = ‖x‖ := by
    rw [show z = (c : 𝕜) • y by rfl, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc, hcy]
  have hgap : dist y z ≤ dist x y := by
    rw [dist_eq_norm, show y - z = ((1 - c : ℝ) : 𝕜) • y by
      push_cast
      rw [sub_smul, one_smul], norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr hc')]
    rw [sub_mul, one_mul, hcy]
    have hb := norm_sub_norm_le y x
    rw [← dist_eq_norm, dist_comm] at hb
    exact hb
  exact ⟨z, K.smul_mem _ hy, hnorm.le, (dist_triangle x y z).trans (by linarith)⟩

theorem stage_approximation (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    (hd : Dense (↑(⨆ n, K n) : Set E)) :
    ∃ v : ℕ → E → E, (∀ n x, v n x ∈ K n ∧ ‖v n x‖ ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun n => v n x) atTop (𝓝 x) := by
  classical
  have hn (n : ℕ) : (K n : Set E).Nonempty := ⟨0, (K n).zero_mem⟩
  have hands (n : ℕ) (x : E) :
      ∃ y ∈ K n, dist x y < Metric.infDist x (K n : Set E) + 1 / ((n : ℝ) + 1) :=
    (Metric.infDist_lt_iff (hn n)).mp (lt_add_of_pos_right _ (by positivity))
  choose y hy hdist using hands
  have hv (n : ℕ) (x : E) := capInSubmodule (K n) x (y n x) (hy n x)
  choose v hmem hnorm hcap using hv
  refine ⟨v, fun n x => ⟨hmem n x, hnorm n x⟩, fun x => ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨w, hw, hxw⟩ := Metric.mem_closure_iff.mp (hd x) (ε / 4) (by positivity)
  obtain ⟨n₀, hn₀⟩ := Ambient.mem_stage K hK hw
  have hc : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε / 4 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hc
  refine ⟨max n₀ m₀, fun n hn => ?_⟩
  have h1 : Metric.infDist x (K n : Set E) < ε / 4 :=
    (Metric.infDist_le_dist_of_mem (hK ((le_max_left _ _).trans hn) hn₀)).trans_lt hxw
  have h2 := hm₀ n ((le_max_right _ _).trans hn)
  rw [dist_comm]
  exact (hcap n x).trans_lt (by linarith [hdist n x])

/-- A unit functional is almost normed by one finite-stage vector. This uses
primal density and applies also when the dual has no dense union of stages. -/
theorem norming_vector_in_stage (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    (hd : Dense (↑(⨆ n, K n) : Set E)) (φ : E →L[𝕜] 𝕜) (hφ : ‖φ‖ = 1)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ n, ∃ b ∈ K n, ‖b‖ ≤ 1 ∧ 1 - η < RCLike.re (φ b) := by
  obtain ⟨v, hmem, hv⟩ := stage_approximation K hK hd
  have hlarge : ∃ x, (1 - η / 2) * ‖x‖ < ‖φ x‖ := by
    by_contra! h
    have hnorm := φ.opNorm_le_bound (by linarith : 0 ≤ 1 - η / 2) h
    linarith
  obtain ⟨x, hx⟩ := hlarge
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (by
    rintro rfl
    simp at hx)
  let z := ((‖x‖ : 𝕜)⁻¹) • x
  have hz : ‖z‖ = 1 := by
    simp [z, norm_smul, hx0.ne']
  have hval : 1 - η / 2 < ‖φ z‖ := by
    have h := (lt_div_iff₀ hx0).mpr hx
    simpa [z, norm_smul, abs_of_nonneg hx0.le, div_eq_mul_inv, mul_comm] using h
  have hφz : φ z ≠ 0 := norm_pos_iff.mp (by linarith)
  let c : 𝕜 := (‖φ z‖ : 𝕜) / φ z
  have hc : ‖c‖ = 1 := by
    simp [c, norm_div, hφz]
  let a := c • z
  have ha : ‖a‖ = 1 := by change ‖c • z‖ = 1; rw [norm_smul, hc, hz, one_mul]
  have hre : RCLike.re (φ a) = ‖φ z‖ := by
    change RCLike.re (φ (((‖φ z‖ : 𝕜) / φ z) • z)) = ‖φ z‖
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφz, RCLike.ofReal_re]
  have hlim : Tendsto (fun n => RCLike.re (φ (v n a))) atTop (𝓝 (RCLike.re (φ a))) :=
    (RCLike.continuous_re.tendsto (φ a)).comp ((φ.continuous.tendsto a).comp (hv a))
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt (by rw [hre]; linarith : 1 - η < RCLike.re (φ a))).exists
  exact ⟨n, v n a, (hmem n a).1, ha ▸ (hmem n a).2, hn⟩

end KomorebiLp.DenseApprox
