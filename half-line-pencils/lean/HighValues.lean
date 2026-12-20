module
public import IntegralCore
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
namespace Block
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}

namespace Budget.Cells
open MeasureTheory


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

variable {S : Duo}
open scoped ENNReal

variable {f : Functions X} {φ : E →L[ℂ] ℂ} {y : ℝ → ℂ}


theorem Exact.box_bound (X : Exact E) (hS : BuiltPair S.A S.B) (a : Core)
    (h : ‖vec a‖ ≤ 1) (k : ‖form a‖ ≤ 1) :
    ‖X.inc a‖ ≤ ‖X.inc (smallCore 0)‖ := by
  obtain ⟨_,_,_,_,r,p,_⟩ := hS
  have hb : ‖form (smallCore 0)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (row_bound (small_bound 0))
  have e := below_indicator (smallCore 0) a (by rw [small_mass];exact rate_pos _) hb (small_self 0)
    (by simpa [small_mass,rate] using h) k (same_probe r p a)
  rw [← X.core_eq,← X.core_eq] at e
  obtain ⟨z,hz,le⟩ := X.mono _ _ _ zero_le_one e
  rwa [X.inj hz,one_mul] at le

def cutoffHeight (X : Exact E) (φ : E →L[ℂ] ℂ) := ‖φ‖ * ‖X.inc (smallCore 0)‖ + 1

theorem Density.high_bound (d : Density f φ y) (hS : BuiltPair S.A S.B)
    {s : Set ℝ} (hs : MeasurableSet s) (ht : volume s < ∞)
    (hi : ∀ t ∈ s, cutoffHeight X φ ≤ ‖y t‖) : half s ≤ 1 := by
  by_contra! hn
  have hf : half s < ∞ := (Measure.restrict_le_self s).trans_lt ht
  let m := half.real s
  have hm : 1 < m := by
    simpa [m,Measure.real] using ENNReal.toReal_strict_mono hf.ne hn
  have hp : 0 < m := by linarith
  let g := s.indicator (fun t => (m:ℂ)⁻¹ * phase (y t))
  have b (t) : ‖g t‖ ≤ s.indicator (fun _ => m⁻¹) t := by
    by_cases h : t ∈ s
    · unfold g
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h,norm_mul,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hp]
      exact mul_le_of_le_one_right (by positivity) (phase_le _)
    simp [g,h]
  have hb (t) : ‖g t‖ ≤ 1 := by
    apply (b t).trans
    by_cases h : t ∈ s
    · rw [Set.indicator_of_mem h]
      exact inv_le_one_of_one_le₀ hm.le
    simp [h]
  have gi : Integrable g volume := by
    have hm' : Measurable g := by
      have := d.meas
      unfold g phase
      exact Measurable.indicator (measurable_const.mul ((Complex.measurable_ofReal.comp d.meas.norm).div d.meas)) hs
    exact ((integrable_indicator_iff hs).mpr
      (integrableOn_const (C := m⁻¹) ht.ne)).mono' hm'.aestronglyMeasurable (Eventually.of_forall b)
  let a := ofFunction gi hb
  have ea : vec a =ᵐ[half] g := vec_function _ _
  have v : ‖vec a‖ ≤ 1 := by
    rw [norm_one_half]
    have bound := integral_mono_ae (L1.integrable_coeFn (vec a)).norm
      ((integrable_indicator_iff hs).mpr (integrableOn_const (C := m⁻¹) hf.ne))
      (by filter_upwards [ea] with t h; rw [h];exact b t)
    rw [integral_indicator_const _ hs,smul_eq_mul] at bound
    exact bound.trans_eq (mul_inv_cancel₀ hp.ne')
  have u : ‖form a‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (row_bound hb)
  have l := (Complex.re_le_norm _).trans ((φ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (X.box_bound hS a v u) (norm_nonneg _)))
  change (dualProbe X φ a).re ≤ _ at l
  rw [d.eval_core] at l
  have le : (∫ t, (vec a t * y t).re ∂half) ≤ ‖φ‖ * ‖X.inc (smallCore 0)‖ :=
    (integral_re (d.core_product a)).trans_le l
  let K := cutoffHeight X φ
  have k : K ≤ ∫ t, (vec a t * y t).re ∂half := by
    have le := integral_mono_ae
      ((integrable_indicator_iff hs).mpr (integrableOn_const (C := m⁻¹*K) hf.ne))
      (d.core_product a).re (by
        filter_upwards [ea] with t h
        rw [h]
        unfold g
        by_cases he : t ∈ s
        · rw [Set.indicator_of_mem he,Set.indicator_of_mem he,mul_assoc,phase_mul,
            ← Complex.ofReal_inv,← Complex.ofReal_mul]
          change m⁻¹ * K ≤ m⁻¹ * ‖y t‖
          exact mul_le_mul_of_nonneg_left (hi t he) (inv_nonneg.mpr hp.le)
        simp [he])
    rw [integral_indicator_const _ hs,smul_eq_mul,mul_inv_cancel_left₀ hp.ne'] at le
    exact le
  unfold K cutoffHeight at k
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
