module
public import InfinityPairing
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
open scoped ENNReal ComplexConjugate


theorem row_representation (φ : Row) : ∃ y : InfinitySpace, infinityRow y = φ ∧ ‖y‖ ≤ ‖φ‖ := by
  obtain ⟨w,hw⟩ := positive_weight
  obtain ⟨h,e⟩ := hilbert_density φ w
  let g := fun t => conj (h t) / w t
  have hb : ∀ᵐ t ∂half, ‖g t‖ ≤ ‖φ‖ := by
    filter_upwards [hilbert_bound e,hw] with t ht hn
    unfold g
    rw [norm_div,RCLike.norm_conj,div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact ht
  have hm : Measurable g :=
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable h).measurable).div
      (Lp.stronglyMeasurable w).measurable
  let k := memLp_top_of_bound hm.aestronglyMeasurable ‖φ‖ hb
  let y := k.toLp _
  have hy : y =ᵐ[half] g := k.coeFn_toLp
  refine ⟨y,?_,infinity_bound y (norm_nonneg _) ?_⟩
  · have eq (v) : infinityRow y (timesWeight w v) = φ (timesWeight w v) := by
      rw [infinity_eval,e]
      apply integral_congr_ae
      filter_upwards [hy,hw,timesWeight_ae w v] with t ht hn hv
      rw [ht,hv]
      unfold g
      rw [← mul_assoc,div_mul_cancel₀ _ hn]
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v,hv⟩ := weighted_approx hw x
    exact tendsto_nhds_unique (((infinityRow y).continuous.continuousAt.tendsto.comp hv).congr
      (fun n => eq (v n))) (φ.continuous.continuousAt.tendsto.comp hv)
  filter_upwards [hy,hb] with t ht he
  rwa [ht]

def infinityLinear : InfinitySpace →ₗ[ℂ] Row where
  toFun := infinityRow
  map_add' := by
    intro y z
    apply ContinuousLinearMap.ext
    intro x
    rw [add_apply,infinity_eval,infinity_eval,infinity_eval,
      ← integral_add (infinity_integrable y x) (infinity_integrable z x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add y z] with t ht
    rw [ht,Pi.add_apply,add_mul]
  map_smul' := by
    intro c y
    rw [RingHom.id_apply]
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply,infinity_eval,infinity_eval,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c y] with t ht
    rw [ht,Pi.smul_apply,smul_eq_mul,mul_assoc]

def infinityDual : InfinitySpace ≃ₗᵢ[ℂ] Row where
  toLinearEquiv := LinearEquiv.ofBijective infinityLinear
    ⟨infinity_inj,fun φ => ⟨_,(row_representation φ).choose_spec.1⟩⟩
  norm_map' := by
    intro y
    obtain ⟨z,hz,b⟩ := row_representation (infinityRow y)
    rw [infinity_inj hz] at b
    exact (infinity_row_le y).antisymm b

theorem infinityDual_eval (y : InfinitySpace) (x : OneSpace) :
    infinityDual y x = ∫ t, y t * x t ∂half := rfl

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
