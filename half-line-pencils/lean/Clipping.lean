module
public import AreaBounds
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


open Set
variable {f g : ℝ → ℂ} {t c s : ℝ}


def clipped (c : ℝ) (z : ℂ) :=
  if ‖z‖ ≤ c then z else ((c / ‖z‖ : ℝ) : ℂ) * z

theorem clipped_meas (c : ℝ) : Measurable (clipped c) := by
  unfold clipped
  exact Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
    measurable_id ((Complex.measurable_ofReal.comp (measurable_const.div measurable_id.norm)).mul
      measurable_id)

theorem clipped_le (hc : 0 ≤ c) (z : ℂ) : ‖clipped c z‖ ≤ c := by
  unfold clipped
  split
  · assumption
  have hn : 0 < ‖z‖ := hc.trans_lt (lt_of_not_ge ‹_›)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hc hn.le),
    div_mul_cancel₀ _ hn.ne']

theorem clipped_rest (hc : 0 ≤ c) (z : ℂ) :
    ‖z - clipped c z‖ₑ = ENNReal.ofReal (‖z‖ - c) := by
  by_cases e : ‖z‖ ≤ c
  · simp [clipped,e,ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr e)]
  have hn : 0 < ‖z‖ := hc.trans_lt (lt_of_not_ge e)
  have h : 0 ≤ 1 - c / ‖z‖ := sub_nonneg.mpr ((div_le_one hn).mpr (le_of_not_ge e))
  have he : z - clipped c z = (((1 - c / ‖z‖) : ℝ) : ℂ) * z := by
    rw [clipped,ite_eq_right e,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  rw [he,← ofReal_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,
    sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']

theorem clip_decomposition (hf : AEStronglyMeasurable f half) (hc : 0 ≤ c)
    (ht : tailMass f c < ∞) :
    ∃ (a : OneSpace) (b : InfinitySpace), f =ᵐ[half] (fun u => a u + b u) ∧
      ENNReal.ofReal ‖a‖ = tailMass f c ∧ ‖b‖ ≤ c := by
  let y := fun u => clipped c (f u)
  have hm : AEStronglyMeasurable y half :=
    ((clipped_meas c).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hb := memLp_top_of_bound hm c (Eventually.of_forall fun u => clipped_le hc (f u))
  have eq : (∫⁻ u, ‖f u - y u‖ₑ ∂half) = tailMass f c :=
    lintegral_congr_ae (Eventually.of_forall fun _ => clipped_rest hc _)
  have ha : Integrable (fun u => f u - y u) half :=
    ⟨hf.sub hm,hasFiniteIntegral_iff_enorm.mpr (eq.trans_lt ht)⟩
  refine ⟨ha.toL1 _,hb.toLp _,?_,?_,infinity_bound _ hc ?_⟩
  · filter_upwards [ha.coeFn_toL1,hb.coeFn_toLp] with u h k
    rw [h,k,sub_add_cancel]
  · rw [norm_one_half,ofReal_integral_norm_eq_lintegral_enorm (L1.integrable_coeFn _),← eq]
    exact lintegral_congr_ae (by filter_upwards [ha.coeFn_toL1] with u hu;rw [hu])
  filter_upwards [hb.coeFn_toLp] with u hu
  rw [hu]
  exact clipped_le hc _

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
