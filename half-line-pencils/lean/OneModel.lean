module
public import InfinityModel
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


theorem InSum.integrable_of_prefix (hf : InSum f) (hc : 0 ≤ c)
    (h : ∀ t, 0 < t → prefixArea f t ≤ c) :
    Integrable f half ∧ (∫ t, ‖f t‖ ∂half) ≤ c := by
  let r := fun n : ℕ => (n:ℝ) + 1
  have hr (n) : 0 < r n := by unfold r;positivity
  have e (n) : tailMass f (c / r n) ≤ ENNReal.ofReal c := by
    have k : decreasing f (r n) ≤ c / r n :=
      (le_div_iff₀ (hr n)).mpr (by rw [mul_comm];exact (hf.prefix_lower (hr n)).trans (h _ (hr n)))
    have d := ENNReal.ofReal_le_ofReal (h _ (hr n))
    rw [prefixArea,ENNReal.ofReal_toReal (hf.area_finite (hr n)).ne,hf.area_at (hr n)] at d
    refine le_trans ?_ (le_trans (le_add_left le_rfl) d)
    exact lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (sub_le_sub_left k _))
  let v := fun n t => ENNReal.ofReal (‖f t‖ - c / r n)
  have bound : (∫⁻ t, ‖f t‖ₑ ∂half) ≤ ENNReal.ofReal c := by
    have m (n) : AEMeasurable (v n) half :=
      (hf.aesm.aemeasurable.norm.sub aemeasurable_const).ennreal_ofReal
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((lintegral_liminf_le' (u := atTop) m).trans ?_)
    · filter_upwards with t
      have lim : Tendsto (fun n => c / r n) atTop (𝓝 0) := by
        simpa only [r,div_eq_mul_inv,one_mul,mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
      have k : Tendsto (fun n => v n t) atTop (𝓝 (ENNReal.ofReal (‖f t‖ - 0))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := ‖f t‖)).sub lim)
      rw [sub_zero,ofReal_norm] at k
      exact k.liminf_eq.symm
    refine le_trans (b := limsup (fun n => ∫⁻ t, v n t ∂half) atTop) ?_ ?_
    · exact liminf_le_limsup
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall e)
  refine ⟨⟨hf.aesm,hasFiniteIntegral_iff_enorm.mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_norm_eq_lintegral_enorm hf.aesm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hc)

theorem integrable_sum (x : OneSpace) : InSum (⇑x) := by
  refine ⟨x,0,?_⟩
  filter_upwards [Lp.coeFn_zero ℂ ∞ half] with t ht
  rw [ht,Pi.zero_apply,add_zero]

def oneSpaceModel : FullySymmetric OneSpace where
  val x := ⇑x
  meas x := (Lp.stronglyMeasurable x).measurable
  inj _ _ h := Lp.ext h
  add := Lp.coeFn_add
  smul := Lp.coeFn_smul
  sum := integrable_sum
  contains a _ := ⟨a,EventuallyEq.rfl⟩
  submajor := by
    intro x f _ hf h
    obtain ⟨hi,hb⟩ := hf.integrable_of_prefix (norm_nonneg x) (fun t ht => by
      have k := h t ht
      rw [(hf.integral_decreasing ht).2,((integrable_sum x).integral_decreasing ht).2] at k
      have e : ⇑x =ᵐ[half] fun t => x t + (0 : InfinitySpace) t := by
        filter_upwards [Lp.coeFn_zero ℂ ∞ half] with t hu
        rw [hu,Pi.zero_apply,add_zero]
      simpa using k.trans (cost_lower e ht))
    exact ⟨hi.toL1 _,hi.coeFn_toL1,(lnorm hi).trans_le hb⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
