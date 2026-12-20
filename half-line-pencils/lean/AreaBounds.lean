module
public import ExcessIntegral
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


theorem excess_plus (f : ℝ → ℂ) (t c : ℝ) :
    ENNReal.ofReal t * ENNReal.ofReal c + excessArea f t c =
      ∫⁻ u in Ioo 0 t, ENNReal.ofReal c + ENNReal.ofReal (decreasing f u - c) := by
  rw [lintegral_add_left measurable_const,setLIntegral_const,Real.volume_Ioo,sub_zero,mul_comm]
  rfl

theorem InSum.area_le (hf : InSum f) (t : ℝ) (hc : 0 ≤ c) :
    area f t ≤ ENNReal.ofReal t * ENNReal.ofReal c + tailMass f c := by
  refine le_trans ?_ (add_le_add le_rfl (hf.excessArea_le t hc))
  rw [excess_plus]
  apply lintegral_mono
  intro u
  change ENNReal.ofReal (decreasing f u) ≤ _
  exact le_trans (le_of_eq (congrArg ENNReal.ofReal
    (show decreasing f u = c + (decreasing f u - c) by ring))) ENNReal.ofReal_add_le

theorem InSum.area_at (hf : InSum f) (ht : 0 < t) :
    area f t = ENNReal.ofReal t * ENNReal.ofReal (decreasing f t) +
      tailMass f (decreasing f t) := by
  rw [← hf.excessArea_at ht,excess_plus]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [← ENNReal.ofReal_add (hf.decreasing_nn _) (sub_nonneg.mpr (hf.decreasing_anti hu.1 hu.2.le))]
  exact congrArg _ (by ring)

theorem excess_bound {a : OneSpace} {b : InfinitySpace}
    (e : f =ᵐ[half] fun u => a u + b u) :
    tailMass f ‖b‖ ≤ ENNReal.ofReal ‖a‖ := by
  rw [norm_one_half,ofReal_integral_norm_eq_lintegral_enorm (L1.integrable_coeFn a)]
  apply lintegral_mono_ae
  filter_upwards [e,infinity_ae b] with u hu hb
  rw [hu,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by linarith [norm_add_le (a u) (b u)])

theorem area_bound {a : OneSpace} {b : InfinitySpace}
    (e : f =ᵐ[half] fun u => a u + b u) (ht : 0 < t) :
    area f t ≤ ENNReal.ofReal (‖a‖ + t * ‖b‖) := by
  have hf : InSum f := ⟨a,b,e⟩
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),ENNReal.ofReal_mul ht.le,add_comm]
  exact (hf.area_le t (norm_nonneg _)).trans (add_le_add le_rfl (excess_bound e))

theorem InSum.area_finite (hf : InSum f) (ht : 0 < t) : area f t < ∞ := by
  obtain ⟨_,_,h⟩ := hf
  exact (area_bound h ht).trans_lt ENNReal.ofReal_lt_top

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
