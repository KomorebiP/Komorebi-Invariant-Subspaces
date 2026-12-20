module
public import RearrangedModulus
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


def area (f : ℝ → ℂ) (t : ℝ) :=
  ∫⁻ u in Ioo 0 t, ENNReal.ofReal (decreasing f u)

def tailMass (f : ℝ → ℂ) (c : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖ - c) ∂half

def excessArea (f : ℝ → ℂ) (t c : ℝ) :=
  ∫⁻ u in Ioo 0 t, ENNReal.ofReal (decreasing f u - c)

theorem layer_shift {u : ℝ → ℝ} {μ : Measure ℝ} (h : AEMeasurable u μ) (c : ℝ) :
    (∫⁻ x, ENNReal.ofReal (u x - c) ∂μ) =
    ∫⁻ r in Ioi 0, μ {x | c + r < u x} := by
  let v := fun x => max (u x - c) 0
  have hv : AEMeasurable v μ := (h.sub aemeasurable_const).max aemeasurable_const
  have nn : 0 ≤ᵐ[μ] v := Eventually.of_forall fun _ => le_max_right _ _
  refine Eq.trans ?_ ((lintegral_eq_lintegral_meas_lt μ nn hv).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards with x
    simp [v]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  apply congrArg μ
  ext x
  have hr' : 0 < r := hr
  simp only [mem_ofPred_eq,v,lt_max_iff,hr'.not_gt,or_false]
  constructor <;> intro h' <;> linarith

theorem InSum.excessArea_formula (hf : InSum f) (t : ℝ) (hc : 0 ≤ c) :
    excessArea f t c = ∫⁻ r in Ioi 0, min (ENNReal.ofReal t) (massAbove f (c+r)) := by
  rw [excessArea,layer_shift hf.decreasing_meas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hf.rearranged_mass (add_nonneg hc (le_of_lt hr))

theorem InSum.excess_formula (hf : InSum f) (c : ℝ) :
    tailMass f c = ∫⁻ r in Ioi 0, massAbove f (c+r) :=
  layer_shift hf.aesm.aemeasurable.norm c

theorem InSum.excessArea_le (hf : InSum f) (t : ℝ) (hc : 0 ≤ c) :
    excessArea f t c ≤ tailMass f c := by
  rw [hf.excessArea_formula t hc,hf.excess_formula]
  exact lintegral_mono fun _ => min_le_right _ _

theorem InSum.excessArea_at (hf : InSum f) (ht : 0 < t) :
    excessArea f t (decreasing f t) = tailMass f (decreasing f t) := by
  rw [hf.excessArea_formula t (hf.decreasing_nn _),hf.excess_formula]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  apply min_eq_right
  exact le_of_not_gt fun e => (not_lt_of_ge (le_add_of_nonneg_right hr'.le))
    ((hf.lt_decreasing (add_nonneg (hf.decreasing_nn t) hr'.le) ht).mpr e)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
