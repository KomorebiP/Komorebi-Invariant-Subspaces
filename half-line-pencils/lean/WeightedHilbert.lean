module
public import HalfLinePencils
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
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


abbrev TwoSpace := Lp ℂ 2 half
abbrev InfinitySpace := Lp ℂ ∞ half

theorem positive_weight : ∃ w : TwoSpace, ∀ᵐ t ∂half, w t ≠ 0 := by
  let _ : SigmaFinite half := by unfold half;infer_instance
  obtain ⟨g,hg,hm,hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite half ENNReal.top_ne_zero
  let f := fun t => (Real.sqrt (g t) : ℂ)
  have hp (t) : 0 < (g t : ℝ) := hg t
  have hf : Measurable f := Complex.measurable_ofReal.comp (hm.coe_nnreal_real.sqrt)
  have h : MemLp f 2 half := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_eq_of_lt (lintegral_congr_ae (Eventually.of_forall fun t => ?_)) hi
    simp [f,Real.sq_sqrt (hp t).le]
  refine ⟨h.toLp _,?_⟩
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hp t)).ne'

def timesWeight (w : TwoSpace) : TwoSpace →L[ℂ] OneSpace :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL half 2 2 1 w

theorem timesWeight_ae (w v : TwoSpace) :
    timesWeight w v =ᵐ[half] fun t => w t * v t :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) w v

theorem hilbert_density (φ : Row) (w : TwoSpace) :
    ∃ h : TwoSpace, ∀ v : TwoSpace, φ (timesWeight w v) =
      ∫ t, conj (h t) * v t ∂half := by
  let h := (InnerProductSpace.toDual ℂ TwoSpace).symm (φ.comp (timesWeight w))
  refine ⟨h,fun v => ?_⟩
  change (φ.comp (timesWeight w)) v = _
  rw [← InnerProductSpace.toDual_symm_apply,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp [h,RCLike.inner_apply,mul_comm]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
