module
public import FunctionalIdentity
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


theorem scale_area_le (hf : InSum f) {a : ℂ}
    (e : g =ᵐ[half] fun u => a * f u) (ht : 0 < t) :
    prefixArea g t ≤ ‖a‖ * prefixArea f t := by
  obtain ⟨x,y,k,b⟩ := hf.attained ht
  have s : g =ᵐ[half] (fun u => (a • x : OneSpace) u + (a • y : InfinitySpace) u) := by
    filter_upwards [e,k,Lp.coeFn_smul a x,Lp.coeFn_smul a y] with u hu hz he hr
    rw [hu,hz,he,hr,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_add]
  refine (cost_lower s ht).trans_eq ?_
  rw [norm_smul,norm_smul,← b]
  ring

theorem scale_area_ge (hf : InSum f) {a : ℂ}
    (e : f =ᵐ[half] fun u => a * g u) (ht : 0 < t) :
    ‖a‖ * prefixArea g t ≤ prefixArea f t := by
  by_cases h : a = 0
  · rw [h,norm_zero,zero_mul]
    exact ENNReal.toReal_nonneg
  have u : g =ᵐ[half] fun t => a⁻¹ * f t := by
    filter_upwards [e] with t ht
    rw [ht,inv_mul_cancel_left₀ h]
  have l := mul_le_mul_of_nonneg_left (scale_area_le hf u ht) (norm_nonneg a)
  rwa [norm_inv,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_mul] at l

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function space on the Lebesgue half-line with the paper's
submajorization axiom. Representatives are identified almost everywhere. -/
structure FullySymmetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  val : E → ℝ → ℂ
  meas : ∀ x, Measurable (val x)
  inj : ∀ x y, val x =ᵐ[half] val y → x = y
  add : ∀ x y, val (x + y) =ᵐ[half] fun t => val x t + val y t
  smul : ∀ (a : ℂ) x, val (a • x) =ᵐ[half] fun t => a * val x t
  sum : ∀ x, InSum (val x)
  contains : ∀ a : OneSpace, MemLp (⇑a) ∞ half → ∃ x, val x =ᵐ[half] ⇑a
  submajor : ∀ x f, Measurable f → InSum f →
    (∀ t : ℝ, 0 < t → (∫ u in Ioo 0 t, decreasing f u) ≤
      ∫ u in Ioo 0 t, decreasing (val x) u) →
    ∃ y, val y =ᵐ[half] f ∧ ‖y‖ ≤ ‖x‖

theorem FullySymmetric.submajor_scaled (X : FullySymmetric E) (x : E)
    (m : Measurable f) (hf : InSum f) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → (∫ u in Ioo 0 t, decreasing f u) ≤
      C * ∫ u in Ioo 0 t, decreasing (X.val x) u) :
    ∃ y, X.val y =ᵐ[half] f ∧ ‖y‖ ≤ C * ‖x‖ := by
  have d (t) (ht : 0 < t) := scale_area_ge (X.sum ((C:ℂ) • x)) (X.smul C x) ht
  have he : ‖(C:ℂ)‖ = C := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [← he,← norm_smul]
  apply X.submajor _ _ m hf
  intro t ht
  have le := d t ht
  rw [he,← ((X.sum x).integral_decreasing ht).2,
    ← ((X.sum ((C:ℂ) • x)).integral_decreasing ht).2] at le
  exact (h _ ht).trans le

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
