module
public import HilbertBound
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


theorem weighted_approx {w : TwoSpace} (hw : ∀ᵐ t ∂half, w t ≠ 0) (x : OneSpace) :
    ∃ v : ℕ → TwoSpace, Tendsto (fun n => timesWeight w (v n)) atTop (𝓝 x) := by
  let u := fun t => x t / w t
  let s := fun n : ℕ => {t | ‖u t‖ ≤ (n : ℝ) * ‖w t‖}
  have wm := (Lp.stronglyMeasurable w).measurable
  have um : Measurable u := (Lp.stronglyMeasurable x).measurable.div wm
  have hs (n) : MeasurableSet (s n) :=
    measurableSet_le um.norm (measurable_const.mul wm.norm)
  have hi (n : ℕ) : MemLp ((s n).indicator u) 2 half := by
    apply ((Lp.memLp w).norm.const_mul (n:ℝ)).mono' (um.indicator (hs n)).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    by_cases e : t ∈ s n
    · rw [Set.indicator_of_mem e]
      exact e
    rw [Set.indicator_of_notMem e,norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _)
  let v := fun n => (hi n).toLp _
  let y := fun n => timesWeight w (v n) - x
  have eq (n) : ∀ᵐ t ∂half, y n t = if t ∈ s n then 0 else -x t := by
    filter_upwards [Lp.coeFn_sub (timesWeight w (v n)) x,timesWeight_ae w (v n),
      (hi n).coeFn_toLp,hw] with t h a b c
    change v n t = _ at b
    unfold y
    rw [h,Pi.sub_apply,a,b]
    by_cases ht : t ∈ s n
    · rw [ite_eq_left ht,Set.indicator_of_mem ht]
      unfold u
      rw [mul_div_cancel₀ _ c,sub_self]
    simp [ht]
  refine ⟨v, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have k : Tendsto (fun n => ∫ t, ‖y n t‖ ∂half) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂half)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖x t‖)
      (fun n => (L1.integrable_coeFn (y n)).norm.1) (L1.integrable_coeFn x).norm ?_ ?_
    · intro n
      filter_upwards [eq n] with t ht
      rw [ht]
      split <;> simp
    filter_upwards [ae_all_iff.mpr eq,hw] with t ht ha
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖u t‖ / ‖w t‖)] with n hn
    have h : t ∈ s n := (div_le_iff₀ (norm_pos_iff.mpr ha)).mp hn
    rw [ht n,ite_eq_left h,norm_zero]
  rw [integral_zero] at k
  simp only [norm_one_half]
  exact k

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
