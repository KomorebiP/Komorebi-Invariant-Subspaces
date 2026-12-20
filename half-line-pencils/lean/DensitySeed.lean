module
public import IntegralTranspose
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

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem step_bound (n : ℕ) (x : Space) (t : ℝ) : ‖stepFunction r p n x t‖ ≤ ‖x‖ := by
  by_cases h : ∃ i < widthAt r p n, t ∈ tile r p n i
  · obtain ⟨i,hi,hm⟩ := h
    rw [step_value r p n x hi hm]
    exact x.norm_coe_le_norm _
  push Not at h
  rw [off_step r p n x h,norm_zero]
  exact norm_nonneg _

theorem left_zero (n : ℕ) (x : Space) {t : ℝ} (ht : t < 0) :
    stepFunction r p n x t = 0 := by
  refine off_step r p n x fun i hi hm => ?_
  have h : t ∈ ⋃ j < widthAt r p n, tile r p n j :=
    Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hm⟩⟩
  rw [partition] at h
  exact ht.not_ge h.1

theorem limit_row {b : ℂ} (h : (r.a 0).state.o.P = ident)
    (hb : ∀ n, momentAt (r.a n).state.o 0 = b) :
    ∃ g : ℝ → ℂ, Integrable g volume ∧
      (∀ t < 0, g t = 0) ∧
      (∀ t, ‖g t‖ ≤ ‖densityVec r p 0‖ + 4) ∧
      (∫ t in Set.Ico (0:ℝ) 1, g t) = b ∧
      (∀ n t, ‖density r p n t - g t‖ ≤ 4*(1/2:ℝ)^n) ∧
      ∀ n, (∫ t, ‖g t - density r p n t‖) ≤ 2*(1/2:ℝ)^n := by
  obtain ⟨g,hg,ht,hu,hi⟩ := density_limit r p
  refine ⟨g,hg,?_,?_,?_,hu,hi⟩
  · intro t hn
    exact tendsto_nhds_unique (ht t) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (left_zero r p n _ hn).symm))
  · intro t
    have he := hu 0 t
    rw [pow_zero,mul_one,norm_sub_rev] at he
    exact (norm_le_norm_sub_add (g t) (density r p 0 t)).trans
      ((add_le_add he (step_bound r p 0 _ t)).trans_eq (add_comm _ _))
  · have he : ∀ᶠ n in atTop, (∫ t in Set.Ico (0:ℝ) 1, density r p n t) = b := by
      filter_upwards [lifted_matching r p 0] with n hn
      rw [hb,Function.iterate_zero_apply,unit_interval r p h] at hn
      refine Eq.trans ?_ hn.symm
      rw [← integral_indicator measurableSet_Ico]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        by_cases hm : t ∈ Set.Ico (0:ℝ) 1 <;> simp [hm])
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 4
    rw [mul_zero] at lim
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine ge_of_tendsto lim ?_
    filter_upwards [he] with n hn
    rw [← hn,← integral_sub (density_integrable r p n).integrableOn hg.integrableOn]
    refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ico];exact ENNReal.ofReal_lt_top)
      (fun t _ => hu n t)).trans ?_
    rw [Real.volume_real_Ico_of_le (by norm_num),sub_zero,mul_one]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
