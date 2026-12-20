module
public import DensitySteps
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

theorem limit_mass {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hi : ∀ n, Integrable (f n) volume)
    (hg : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (h : ∀ᶠ n in atTop, (∫ t, ‖f n t‖) ≤ A) :
    Integrable g volume ∧ (∫ t, ‖g t‖) ≤ A := by
  have gm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) (Eventually.of_forall hg)
  have bound : (∫⁻ t, ‖g t‖ₑ) ≤ ENNReal.ofReal A := by
    have hf : (∫⁻ t, ‖g t‖ₑ) ≤ liminf (fun n => ∫⁻ t, ‖f n t‖ₑ) atTop := by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le'
        (f := fun n t => ‖f n t‖ₑ) (fun n => (hi n).1.aemeasurable.enorm))
      exact Eventually.of_forall fun t => (hg t).enorm.liminf_eq.symm
    refine hf.trans (le_trans (b := limsup (fun n => ∫⁻ t, ‖f n t‖ₑ) atTop) ?_ ?_)
    · exact liminf_le_limsup
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h] with n hn
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    exact ENNReal.ofReal_le_ofReal hn
  refine ⟨⟨gm,hasFiniteIntegral_iff_enorm.mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_norm_eq_lintegral_enorm gm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hA)

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem integral_tail {n m : ℕ} (h : n ≤ m) :
    (∫ t, ‖(density r p m - density r p n) t‖) + 2*(1/2:ℝ)^m ≤ 2*(1/2:ℝ)^n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hi := density_integrable r p
    have h₁ := ((hi (m+1)).sub (hi m)).norm
    have h₂ := ((hi m).sub (hi n)).norm
    have ht := integral_mono ((hi (m+1)).sub (hi n)).norm (h₁.add h₂)
      (fun t => norm_sub_le_norm_sub_add_norm_sub (density r p (m+1) t)
        (density r p m t) (density r p n t))
    simp only [Pi.add_apply] at ht
    rw [integral_add h₁ h₂] at ht
    have hb := (integral_step r p m).trans (theta_le (r.a m).state m)
    rw [pow_succ]
    linarith

theorem density_limit :
    ∃ g : ℝ → ℂ, Integrable g volume ∧
      (∀ t, Tendsto (fun n => density r p n t) atTop (𝓝 (g t))) ∧
      (∀ n t, ‖density r p n t - g t‖ ≤ 4*(1/2:ℝ)^n) ∧
      ∀ n, (∫ t, ‖g t - density r p n t‖) ≤ 2*(1/2:ℝ)^n := by
  have hd (t : ℝ) (n : ℕ) : dist (density r p n t) (density r p (n+1) t) ≤ 2*(1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm]
    exact point_step r p n t
  have ht (t : ℝ) : ∃ y, Tendsto (fun n => density r p n t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (hd t))
  choose g hg using ht
  have hi (n : ℕ) : Integrable (g - density r p n) volume ∧
      (∫ t, ‖(g - density r p n) t‖) ≤ 2*(1/2:ℝ)^n := by
    refine limit_mass (f := fun m => density r p m - density r p n) (by positivity)
      (fun m => (density_integrable r p m).sub (density_integrable r p n))
      (fun t => (hg t).sub tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (le_add_of_nonneg_right (by positivity)).trans (integral_tail r p hm)
  refine ⟨g,?_,hg,?_,fun n => (hi n).2⟩
  · simpa using (hi 0).1.add (density_integrable r p 0)
  · intro n t
    rw [← dist_eq_norm]
    exact (dist_le_of_le_geometric_of_tendsto (1/2) 2 (by norm_num) (hd t) (hg t) n).trans_eq
      (by ring)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
