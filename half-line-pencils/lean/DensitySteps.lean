module
public import CellIntegrals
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


theorem step_sub (n : ℕ) (x y : Space) :
    stepFunction r p n (x-y) = stepFunction r p n x - stepFunction r p n y := by
  classical
  funext t
  rw [Pi.sub_apply,stepFunction,stepFunction,stepFunction,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BoundedContinuousFunction.sub_apply]
  split <;> simp

theorem diff_eq (n : ℕ) :
    density r p (n+1) - density r p n = stepFunction r p (n+1) (difference r p n) := by
  rw [difference,step_sub,density_copy]
  rfl

theorem density_integrable (n : ℕ) : Integrable (density r p n) volume :=
  step_integrable r p n _

theorem integral_step (n : ℕ) :
    (∫ t : ℝ, ‖(density r p (n+1) - density r p n) t‖) ≤ θ (r.a n).state n := by
  rw [diff_eq,norm_integral]
  refine (mul_le_mul_of_nonneg_left (total_error r p n) (by positivity : (0:ℝ) ≤ 1/2^(n+1))).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),one_mul]

theorem point_step (n : ℕ) (t : ℝ) :
    ‖density r p (n+1) t - density r p n t‖ ≤ 2 * (1/2:ℝ)^n := by
  rw [← Pi.sub_apply,diff_eq,stepFunction]
  refine (norm_sum_le _ _).trans (le_trans (b := size₁ (widthAt r p (n+1)) (difference r p n))
    (Finset.sum_le_sum fun i _ => ?_) ((total_error r p n).trans ?_))
  · split
    · exact le_rfl
    · rw [norm_zero];exact norm_nonneg _
  · have h : (r.a n).state.margin/256 ≤ 1 := by linarith [(r.a n).state.cap]
    unfold θ charge
    rw [← mul_assoc,pow_succ',mul_assoc (2:ℝ) (2^n),← mul_pow]
    rw [show (2:ℝ)*(1/4)=1/2 by norm_num]
    exact mul_le_of_le_one_right (by positivity) h

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
