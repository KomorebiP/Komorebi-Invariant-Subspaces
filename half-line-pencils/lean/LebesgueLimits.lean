module
public import StepOperators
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


def direct (n : ℕ) := continuousLift r p n (p n).a (acts_inside r p n)
def reverseOp (n : ℕ) := continuousLift r p n (dualCut r p n) (dual_inside r p n)

theorem op_bound (T : Op OneSpace) (h : 0 ≤ M)
    (hb : ∀ x : spanSteps r p, ‖T (intoOne r p x)‖ ≤ M * ‖intoOne r p x‖) :
    ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ h
  intro x
  exact (dense_steps r p).induction_on (p := fun y => ‖T y‖ ≤ M * ‖y‖)
    x (isClosed_le (by fun_prop) (by fun_prop)) hb

theorem direct_step (n : ℕ) :
    ‖direct r p (n+1) - direct r p n‖ ≤ θ (r.a n).state n := by
  apply op_bound r p _ (positive_charge n (r.a n).state.pos).le
  intro x
  rw [sub_apply,direct,direct,lift_eq _ _ _ _ _ (paired_cut r p (n+1)),
    lift_eq _ _ _ _ _ (paired_cut r p n),← map_sub,into_norm,into_norm]
  exact (mass_gap r p n x.property).1

theorem reverse_step (n : ℕ) :
    ‖reverseOp r p (n+1) - reverseOp r p n‖ ≤ θ (r.a n).state n := by
  apply op_bound r p _ (positive_charge n (r.a n).state.pos).le
  intro x
  rw [sub_apply,reverseOp,reverseOp,lift_eq _ _ _ _ _ (paired_cut r p (n+1)).symm,
    lift_eq _ _ _ _ _ (paired_cut r p n).symm,← map_sub,into_norm,into_norm]
  exact (mass_gap r p n x.property).2

theorem exists_op_limit (S : ℕ → Op OneSpace)
    (hs : ∀ n, ‖S (n+1) - S n‖ ≤ (1/2:ℝ)^n) :
    ∃ T : Op OneSpace, Tendsto S atTop (𝓝 T) ∧ ∀ n, ‖S n - T‖ ≤ 2*(1/2:ℝ)^n := by
  have h (n) : dist (S n) (S (n+1)) ≤ 1*(1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm,one_mul]
    exact hs n
  obtain ⟨T,ht⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 1 (by norm_num) h)
  refine ⟨T,ht,fun n => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2) 1 (by norm_num) h ht n).trans_eq (by ring)

theorem endpoint_limits :
    ∃ T R : Op OneSpace, Tendsto (direct r p) atTop (𝓝 T) ∧
      Tendsto (reverseOp r p) atTop (𝓝 R) ∧
      ∀ n, ‖direct r p n - T‖ ≤ 2*(1/2:ℝ)^n ∧ ‖reverseOp r p n - R‖ ≤ 2*(1/2:ℝ)^n := by
  obtain ⟨T,ht,hu⟩ := exists_op_limit (direct r p)
    (fun n => (direct_step r p n).trans (theta_le _ _))
  obtain ⟨R,hr,hv⟩ := exists_op_limit (reverseOp r p)
    (fun n => (reverse_step r p n).trans (theta_le _ _))
  exact ⟨T,R,ht,hr,fun n => ⟨hu n,hv n⟩⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
