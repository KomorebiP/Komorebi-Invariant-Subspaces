module
public import StepDuality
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


def rowMean (n : ℕ) (φ : Row) := asRow r p (tiles r p n (restricted r p n φ))

theorem restricted_norm (n : ℕ) (φ : Row) :
    ‖restricted r p n φ‖ ≤ ‖φ‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  rw [restricted_at]
  split
  next hi =>
    have e : size₁ (widthAt r p n) (atom i) = 1 := by
      simp [size₁,show ∀ j, atom i j = spike i j from fun _ => rfl,spike,apply_ite norm,hi]
    have he := φ.le_opNorm (realizeAt r p n (atom i))
    rw [realized_norm,e,mul_one,mul_comm ‖φ‖] at he
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rate_pos n),
      inv_mul_le_iff₀ (rate_pos n)]
    exact he
  · simp

theorem eval_restricted (n : ℕ) (φ : Row) {x : Space} (hx : Inside (widthAt r p n) x) :
    (rate n : ℂ) * (∑ i ∈ Finset.range (widthAt r p n), x i * restricted r p n φ i) =
    φ (realizeAt r p n x) := by
  conv_rhs => rw [finite_expand hx,map_sum,map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [restricted_at,ite_eq_left (Finset.mem_range.mp hi),map_smul,map_smul,smul_eq_mul,
    mul_left_comm,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (rate_pos n).ne')]


theorem rowMean_norm (n : ℕ) (φ : Row) :
    ‖rowMean r p n φ‖ ≤ ‖φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (row_bound (step_bound r p n (restricted r p n φ)) x).trans
    (mul_le_mul_of_nonneg_right (restricted_norm r p n φ) (norm_nonneg _))

theorem rowMean_exact (n : ℕ) (φ : Row) {x : Space} (hx : Inside (widthAt r p n) x) :
    rowMean r p n φ (realizeAt r p n x) = φ (realizeAt r p n x) := by
  rw [rowMean,realizeAt,LinearMap.comp_apply,step_swap,step_eval]
  change (∫ t, stepFunction r p n x t * stepFunction r p n (restricted r p n φ) t) =
    φ (realizeAt r p n x)
  rw [(multiply_step r p n x (fun _ _ => (step_integrable r p n (restricted r p n φ)).integrableOn)).2,
    sample_step r p n (restricted_in r p n φ),← eval_restricted r p n φ hx]
  simp [rate,div_eq_mul_inv,mul_comm]

theorem rowMean_lim (φ : Row) (x : OneSpace) :
    Tendsto (fun n => rowMean r p n φ x) atTop (𝓝 (φ x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨z,hz⟩ := close_step r p x (show 0 < ε / (2*‖φ‖+1) by positivity)
  have hh := (lt_div_iff₀ (by positivity : 0 < 2*‖φ‖+1)).mp hz
  obtain ⟨j,hj⟩ := (show Dyadic r p z.val from z.property)
  filter_upwards [eventually_ge_atTop j] with n hn
  have eq : rowMean r p n φ (intoOne r p z) = φ (intoOne r p z) := by
    rw [← ref_eq r p z (SimpleAt.later r p hj hn)]
    exact rowMean_exact r p n φ (ref_in r p z n)
  have e := ((rowMean r p n φ).le_opNorm (x-intoOne r p z)).trans
    (mul_le_mul_of_nonneg_right (rowMean_norm r p n φ) (norm_nonneg _))
  rw [map_sub,eq] at e
  have f := φ.le_opNorm (x-intoOne r p z)
  rw [map_sub,norm_sub_rev] at f
  have t := dist_triangle (rowMean r p n φ x) (φ (intoOne r p z)) (φ x)
  simp only [dist_eq_norm] at t ⊢
  linarith [norm_nonneg (x-intoOne r p z)]

theorem mean_swap (n : ℕ) (φ ψ : Row) :
    φ (realizeAt r p n (restricted r p n ψ)) =
    ψ (realizeAt r p n (restricted r p n φ)) := by
  rw [← eval_restricted r p n φ (restricted_in r p n ψ),
    ← eval_restricted r p n ψ (restricted_in r p n φ)]
  exact congrArg ((rate n : ℂ) * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem rep_limit {x : OneSpace} {φ : Row} (h : Represents r p x φ) (ψ : Row) :
    Tendsto (fun n => ψ (realizeAt r p n (restricted r p n φ))) atTop (𝓝 (ψ x)) := by
  apply (rowMean_lim r p ψ x).congr
  intro n
  rw [mean_swap]
  exact (h (tiles r p n (restricted r p n ψ))).symm

theorem rep_swap {x y : OneSpace} {φ ψ : Row} (h : Represents r p x φ)
    (k : Represents r p y ψ) : φ y = ψ x := by
  apply tendsto_nhds_unique (rep_limit r p k φ)
  exact (rep_limit r p h ψ).congr (fun n => mean_swap r p n ψ φ)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
