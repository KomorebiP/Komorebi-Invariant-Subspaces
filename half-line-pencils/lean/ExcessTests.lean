module
public import SimultaneousOrbits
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}


theorem excess_cost (n : ℕ) (v z : Space) (hz : ‖z‖ ≤ 1) (M : ℝ) :
    pay r p n z v ≤ excess r p n v M + M * massAtLevel r p n z := by
  rw [pay,excess,massAtLevel,mul_left_comm M,← mul_add,size₁,
    show M * (∑ i ∈ Finset.range (widthAt r p n), ‖z i‖) = _ from Finset.mul_sum _ _ _,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    (rate_pos n).le
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  have f := mul_le_mul_of_nonneg_left (le_max_left (‖v i‖ - M) (0:ℝ)) (norm_nonneg (z i))
  have u := mul_le_of_le_one_left (le_max_right (‖v i‖ - M) (0:ℝ)) ((z.norm_coe_le_norm i).trans hz)
  linarith

theorem excess_test (n : ℕ) (v : Space) {M : ℝ} (hm : 0 < M) :
    ∃ z : Space, Inside (widthAt r p n) z ∧ ‖z‖ ≤ 1 ∧
      excess r p n v M = pay r p n z v - M * massAtLevel r p n z := by
  let f := fun i => if M < ‖v i‖ then phase (v i) else (0:ℂ)
  let z := ∑ i ∈ Finset.range (widthAt r p n), f i • atom i
  have ez (i : ℕ) : z i = if i < widthAt r p n then f i else 0 := by
    change atRow i z = _
    simp only [z,map_sum,map_smul,smul_eq_mul,
      show ∀ j, atRow i (atom j) = spike j i from fun _ => rfl,spike,mul_ite]
    simp
  refine ⟨z,fun i hi => (ez i).trans (ite_eq_right (not_lt_of_ge hi)),?_,?_⟩
  · apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro i
    rw [ez]
    unfold f
    split_ifs <;> first | exact phase_le _ | simp
  rw [excess,pay,massAtLevel,mul_left_comm M,← mul_sub,size₁,Complex.re_sum,
    show M * (∑ i ∈ Finset.range (widthAt r p n), ‖z i‖) = _ from Finset.mul_sum _ _ _,
    ← Finset.sum_sub_distrib]
  apply congrArg
  apply Finset.sum_congr rfl
  intro i hi
  rw [ez,ite_eq_left (Finset.mem_range.mp hi)]
  unfold f
  split
  next h =>
    have hn : ‖phase (v i)‖ = 1 := by
      have e := congrArg norm (phase_mul (v i))
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm] at e
      exact mul_right_cancel₀ (hm.trans h).ne' (e.trans (one_mul _).symm)
    rw [hn,phase_mul,Complex.ofReal_re,mul_one,max_eq_left (sub_nonneg.mpr h.le)]
  next h => simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem excess_children (n : ℕ) (x : Space) (b : ℝ) :
    (excess r p n (child r p n 0 x) b +
      excess r p n (child r p n (p n).link.H x) b)/2 ≤ excess r p (n+1) x b := by
  have e (j : ℕ) : excess r p n (child r p n j x) b =
      rate n * ∑ i ∈ Finset.range (widthAt r p n), max (‖x (j*(p n).link.d+i)‖ - b) 0 :=
    by
      unfold excess
      apply congrArg
      exact Finset.sum_congr rfl fun i hi => by rw [child_at r p n j x (Finset.mem_range.mp hi)]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => max (‖x i‖-b) 0)
    (kept_subset r p n) (fun _ _ _ => le_max_right _ _)
  rw [kept_sum] at h
  rw [e,e,← mul_add,excess,show rate (n+1) = rate n / 2 by unfold rate;rw [pow_succ];ring,
    div_mul_eq_mul_div]
  simp only [zero_mul,zero_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (rate_pos n).le) (by norm_num)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
