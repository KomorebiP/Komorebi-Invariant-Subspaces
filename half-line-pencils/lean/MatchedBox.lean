module
public import PencilTransfer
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


def penalty (n : ℕ) := (n+1:ℝ) * rate (n+1)

theorem penalty_pos (n : ℕ) : 0 < penalty n :=
  mul_pos (by positivity) (rate_pos _)

theorem penalty_lim : Tendsto penalty atTop (𝓝 0) := by
  have e := (tendsto_self_mul_const_pow_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  unfold penalty
  simpa [Function.comp_def,rate] using e

theorem norm_visible {n m : ℕ} {v w : Space} (hv : Inside m v) (hw : Inside m w)
    {s : Finset ℕ} (h : ⇑w ∈ visible s (lowerLevel n)) :
    ‖v‖ ≤ (n+1:ℝ) * Descent.matching (head v m) (head w m) := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  obtain ⟨_,hj⟩ := Set.mem_iUnion.mp hj
  change lowerLevel n ≤ ‖w j‖ at hj
  have l := positive_lower n
  have hj' : j < m := by
    by_contra hn
    rw [hw j (le_of_not_gt hn),norm_zero] at hj
    exact l.not_ge hj
  have nn : 0 ≤ Descent.matching (head v m) (head w m) :=
    (norm_nonneg _).trans (Descent.pairing _ _)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  by_cases hi : i < m
  · let a : Fin m := ⟨i,hi⟩
    let b : Fin m := ⟨j,hj'⟩
    let σ := Equiv.swap a b
    have e := (Finset.single_le_sum
      (f := fun k => ‖head v m k‖ * ‖head w m (σ k)‖)
      (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a)).trans
      (Descent.bound (head v m) (head w m) σ)
    rw [show σ a = b from Equiv.swap_apply_left a b] at e
    have u := (mul_le_mul_of_nonneg_left hj (norm_nonneg (v i))).trans e
    rw [lowerLevel,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at u
    exact u
  rw [hv _ (le_of_not_gt hi),norm_zero]
  positivity

theorem price_box (n : ℕ) {v w : Space}
    (hv : Inside (widthAt r p (n+1)) v) (hw : Inside (widthAt r p (n+1)) w)
    (he : penalty n * price r p (n+1) v w ≤ 1)
    (hl : ⇑v ∈ visible (Finset.range (p n).link.d) (lowerLevel n))
    (hr : ⇑w ∈ visible (finalBlock (p n).link.H (p n).link.d) (lowerLevel n)) :
    (⇑v,⇑w) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n) := by
  let m := widthAt r p (n+1)
  let t := Descent.matching (head v m) (head w m)
  have e : (n+1:ℝ) * t ≤ upperLevel n := by
    have h : rate (n+1) * rate (n+1) * ((n+1:ℝ)*t) ≤ 1 := by
      unfold penalty price at he
      change (n+1:ℝ) * _ * (_ * t) ≤ 1 at he
      linarith
    rw [rate,← pow_add,div_pow,one_pow,one_div,inv_mul_le_iff₀
      (by positivity : (0:ℝ) < 2^(n+1+(n+1))),mul_one] at h
    rwa [upperLevel,two_mul]
  refine ⟨⟨⟨?_,hl⟩,⟨?_,hr⟩⟩,Set.mem_iInter.mpr ?_⟩
  · intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (v.norm_coe_le_norm i).trans ((norm_visible hv hw hr).trans e)
  · intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    have hw' := norm_visible hw hv hl
    rw [Descent.symmetric] at hw'
    exact (w.norm_coe_le_norm i).trans (hw'.trans e)
  intro k
  refine (all_heads (p (n+1)).link.c.pos hv hw k).trans (le_trans ?_ e)
  exact le_mul_of_one_le_left ((norm_nonneg _).trans (Descent.pairing _ _)) (by simp)

include p in
theorem price_budget (J : ℝ) (_hj : 0 ≤ J) :
    ∀ᶠ n in atTop, reserve r (n+1) * J ≤ rate (n+1) * (p n).μ / 4 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const J
  rw [zero_mul] at h
  filter_upwards [(h.comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (by norm_num : (0:ℝ)<1)] with n hn
  change (1/2:ℝ)^(n+1) * J < 1 at hn
  have e := (p n).margin.trans_le (min_le_right _ _)
  have ht := mul_le_mul_of_nonneg_left e (show 0 ≤ (1/2:ℝ)^(n+1) by positivity)
  have f := mul_le_of_le_one_right
    (mul_nonneg (rate_pos (n+1)).le (r.a (n+1)).state.pos.le) hn.le
  have hp := mul_pos (rate_pos (n+1)) (p n).positive
  unfold reserve θ charge rate
  rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num,mul_pow]
  unfold rate at f hp
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
