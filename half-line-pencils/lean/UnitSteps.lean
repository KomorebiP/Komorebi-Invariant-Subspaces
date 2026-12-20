module
public import ReferenceSteps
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

theorem first_gain (hzero : 0 ∈ (r.a 0).state.family) (n : ℕ) (hn : 1 ≤ n)
    (z u : spanSteps r p) (hz : SimpleAt r p n z.val) (hu : SimpleAt r p n u.val)
    (zh : 3/4 < ‖intoOne r p z‖) (uh : ‖intoOne r p u‖ ≤ 1)
    (hc : capped r p n (refAt r p z n) (lowerLevel n) ≤ 1/4)
    (v w : Space) (hv : Inside (widthAt r p (n+1)) v)
    (hw : Inside (widthAt r p (n+1)) w) (hw' : ‖w‖ ≤ 1) :
    gain r p (n+1) v w 1 (rate (n+1)*(p n).μ*(1 - defect r p (n+1) z u (n+1) v w)) := by
  have ha := mul_pos (rate_pos (n+1)) (p n).positive
  by_cases h : defect r p (n+1) z u (n+1) v w < 1
  · have he := defect_ok r p n hn z u hz hu zh uh hc hv hw' h
    have hs := leaf_pay r p n hv hw he
    refine gain_reduce r p hs le_rfl (mul_le_of_le_one_right ha.le ?_)
    have e := pay_unit r p (n+1)
      ((ref_norm r p u (SimpleAt.later r p hu (Nat.le_succ n))).trans_le uh) hw'
    unfold defect
    linarith [mass_pos r p (n+1) (v-refAt r p z (n+1)),
      mul_nonneg (rate_pos (n+1)).le (mass_pos r p (n+1) v)]
  · refine ⟨0,family_later r p (Nat.zero_le _) hzero,by simp,?_⟩
    simpa [pay] using mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt h))

theorem close_step (x : OneSpace) {b : ℝ} (hb : 0 < b) :
    ∃ y : spanSteps r p, ‖x - intoOne r p y‖ < b := by
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := (Metric.mem_closure_iff.mp (dense_steps r p x)) b hb
  exact ⟨y,by rwa [dist_eq_norm] at hy⟩

theorem norm_step (φ : OneSpace →L[ℂ] ℂ) (hf : ‖φ‖ = 1) :
    ∃ u : spanSteps r p, ‖intoOne r p u‖ ≤ 1 ∧ 1-1/64 < (φ (intoOne r p u)).re := by
  have h : ∃ y : spanSteps r p, (1-1/64) * ‖intoOne r p y‖ < ‖φ (intoOne r p y)‖ := by
    by_contra! hn
    have e : ‖φ‖ ≤ 1-1/64 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      exact (dense_steps r p).induction_on (p := fun t => ‖φ t‖ ≤ (1-1/64)*‖t‖)
        x (isClosed_le (by fun_prop) (by fun_prop)) hn
    linarith
  obtain ⟨y,hy⟩ := h
  let v := intoOne r p y
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro h0
    change (1-1/64)*‖v‖ < ‖φ v‖ at hy
    simp [h0] at hy
  let z := φ v
  refine ⟨(‖v‖:ℂ)⁻¹ • phase z • y,?_,?_⟩
  · rw [map_smul,map_smul,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
    change ‖v‖⁻¹ * (‖phase z‖ * ‖v‖) ≤ 1
    rw [inv_mul_le_iff₀ hv,mul_one]
    exact mul_le_of_le_one_left hv.le (phase_le _)
  · simp only [map_smul,smul_eq_mul]
    change 1-1/64 < ((‖v‖:ℂ)⁻¹ * (phase z * z)).re
    rw [phase_mul,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re,
      lt_inv_mul_iff₀ hv,mul_comm]
    exact hy

def restricted (n : ℕ) (φ : OneSpace →L[ℂ] ℂ) : Space :=
  ∑ i ∈ Finset.range (widthAt r p n), ((rate n : ℂ)⁻¹ * φ (realizeAt r p n (atom i))) • atom i

theorem restricted_at (n : ℕ) (φ : OneSpace →L[ℂ] ℂ) (i : ℕ) :
    restricted r p n φ i = if i < widthAt r p n then
      (rate n : ℂ)⁻¹ * φ (realizeAt r p n (atom i)) else 0 := by
  change atRow i (restricted r p n φ) = _
  simp only [restricted,map_sum,map_smul,smul_eq_mul,
    show ∀ j, atRow i (atom j) = spike j i from fun _ => rfl,spike,mul_ite]
  simp

theorem restricted_in (n : ℕ) (φ : OneSpace →L[ℂ] ℂ) :
    Inside (widthAt r p n) (restricted r p n φ) := by
  intro i hi
  rw [restricted_at,ite_eq_right (not_lt_of_ge hi)]

theorem restricted_bound (n : ℕ) {φ : OneSpace →L[ℂ] ℂ} (hf : ‖φ‖ = 1) :
    ‖restricted r p n φ‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro i
  rw [restricted_at]
  split
  next hi =>
    have e : size₁ (widthAt r p n) (atom i) = 1 := by
      simp [size₁,show ∀ j, atom i j = spike i j from fun _ => rfl,spike,apply_ite norm,hi]
    have he := φ.le_opNorm (realizeAt r p n (atom i))
    rw [hf,one_mul,realized_norm,e,mul_one] at he
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rate_pos n),
      inv_mul_le_iff₀ (rate_pos n),mul_one]
    exact he
  · simp

theorem restricted_pay (n : ℕ) (φ : OneSpace →L[ℂ] ℂ) {x : Space} (hx : Inside (widthAt r p n) x) :
    pay r p n x (restricted r p n φ) = (φ (realizeAt r p n x)).re := by
  have h : (rate n : ℂ) * (∑ i ∈ Finset.range (widthAt r p n), x i * restricted r p n φ i) =
      φ (realizeAt r p n x) := by
    conv_rhs => rw [finite_expand hx,map_sum,map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [restricted_at,ite_eq_left (Finset.mem_range.mp hi),map_smul,map_smul,smul_eq_mul,
      mul_left_comm,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (rate_pos n).ne')]
  rw [pay,← h,Complex.re_ofReal_mul]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
