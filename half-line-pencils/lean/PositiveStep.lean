module
public import UnitSteps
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

theorem step_positive (hzero : 0 ∈ (r.a 0).state.family)
    (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (hx : ‖x‖ = 1) (hf : ‖φ‖ = 1) :
    ∃ (a : ℝ) (m : ℕ) (y : OneSpace) (q : ℂ[X]), 0 < a ∧
      reserve r m < a/16 ∧ ‖x-y‖ < a/32 ∧ q ∈ (r.a m).state.family ∧
      ‖aeval (direct r p m) q‖ ≤ 2 ∧ a/4 ≤ (φ (aeval (direct r p m) q y)).re := by
  obtain ⟨z,hz⟩ := close_step r p x (by norm_num : (0:ℝ)<1/64)
  obtain ⟨u,hu,hf'⟩ := norm_step r p φ hf
  have hrate : Tendsto rate atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨n,hn,⟨hz',hc⟩,⟨hu',_⟩,hr,hs⟩ := ((eventually_ge_atTop 1).and
    ((ref_late r p z).and ((ref_late r p u).and
    (((hrate.comp (tendsto_add_atTop_nat 1)).eventually_lt_const (by norm_num : (0:ℝ)<1/32)).and
      (((reserve_limit r).comp (tendsto_add_atTop_nat 1)).eventually_lt_const zero_lt_one))))).exists
  change rate (n+1) < 1/32 at hr
  change reserve r (n+1) < 1 at hs
  let a := rate (n+1)*(p n).μ
  have ha : 0 < a := mul_pos (rate_pos _) (p n).positive
  obtain ⟨y,hy⟩ := close_step r p x (show 0 < min (1/64) (a/32) by positivity)
  have hy' := lt_min_iff.mp hy
  obtain ⟨m,hm,⟨he,_⟩,ht⟩ := ((eventually_ge_atTop (n+1)).and
    ((ref_late r p y).and ((reserve_limit r).eventually_lt_const (show 0 < a/16 by positivity)))).exists
  let v := refAt r p y m
  let w := restricted r p m φ
  have hv : Inside (widthAt r p m) v := ref_in r p _ _
  have hw : Inside (widthAt r p m) w := restricted_in r p _ _
  have hw' : ‖w‖ ≤ 1 := restricted_bound r p m hf
  have zh : 3/4 < ‖intoOne r p z‖ := by linarith [norm_sub_norm_le x (intoOne r p z)]
  have hh : gain r p m v w (1 + (reserve r (n+1) - reserve r m))
      (a * (1-defect r p (n+1) z u m v w) -
        (reserve r (n+1) - reserve r m)*massAtLevel r p m v) :=
    gain_induction r p (n+1) a ha (defect r p (n+1) z u)
      (first_gain r p hzero n hn z u hz' hu' zh hu hc)
      (fun j hj => defect_step r p (n+1) z u
        (SimpleAt.later r p hz' (Nat.le_of_succ_le hj)) (SimpleAt.later r p hu' (Nat.le_of_succ_le hj)))
      hm hv hw hw'
  have nj := Nat.le_of_succ_le hm
  have mv : massAtLevel r p m v ≤ 2 := by
    rw [show massAtLevel r p m v = _ from ref_norm r p y he]
    linarith [hy'.1,norm_sub_norm_le (intoOne r p y) x,norm_sub_rev x (intoOne r p y)]
  have md : massAtLevel r p m (v - refAt r p z m) ≤ 2/64 := by
    rw [massAtLevel,← realized_norm,map_sub,ref_eq r p z (SimpleAt.later r p hz' nj),
      show realizeAt r p m v = _ from ref_eq r p y he]
    have tri := dist_triangle (intoOne r p y) x (intoOne r p z)
    simp only [dist_eq_norm] at tri
    linarith [hy'.1,norm_sub_rev x (intoOne r p y)]
  have pu : 1-1/64 < pay r p m (refAt r p u m) w := by
    unfold w
    rw [restricted_pay r p m _ (ref_in r p u m),ref_eq r p u (SimpleAt.later r p hu' nj)]
    exact hf'
  have hdef : defect r p (n+1) z u m v w ≤ 1/2 := by
    unfold defect
    linarith [mul_le_mul_of_nonneg_left mv (rate_pos (n+1)).le]
  have cheap : (reserve r (n+1) - reserve r m) * massAtLevel r p m v ≤ a/4 := by
    have e := mul_le_mul_of_nonneg_right (sub_le_self (reserve r (n+1)) (reserve_pos r m).le)
      (mass_pos r p m v)
    have e' := mul_le_mul_of_nonneg_left mv (reserve_pos r (n+1)).le
    have f : 2 * reserve r (n+1) ≤ a/4 := reserve_small r p n
    linarith
  obtain ⟨q,hq,hbound,hpay⟩ := hh
  have hd := (r.a m).state.dvd _ hq
  refine ⟨a,m,intoOne r p y,q,ha,ht,hy'.2,hq,(direct_poly_bound r p hq).trans
    (hbound.trans (by linarith [reserve_pos r m])),?_⟩
  have hp := (paired_cut r p m).poly (acts_inside r p m) (dual_inside r p m) hd
  have eq : pay r p m v (aeval (dualCut r p m) q w) =
      pay r p m (aeval (p m).a q v) w := by rw [pay,pay,hp.exchange hv hw]
  have ey : intoOne r p y = realizeAt r p m v := (ref_eq r p y he).symm
  rw [eq,show w = restricted r p m φ from rfl,
    restricted_pay r p m _ (inside_poly (acts_inside r p m) q hv)] at hpay
  rw [ey,direct,poly_on_steps r p le_rfl (acts_inside r p m) (paired_cut r p m) q hv,base]
  linarith [mul_le_mul_of_nonneg_left hdef ha.le]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
