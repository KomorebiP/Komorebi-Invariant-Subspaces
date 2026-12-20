module
public import ReverseVisibility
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


theorem price_unit (m : ℕ) (v w : Space) (hw : ‖w‖ ≤ 1) :
    price r p m w v ≤ massAtLevel r p m v := by
  unfold price massAtLevel
  rw [Descent.symmetric]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  let d := widthAt r p m
  obtain ⟨π,hπ⟩ := Descent.best (head v d) (head w d)
  refine hπ.le.trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i : Fin d => fun _ =>
    mul_le_of_le_one_right (norm_nonneg (v i.val)) ((w.norm_coe_le_norm (π i).val).trans hw))).trans ?_
  exact le_of_eq (Fin.sum_univ_eq_sum_range (fun i => ‖v i‖) d)

theorem reverse_gain (hzero : 0 ∈ (r.a 0).state.family) (n : ℕ) (hn : 1 ≤ n)
    (z u : spanSteps r p) (hz : SimpleAt r p n z.val) (hu : SimpleAt r p n u.val)
    (zh : 3/4 < ‖intoOne r p z‖) (uh : ‖intoOne r p u‖ ≤ 1)
    (hc : capped r p n (refAt r p z n) (lowerLevel n) ≤ 1/4)
    (w v : Space) (hw : Inside (widthAt r p (n+1)) w)
    (hv : Inside (widthAt r p (n+1)) v) (hw' : ‖w‖ ≤ 1) :
    jointGain r p (n+1) w v 1 (rate (n+1)*(p n).μ*(1 - defect r p (n+1) z u (n+1) v w)) := by
  have ha := mul_pos (rate_pos (n+1)) (p n).positive
  by_cases h : defect r p (n+1) z u (n+1) v w < 1
  · have he := reverse_ok r p n hn z u hz hu zh uh hc hv hw' h
    have hs := joint_leaf r p n hw hv he
    refine jointGain_reduce r p hs le_rfl (mul_le_of_le_one_right ha.le ?_)
    have e := pay_unit r p (n+1)
      ((ref_norm r p u (SimpleAt.later r p hu (Nat.le_succ n))).trans_le uh) hw'
    unfold defect
    linarith [mass_pos r p (n+1) (v-refAt r p z (n+1)),
      mul_nonneg (rate_pos (n+1)).le (mass_pos r p (n+1) v)]
  · refine ⟨0,family_later r p (Nat.zero_le _) hzero,by simp,by simp,?_⟩
    simpa [pay] using mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt h))

theorem reverse_positive (hzero : 0 ∈ (r.a 0).state.family)
    (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (hx : ‖x‖ = 1) (hf : ‖φ‖ = 1) :
    ∃ (a : ℝ) (m : ℕ) (y : OneSpace) (q : ℂ[X]), 0 < a ∧
      reserve r m < a/16 ∧ ‖x-y‖ < a/32 ∧ q ∈ (r.a m).state.family ∧
      ‖aeval (reverseOp r p m) q‖ ≤ 2 ∧ a/4 ≤ (φ (aeval (reverseOp r p m) q y)).re := by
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
  have hh : jointGain r p m w v (1 + (reserve r (n+1) - reserve r m))
      (a * (1-defect r p (n+1) z u m v w) -
        (reserve r (n+1) - reserve r m)*price r p m w v) :=
    jointGain_induction r p (n+1) a ha (fun j w v => defect r p (n+1) z u j v w)
      (fun w => ‖w‖ ≤ 1) (fun j k w hw => (child_bound r p j k w).trans hw)
      (reverse_gain r p hzero n hn z u hz' hu' zh hu hc)
      (fun j hj w v => defect_step r p (n+1) z u
        (SimpleAt.later r p hz' (Nat.le_of_succ_le hj)) (SimpleAt.later r p hu' (Nat.le_of_succ_le hj)) v w)
      hm hw hv hw'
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
  have price_le := (price_unit r p m v w hw').trans mv
  have cheap : (reserve r (n+1) - reserve r m) * price r p m w v ≤ a/4 := by
    have e := mul_le_mul_of_nonneg_right (sub_le_self (reserve r (n+1)) (reserve_pos r m).le)
      (price_nonneg r p m w v)
    have e' := mul_le_mul_of_nonneg_left price_le (reserve_pos r (n+1)).le
    have f : 2 * reserve r (n+1) ≤ a/4 := reserve_small r p n
    linarith
  obtain ⟨q,hq,hbound,_,hpay⟩ := hh
  have hd := (r.a m).state.dvd _ hq
  refine ⟨a,m,intoOne r p y,q,ha,ht,hy'.2,hq,(lift_poly_bound r p (dual_inside r p m) (acts_inside r p m) (paired_cut r p m).symm hd).trans
    (hbound.trans (by linarith [reserve_pos r m])),?_⟩
  have ey : intoOne r p y = realizeAt r p m v := (ref_eq r p y he).symm
  rw [pay_symm r p m w,show w = restricted r p m φ from rfl,
    restricted_pay r p m _ (inside_poly (dual_inside r p m) q hv)] at hpay
  rw [ey,reverseOp,poly_on_steps r p le_rfl (dual_inside r p m) (paired_cut r p m).symm q hv,base]
  linarith [mul_le_mul_of_nonneg_left hdef ha.le]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
