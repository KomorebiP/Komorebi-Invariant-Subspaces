module
public import VisibleBlocks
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

def refAt (x : spanSteps r p) (n : ℕ) := sample r p n x.val

theorem ref_in (x : spanSteps r p) (n : ℕ) : Inside (widthAt r p n) (refAt r p x n) :=
  sample_inside r p n x.val

theorem ref_eq (x : spanSteps r p) {n : ℕ} (h : SimpleAt r p n x.val) :
    realizeAt r p n (refAt r p x n) = intoOne r p x := by
  apply congrArg (intoOne r p)
  apply Subtype.ext
  change stepFunction r p n (sample r p n x.val) = x.val
  obtain ⟨v,hv,e⟩ := h
  rw [← e,sample_step r p n hv]

theorem ref_copy (x : spanSteps r p) {n : ℕ} (h : SimpleAt r p n x.val) :
    refAt r p x (n+1) = copyAt r p n (refAt r p x n) := by
  obtain ⟨v,hv,e⟩ := h
  rw [refAt,refAt,← e,sample_step r p n hv]
  conv_lhs => rw [← copy_step r p n hv]
  exact sample_step r p _ (copy_inside r p n hv)

theorem ref_norm (x : spanSteps r p) {n : ℕ} (h : SimpleAt r p n x.val) :
    massAtLevel r p n (refAt r p x n) = ‖intoOne r p x‖ := by
  rw [← ref_eq r p x h,realized_norm]
  rfl

theorem ref_late (x : spanSteps r p) :
    ∀ᶠ j in atTop, SimpleAt r p j x.val ∧
      capped r p j (refAt r p x j) (lowerLevel j) ≤ 1/4 := by
  obtain ⟨m,hm⟩ := (show Dyadic r p x.val from x.property)
  have lim : Tendsto lowerLevel atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have ht := lim.const_mul (rate m * (widthAt r p m : ℝ))
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop m,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with j hj he
  refine ⟨SimpleAt.later r p hm hj,?_⟩
  have e (b : ℝ) (hb : 0 ≤ b) :
      capped r p j (refAt r p x j) b = capped r p m (refAt r p x m) b := by
    clear he
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [ref_copy r p x (SimpleAt.later r p hm hj),
        capped_copy r p j (ref_in r p x j) hb,ih]
  rw [e _ (positive_lower j).le]
  exact (capped_le r p m _ _).trans he.le

def defect (n : ℕ) (z u : spanSteps r p) (j : ℕ) (v w : Space) : ℝ :=
  4 * massAtLevel r p j (v-refAt r p z j) +
  4 * (1-pay r p j (refAt r p u j) w) + rate n * massAtLevel r p j v

theorem defect_step (n : ℕ) (z u : spanSteps r p) {j : ℕ}
    (hz : SimpleAt r p j z.val) (hu : SimpleAt r p j u.val) (v w : Space) :
    (defect r p n z u j (child r p j 0 v) (child r p j 0 w) +
      defect r p n z u j (child r p j (p j).link.H v) (child r p j (p j).link.H w))/2 ≤
        defect r p n z u (j+1) v w := by
  have e := mass_children r p j (v-refAt r p z (j+1))
  rw [child_sub,child_sub,ref_copy r p z hz,child_copy r p j (ref_in r p z j) _ (.inl rfl),
    child_copy r p j (ref_in r p z j) _ (.inr rfl)] at e
  have he := Joined.average r p (copy_joined r p j (ref_in r p u j)) w
  rw [← ref_copy r p u hu,pay_symm r p (j+1),pay_symm r p j (child r p j 0 w),
    pay_symm r p j (child r p j (p j).link.H w)] at he
  rw [← ref_copy r p z hz] at e
  have m := mul_le_mul_of_nonneg_left (mass_children r p j v) (rate_pos n).le
  unfold defect
  linarith

theorem pay_unit (n : ℕ) {u w : Space} (hu : massAtLevel r p n u ≤ 1) (hw : ‖w‖ ≤ 1) :
    pay r p n u w ≤ 1 :=
  (pay_bound r p n u w (fun i _ => (w.norm_coe_le_norm i).trans hw)).trans (by simpa using hu)

theorem defect_ok (n : ℕ) (hn : 1 ≤ n) (z u : spanSteps r p)
    (hz : SimpleAt r p n z.val) (hu : SimpleAt r p n u.val)
    (zh : 3/4 < ‖intoOne r p z‖) (uh : ‖intoOne r p u‖ ≤ 1)
    (hc : capped r p n (refAt r p z n) (lowerLevel n) ≤ 1/4)
    {v w : Space} (hv : Inside (widthAt r p (n+1)) v) (hw : ‖w‖ ≤ 1)
    (h : defect r p (n+1) z u (n+1) v w < 1) :
    (⇑v,⇑w) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n) := by
  have hz' := zh.trans_eq (ref_norm r p z hz).symm
  have hu' := (ref_norm r p u hu).trans_le uh
  have hu1 := (ref_norm r p u (SimpleAt.later r p hu (Nat.le_succ n))).trans_le uh
  have he := pay_unit r p (n+1) hu1 hw
  have hv' := mul_nonneg (rate_pos (n+1)).le (mass_pos r p (n+1) v)
  have e := mass_pos r p (n+1) (v-refAt r p z (n+1))
  unfold defect at h
  refine mass_box r p n hv hw (by linarith) (visible_left r p n hz' hc ?_)
    (visible_right r p n hn hu' ?_)
  · have hm := mass_children r p n (v-refAt r p z (n+1))
    have h' := mass_pos r p n (child r p n (p n).link.H (v-refAt r p z (n+1)))
    have eq : child r p n 0 (v-refAt r p z (n+1)) = child r p n 0 v - refAt r p z n := by
      rw [child_sub,ref_copy r p z hz,child_copy r p n (ref_in r p z n) _ (.inl rfl)]
    rw [eq] at hm
    linarith
  · have avg := Joined.average r p (copy_joined r p n (ref_in r p u n)) w
    rw [← ref_copy r p u hu,pay_symm r p (n+1),pay_symm r p n (child r p n 0 w),
      pay_symm r p n (child r p n (p n).link.H w)] at avg
    linarith [pay_unit r p n hu' ((child_bound r p n 0 w).trans hw)]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
