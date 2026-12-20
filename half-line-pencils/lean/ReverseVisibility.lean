module
public import JointDescent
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


theorem mass_last (n : ℕ) {v z : Space}
    (hz : 3/4 < massAtLevel r p n z) (hc : capped r p n z (lowerLevel n) ≤ 1/4)
    (h : massAtLevel r p n (child r p n (p n).link.H v - z) < 1/2) :
    ⇑v ∈ visible (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) := by
  by_contra hn
  have le (i : ℕ) (hi : i < widthAt r p n) : ‖child r p n (p n).link.H v i‖ ≤ lowerLevel n := by
    rw [child_at r p n _ v hi]
    apply le_of_not_gt
    exact fun e => hn (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (hi.trans (p n).link.step.data.larger),rfl⟩,e.le⟩⟩)
  have he : massAtLevel r p n z ≤ massAtLevel r p n (child r p n (p n).link.H v - z) +
      capped r p n z (lowerLevel n) := by
    rw [massAtLevel,massAtLevel,capped,← mul_add,size₁,size₁,← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
    apply Finset.sum_le_sum
    intro i hi
    rw [BoundedContinuousFunction.sub_apply]
    rcases le_total ‖z i‖ (lowerLevel n) with h'|h'
    · rw [min_eq_left h'];exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [min_eq_right h',norm_sub_rev]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (le i (Finset.mem_range.mp hi)))
  linarith

theorem pay_first (n : ℕ) {w u : Space} (hn : 1 ≤ n)
    (hu : massAtLevel r p n u ≤ 1)
    (h : 1/2 < pay r p n u (child r p n 0 w)) :
    ⇑w ∈ visible (Finset.range (p n).link.d) (lowerLevel n) := by
  by_contra no
  have e : lowerLevel n ≤ 1/2 := by
    have le : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold lowerLevel
    gcongr
    linarith
  have hh : pay r p n u (child r p n 0 w) ≤ 1/2 * massAtLevel r p n u := by
    apply pay_bound
    intro i hi
    rw [child_at r p n _ _ hi,zero_mul,zero_add]
    refine le_trans (le_of_not_gt (fun h' => no ?_)) e
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (hi.trans (p n).link.step.data.larger),h'.le⟩⟩
  linarith

theorem reverse_box (n : ℕ) {v w : Space} (hv : Inside (widthAt r p (n+1)) v) (hw : ‖w‖ ≤ 1)
    (he : rate (n+1) * massAtLevel r p (n+1) v ≤ 1)
    (hl : ⇑w ∈ visible (Finset.range (p n).link.d) (lowerLevel n))
    (hr : ⇑v ∈ visible (finalBlock (p n).link.H (p n).link.d) (lowerLevel n)) :
    (⇑w,⇑v) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n) := by
  have e : size₁ (widthAt r p (n+1)) v ≤ upperLevel n := by
    rw [massAtLevel,← mul_assoc,rate,← pow_add,div_pow,one_pow,one_div,inv_mul_le_iff₀
      (by positivity : (0:ℝ) < 2^(n+1+(n+1))),mul_one] at he
    rwa [upperLevel,two_mul]
  have u : 1 ≤ upperLevel n := one_le_pow₀ (by norm_num)
  refine ⟨⟨⟨?_,hl⟩,⟨?_,hr⟩⟩,Set.mem_iInter.mpr ?_⟩
  · intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (w.norm_coe_le_norm i).trans (hw.trans u)
  · intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (v.norm_coe_le_norm i).trans (hv.norm.trans e)
  intro m
  change Descent.matching (head w m) (head v m) ≤ _
  rw [Descent.symmetric]
  obtain ⟨π,hπ⟩ := Descent.best (head v m) (head w m)
  refine hπ.le.trans (le_trans ?_ e)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i : Fin m => fun _ =>
    mul_le_of_le_one_right (norm_nonneg (v i.val)) ((w.norm_coe_le_norm (π i).val).trans hw))).trans ?_
  rw [show (∑ i : Fin m, ‖v i.val‖) = ∑ i ∈ Finset.range m, ‖v i‖ from
    Fin.sum_univ_eq_sum_range (fun i => ‖v i‖) m]
  rcases le_total m (widthAt r p (n+1)) with h|h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => norm_nonneg _)
  · exact le_of_eq (Finset.sum_subset (Finset.range_mono h) (fun i _ hi => by
      rw [hv i (not_lt.mp (mt Finset.mem_range.mpr hi)),norm_zero])).symm

theorem reverse_ok (n : ℕ) (hn : 1 ≤ n) (z u : spanSteps r p)
    (hz : SimpleAt r p n z.val) (hu : SimpleAt r p n u.val)
    (zh : 3/4 < ‖intoOne r p z‖) (uh : ‖intoOne r p u‖ ≤ 1)
    (hc : capped r p n (refAt r p z n) (lowerLevel n) ≤ 1/4)
    {v w : Space} (hv : Inside (widthAt r p (n+1)) v) (hw : ‖w‖ ≤ 1)
    (h : defect r p (n+1) z u (n+1) v w < 1) :
    (⇑w,⇑v) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n) := by
  have hz' := zh.trans_eq (ref_norm r p z hz).symm
  have hu' := (ref_norm r p u hu).trans_le uh
  have hu1 := (ref_norm r p u (SimpleAt.later r p hu (Nat.le_succ n))).trans_le uh
  have he := pay_unit r p (n+1) hu1 hw
  have hv' := mul_nonneg (rate_pos (n+1)).le (mass_pos r p (n+1) v)
  have e := mass_pos r p (n+1) (v-refAt r p z (n+1))
  unfold defect at h
  refine reverse_box r p n hv hw (by linarith) (pay_first r p n hn hu' ?_)
    (mass_last r p n hz' hc ?_)
  swap
  · have hm := mass_children r p n (v-refAt r p z (n+1))
    have h' := mass_pos r p n (child r p n 0 (v-refAt r p z (n+1)))
    have eq : child r p n (p n).link.H (v-refAt r p z (n+1)) = child r p n (p n).link.H v - refAt r p z n := by
      rw [child_sub,ref_copy r p z hz,child_copy r p n (ref_in r p z n) _ (.inr rfl)]
    rw [eq] at hm
    linarith
  · have avg := Joined.average r p (copy_joined r p n (ref_in r p u n)) w
    rw [← ref_copy r p u hu,pay_symm r p (n+1),pay_symm r p n (child r p n 0 w),
      pay_symm r p n (child r p n (p n).link.H w)] at avg
    linarith [pay_unit r p n hu' ((child_bound r p n (p n).link.H w).trans hw)]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
