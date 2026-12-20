module
public import GainInduction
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

theorem child_copy (n : ℕ) {x : Space} (h : Inside (widthAt r p n) x)
    (j : ℕ) (hj : j = 0 ∨ j = (p n).link.H) :
    child r p n j (copyAt r p n x) = x := by
  ext i
  by_cases hi : i < widthAt r p n
  · rw [child_at r p n j _ hi]
    rcases hj with rfl|rfl
    · rw [zero_mul,zero_add];exact dup_even r p n x hi
    · exact dup_odd r p n x hi
  exact (child_in r p n j _ i (le_of_not_gt hi)).trans (h i (le_of_not_gt hi)).symm

def capped (n : ℕ) (x : Space) (b : ℝ) :=
  rate n * ∑ i ∈ Finset.range (widthAt r p n), min ‖x i‖ b

theorem capped_copy (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x) {b : ℝ} (hb : 0 ≤ b) :
    capped r p (n+1) (copyAt r p n x) b = capped r p n x b := by
  have h := copy_joined r p n hx
  rw [capped,capped,← Finset.sum_subset (kept_subset r p n)
    (f := fun i => min ‖copyAt r p n x i‖ b)
    (fun i _ hi => by rw [h.2.2 i hi,norm_zero,min_eq_left hb]),kept_sum]
  have e : (∑ i ∈ Finset.range (widthAt r p n), min ‖copyAt r p n x i‖ b) =
      ∑ i ∈ Finset.range (widthAt r p n), min ‖x i‖ b := Finset.sum_congr rfl fun i hi => by
    rw [h.1 _ (Finset.mem_range.mp hi)]
  have e' : (∑ i ∈ Finset.range (widthAt r p n), min ‖copyAt r p n x (offset r p n+i)‖ b) =
      ∑ i ∈ Finset.range (widthAt r p n), min ‖x i‖ b := Finset.sum_congr rfl fun i hi => by
    rw [h.2.1 _ (Finset.mem_range.mp hi)]
  rw [e,e',rate,rate,pow_succ]
  ring

theorem capped_le (n : ℕ) (x : Space) (b : ℝ) :
    capped r p n x b ≤ rate n * (widthAt r p n) * b := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  simpa using Finset.sum_le_sum (s := Finset.range (widthAt r p n))
    (fun i _ => min_le_right ‖x i‖ b)

theorem visible_left (n : ℕ) {v z : Space}
    (hz : 3/4 < massAtLevel r p n z) (hc : capped r p n z (lowerLevel n) ≤ 1/4)
    (h : massAtLevel r p n (child r p n 0 v - z) < 1/2) :
    ⇑v ∈ visible (Finset.range (p n).link.d) (lowerLevel n) := by
  by_contra hn
  have le (i : ℕ) (hi : i < widthAt r p n) : ‖child r p n 0 v i‖ ≤ lowerLevel n := by
    rw [child_at r p n 0 v hi,zero_mul,zero_add]
    apply le_of_not_gt
    exact fun e => hn (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (hi.trans (p n).link.step.data.larger),e.le⟩⟩)
  have he : massAtLevel r p n z ≤ massAtLevel r p n (child r p n 0 v - z) +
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

theorem visible_right (n : ℕ) {w u : Space} (hn : 1 ≤ n)
    (hu : massAtLevel r p n u ≤ 1)
    (h : 1/2 < pay r p n u (child r p n (p n).link.H w)) :
    ⇑w ∈ visible (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) := by
  by_contra no
  have e : lowerLevel n ≤ 1/2 := by
    have le : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold lowerLevel
    gcongr
    linarith
  have hh : pay r p n u (child r p n (p n).link.H w) ≤ 1/2 * massAtLevel r p n u := by
    apply pay_bound
    intro i hi
    rw [child_at r p n _ _ hi]
    refine le_trans (le_of_not_gt (fun h' => no ?_)) e
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (hi.trans (p n).link.step.data.larger),rfl⟩,h'.le⟩⟩
  linarith

theorem mass_box (n : ℕ) {v w : Space} (hv : Inside (widthAt r p (n+1)) v) (hw : ‖w‖ ≤ 1)
    (he : rate (n+1) * massAtLevel r p (n+1) v ≤ 1)
    (hl : ⇑v ∈ visible (Finset.range (p n).link.d) (lowerLevel n))
    (hr : ⇑w ∈ visible (finalBlock (p n).link.H (p n).link.d) (lowerLevel n)) :
    (⇑v,⇑w) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n) := by
  have e : size₁ (widthAt r p (n+1)) v ≤ upperLevel n := by
    rw [massAtLevel,← mul_assoc,rate,← pow_add,div_pow,one_pow,one_div,inv_mul_le_iff₀
      (by positivity : (0:ℝ) < 2^(n+1+(n+1))),mul_one] at he
    rwa [upperLevel,two_mul]
  have u : 1 ≤ upperLevel n := one_le_pow₀ (by norm_num)
  refine ⟨⟨⟨?_,hl⟩,⟨?_,hr⟩⟩,Set.mem_iInter.mpr ?_⟩
  · intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (v.norm_coe_le_norm i).trans (hv.norm.trans e)
  · intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (w.norm_coe_le_norm i).trans (hw.trans u)
  intro m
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

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
