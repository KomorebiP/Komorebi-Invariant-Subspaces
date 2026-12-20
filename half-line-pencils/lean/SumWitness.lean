module
public import BoundedWitness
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


theorem excess_lower (n : ℕ) {z v : Space} (hz : Inside (widthAt r p n) z)
    (hv : Inside (widthAt r p n) v) (hb : ‖v‖ ≤ 1) (M : ℝ) :
    ‖form (patch r p n v) (vec (patch r p n z))‖ ≤
      excess r p n z M + M * massAtLevel r p n v := by
  have h := grid_abs r p n (fromOne (vec (patch r p n z))) hv
  rw [grid_patch r p n hz] at h
  apply h.trans
  rw [excess,massAtLevel,mul_left_comm M,← mul_add,size₁,show M * (∑ i ∈ Finset.range (widthAt r p n), ‖v i‖) = _ from Finset.mul_sum _ _ _,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  apply Finset.sum_le_sum
  intro i _
  have e := mul_le_mul_of_nonneg_left (le_max_left (‖z i‖ - M) (0:ℝ)) (norm_nonneg (v i))
  have u := mul_le_of_le_one_left (le_max_right (‖z i‖ - M) (0:ℝ)) ((v.norm_coe_le_norm i).trans hb)
  linarith

theorem short_upper (n : ℕ) (a : OneSpace) (φ : Row) (z : spanSteps r p)
    (h : SimpleAt r p n z.val) :
    shortfall r p n (refAt r p z n) ‖φ‖ (grid r p n (fromOne a + fromRow φ)) ≤
      ‖a - intoOne r p z‖ := by
  refine le_trans ?_ (grid_contraction r p n (a-intoOne r p z))
  have eq : grid r p n (fromOne (a-intoOne r p z)) =
      grid r p n (fromOne a) - refAt r p z n := by
    rw [← grid_ref r p z h]
    ext i
    rw [BoundedContinuousFunction.sub_apply,grid_at,grid_at,grid_at]
    split
    · rw [show fromOne (a-intoOne r p z) = fromOne a - fromOne (intoOne r p z) from
        LinearMap.ext fun y => map_sub (form y) _ _,LinearMap.sub_apply,mul_sub]
    · rw [sub_zero]
  rw [eq,grid_add,grid_row]
  apply mul_le_mul_of_nonneg_left _ (rate_pos n).le
  apply Finset.sum_le_sum
  intro i _
  rw [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply]
  apply max_le _ (norm_nonneg _)
  have f := ((restricted r p n φ).norm_coe_le_norm i).trans (restricted_norm r p n φ)
  have g := norm_sub_norm_le (refAt r p z n i) (grid r p n (fromOne a) i)
  rw [norm_sub_rev] at g
  have k := norm_sub_norm_le (grid r p n (fromOne a) i)
    (grid r p n (fromOne a) i + restricted r p n φ i)
  rw [← sub_sub,sub_self,zero_sub,norm_neg] at k
  linarith

theorem sum_witness {x : Probe} (h : SumProbe x) (hx : x ≠ 0) :
    Witness r p (fun j => grid r p j x) := by
  by_cases hb : BddAbove (Set.range fun q : ℕ × ℕ => ‖grid r p q.1 x q.2‖)
  · exact bounded_witness r p h hx hb
  obtain ⟨a,φ,rfl⟩ := h
  obtain ⟨n,i,hi⟩ : ∃ n i, 2*‖φ‖+2 < ‖grid r p n (fromOne a + fromRow φ) i‖ := by
    by_contra! hn
    exact hb ⟨2*‖φ‖+2,by rintro _ ⟨⟨n,i⟩,rfl⟩; exact hn n i⟩
  have hi' : i < widthAt r p n := by
    by_contra hn
    rw [grid_in r p n _ i (le_of_not_gt hn),norm_zero] at hi
    linarith [norm_nonneg φ]
  have hp := rate_pos n
  obtain ⟨z,hz⟩ := close_step r p a (show 0 < rate n/32 by positivity)
  let u := patch r p n (atom i)
  have un : ‖vec u‖ = rate n := atom_mass r p n hi'
  have ub : ‖form u‖ ≤ 1 := (form_patch r p n _).trans (Cut.atom_bound _)
  have he : rate n + ‖φ‖ * rate n ≤ ‖form u (intoOne r p z)‖ := by
    have f := grid_atom r p n (fromOne a + fromRow φ) hi'
    change ‖form u a + φ (vec u)‖ = _ at f
    have e := ((form u).le_opNorm (a - intoOne r p z)).trans
      (mul_le_of_le_one_left (norm_nonneg _) ub)
    rw [map_sub] at e
    have g := φ.le_opNorm (vec u)
    rw [un] at g
    linarith [norm_add_le (form u a) (φ (vec u)),norm_sub_norm_le (form u a)
      (form u (intoOne r p z)),mul_lt_mul_of_pos_left hi hp]
  let f := tiles r p n (atom i)
  refine short_witness r p _ z ‖φ‖ (norm_nonneg _) hp ?_
  filter_upwards [ref_late r p z,ref_late r p f] with j hz' hf
  refine ⟨?_,(short_upper r p j a φ z hz'.1).trans hz.le⟩
  have e := excess_lower r p j (ref_in r p z j) (ref_in r p f j)
    ((ref_bound r p f hf.1).trans ub) ‖φ‖
  rw [ref_patch r p z hz'.1,ref_patch r p f hf.1,ref_norm r p f hf.1] at e
  change ‖form u (intoOne r p z)‖ ≤ _ + ‖φ‖ * ‖vec u‖ at e
  rw [un] at e
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
