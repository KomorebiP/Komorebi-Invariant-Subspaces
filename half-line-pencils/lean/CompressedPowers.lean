module
public import BoundedModel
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


namespace Budget
variable {o : Old Ω} {c : Cut}

theorem cut_depends (hm : c.massAt = mass o.l o.p 0) (hρ : 0 < ρ)
    {x y : Space} (he : ∀ i < c.m, x i = y i) :
    (c.basis hρ).step c.m x = (c.basis hρ).step c.m y := by
  ext i
  have f (z : Space) := c.power_entry hρ hm 1 (by omega) z i
  simp only [pow_one] at f
  rw [f,f]
  refine Finset.sum_congr rfl fun j hj => ?_
  have eq : c.U.apply x j = c.U.apply y j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < c.m
    · rw [he _ hk]
    · rw [c.right j (by have := Finset.mem_range.mp hj;omega) k (by omega),zero_mul,zero_mul]
  rw [eq]

theorem cut_pow (hp : c.P = o.P) (hu : c.U = o.U) (hm : c.massAt = mass o.l o.p 0)
    (hρ : 0 < ρ) {k : ℕ} (hk : 0 < k) (x : Space) (i : ℕ) :
    ((c.basis hρ).step c.m ^ k) x i =
      if i < c.m then (operator o ^ k) x i else 0 := by
  have e (i : ℕ) (y : Space) :
      (c.basis hρ).step c.m y i = if i < c.m then operator o y i else 0 := by
    rw [cut_entry o hp hu hm,represents o y]
  induction k, hk using Nat.le_induction generalizing i with
  | base => rw [pow_one,pow_one];exact e _ _
  | succ k _ ih =>
    have eq : (c.basis hρ).step c.m (((c.basis hρ).step c.m ^ k) x) =
        (c.basis hρ).step c.m ((operator o ^ k) x) := by
      apply cut_depends hm hρ
      intro j hj
      rw [ih j,ite_eq_left hj]
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,eq,e]

theorem norm_cut_pow (hp : c.P = o.P) (hu : c.U = o.U) (hm : c.massAt = mass o.l o.p 0)
    (hρ : 0 < ρ) (k : ℕ) :
    ‖(c.basis hρ).step c.m ^ k‖ ≤ ‖operator o ^ k‖ := by
  by_cases hk : k = 0
  · simp [hk]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  rw [cut_pow hp hu hm hρ (by omega : 0 < k)]
  split
  · exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      ((operator o ^ k).le_opNorm _)
  · rw [norm_zero];positivity

theorem Selection.small_power {s : State Ω} {n : ℕ} (a : Selection s n) :
    ‖operator s.o ^ a.k‖ ≤ rate n ^ a.k / 2 := by
  have hr := rate_pos n
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  obtain ⟨c,hi,hp,hu,hm⟩ := at_cut s.o i
  have bd := (a.common c hp hu hm one_pos (le_refl c.m)).2.2.1
  have e := cut_pow hp hu hm one_pos a.one x i
  rw [ite_eq_left hi] at e
  rw [← e]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
    ((((c.basis one_pos).step c.m ^ a.k).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right bd (norm_nonneg _)))

end Budget

end Block
end Krylov
end TQ.Bands
end
