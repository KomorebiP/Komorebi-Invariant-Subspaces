module
public import LiftPowers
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


theorem tight_adjacent (n : ℕ) :
    ‖(p (n+1)).a - advance r p n (p n).a‖ ≤ (p n).selection.ξ := by
  rw [cut_of_model r p (n+1),advance,← mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (chop_norm _)).trans
    (p n).first.le)

theorem tight_adjacent_dual (n : ℕ) :
    ‖dualCut r p (n+1) - advance r p n (dualCut r p n)‖ ≤ (p n).selection.ξ := by
  rw [full_dual,dualCut,flip_sub]
  have hp := (p n).selection.poly.1.le
  apply flip_norm hp
  intro j
  obtain ⟨b,hb,_,hc⟩ := (p n).link.bounds.1
  have he := (represents (r.a (n+1)).state.o).sub (repeat_acts (p n).a (p n).link.d)
  refine le_trans ?_ ((hc.2 j (widthAt r p (n+1))).trans
    hb.le)
  apply Finset.sum_le_sum
  intro i hi
  rw [cut_of_model r p (n+1),advance,sub_apply,BoundedContinuousFunction.sub_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,chop_at,chop_at,ite_eq_left (Finset.mem_range.mp hi),
    ite_eq_left (Finset.mem_range.mp hi)]
  exact le_of_eq (congrArg norm (congrFun (he (atom j)) i))

theorem tight_tower_gap {n m : ℕ} (h : n+1 ≤ m) :
    ‖tower r p (n+1) (p (n+1)).a m - tower r p n (p n).a m‖ ≤ (p n).selection.ξ := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [base,raise_at r p le_rfl,base]
    exact tight_adjacent r p n
  | succ m h ih =>
    rw [raise_at r p h,raise_at r p (Nat.le_of_succ_le h),← advance_sub]
    exact (advance_norm r p m _).trans ih

theorem tight_tower_dual_gap {n m : ℕ} (h : n+1 ≤ m) :
    ‖tower r p (n+1) (dualCut r p (n+1)) m - tower r p n (dualCut r p n) m‖ ≤ (p n).selection.ξ := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [base,raise_at r p le_rfl,base]
    exact tight_adjacent_dual r p n
  | succ m h ih =>
    rw [raise_at r p h,raise_at r p (Nat.le_of_succ_le h),← advance_sub]
    exact (advance_norm r p m _).trans ih

theorem tight_mass_gap (n : ℕ) {f : ℝ → ℂ} (hf : Dyadic r p f) :
    (∫ t, ‖stageAct r p (n+1) f t - stageAct r p n f t‖) ≤
      (p n).selection.ξ * (∫ t, ‖f t‖) ∧
    (∫ t, ‖transAct r p (n+1) f t - transAct r p n f t‖) ≤
      (p n).selection.ξ * (∫ t, ‖f t‖) := by
  obtain ⟨m,hm⟩ := hf
  let l := max (n+1) m
  have h : n+1 ≤ l := le_max_left _ _
  have h' := Nat.le_of_succ_le h
  have hi := SimpleAt.later r p hm (le_max_right (n+1) m)
  have he := (paired_tower r p h (paired_cut r p (n+1))).sub
    (paired_tower r p h' (paired_cut r p n))
  rw [stageAct,stageAct,transAct,transAct,act_at r p h (acts_inside r p (n+1)) hi,
    act_at r p h' (acts_inside r p n) hi,act_at r p h (dual_inside r p (n+1)) hi,
    act_at r p h' (dual_inside r p n) hi]
  obtain ⟨x,hx,rfl⟩ := hi
  have hs : sample r p l (stepFunction r p (max (n+1) m) x) = x :=
    sample_step r p _ hx
  simp only [liftFn,hs]
  simp only [← Pi.sub_apply,← step_sub]
  exact ⟨paired_mass r p he (tight_tower_dual_gap r p h) hx,paired_mass r p he.symm (tight_tower_gap r p h) hx⟩

theorem tight_direct_step (n : ℕ) :
    ‖direct r p (n+1) - direct r p n‖ ≤ (p n).selection.ξ := by
  apply op_bound r p _ (p n).selection.poly.1.le
  intro x
  rw [sub_apply,direct,direct,lift_eq _ _ _ _ _ (paired_cut r p (n+1)),
    lift_eq _ _ _ _ _ (paired_cut r p n),← map_sub,into_norm,into_norm]
  exact (tight_mass_gap r p n x.property).1

theorem tight_reverse_step (n : ℕ) :
    ‖reverseOp r p (n+1) - reverseOp r p n‖ ≤ (p n).selection.ξ := by
  apply op_bound r p _ (p n).selection.poly.1.le
  intro x
  rw [sub_apply,reverseOp,reverseOp,lift_eq _ _ _ _ _ (paired_cut r p (n+1)).symm,
    lift_eq _ _ _ _ _ (paired_cut r p n).symm,← map_sub,into_norm,into_norm]
  exact (tight_mass_gap r p n x.property).2

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
