module
public import ModelMoments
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

theorem double_sum (hh : 0 < H) (g : Functional) :
    HasSum (fun j => ‖doubleRow H g j‖) ‖g‖ := by
  let z := ‖g‖/2
  have e : (fun j => ‖doubleRow H g j‖) =
      fun j => (if j=0 then z else 0) + if j=H then z else 0 := by
    funext j
    have a : ‖(1/2:ℂ) • g‖ = z := by
      rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
      unfold z;ring
    by_cases h0 : j = 0
    · subst j
      simp [doubleRow,hh.ne];simpa only [one_div] using a
    by_cases h1 : j = H
    · simp [doubleRow,h1,hh.ne'];simpa only [one_div] using a
    · simp [doubleRow,h0,h1]
  rw [e]
  have h := (hasSum_ite_eq (0:ℕ) z).add (hasSum_ite_eq H z)
  rwa [show z+z=‖g‖ by unfold z;ring] at h

theorem row_norm_bound (hh : 0 < H) {g : Functional} {f : ℕ → Functional}
    (close : CloseRows f (doubleRow H g) ξ)
    {x : Space} {z : ℂ} (h : HasSum (fun j => f j (chunk d x j)) z) :
    ‖z‖ ≤ (‖g‖+ξ)*‖x‖ := by
  have base := (double_sum hh g).add close.1.hasSum
  have maj := base.mul_right ‖x‖
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl ‖g‖) close.2.le) (norm_nonneg x))
  refine le_of_tendsto_of_tendsto h.tendsto_sum_nat.norm maj.tendsto_sum_nat (Eventually.of_forall ?_)
  intro S
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have e : ‖f j‖ ≤ ‖doubleRow H g j‖ + ‖f j - doubleRow H g j‖ :=
    (norm_le_norm_sub_add (f j) (doubleRow H g j)).trans_eq (add_comm _ _)
  exact ((f j).le_opNorm _).trans (mul_le_mul e (part_bound x d j) (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))

variable {s y : State Ω} {n : ℕ} (v : Visit n s y)

theorem row_growth : ‖y.o.ψ‖ ≤ ‖s.o.ψ‖ + v.selection.ξ := by
  have hξ := v.selection.poly.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := next_row v.link.step v.link.hC v.link.hη x
  have e : y.o.ψ x = (nextModel v.link.step v.link.hC v.link.hη).ψ x :=
    congrArg (fun o : Old Ω => o.ψ x) v.link.same
  rw [e]
  refine (row_norm_bound v.height v.link.step.close h).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add
    (base_norm v.link.c v.link.hρ s.o.ψ _ v.link.step.data.prev) le_rfl) (norm_nonneg _)

theorem theta_le (s : State Ω) (n : ℕ) : θ s n ≤ (1/2:ℝ)^n := by
  have le : s.margin/256 ≤ 1 := by linarith [s.cap]
  exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (1/4:ℝ)^n) le).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

end Budget

end Block
end Krylov
end TQ.Bands
end
