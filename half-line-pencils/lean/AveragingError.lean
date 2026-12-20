module
public import MatchingIntegral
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}


def residue (n : ℕ) (S : Duo) : Duo := S.diff (S.times (mean r p n))

theorem residue_bound (n : ℕ) {S : Duo} (h : S.Bound 2) : (residue r p n S).Bound 4 := by
  have e := h.times (mean_bound r p n)
  rw [residue,Duo.Bound,Duo.diff_A,Duo.diff_B]
  exact ⟨(norm_sub_le _ _).trans ((add_le_add h.1 e.1).trans (by norm_num)),
    (norm_sub_le _ _).trans ((add_le_add h.2 e.2).trans (by norm_num))⟩

theorem vanish_dense {S : ℕ → Op OneSpace} (h : ∀ n, ‖S n‖ ≤ 4)
    (e : ∀ n v, Inside (widthAt r p n) v → S n (realizeAt r p n v) = 0)
    (x : OneSpace) : Tendsto (fun n => S n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨f,hf⟩ := close_step r p x (show 0 < ε/4 by positivity)
  filter_upwards [ref_late r p f] with n hn
  have eq : S n (intoOne r p f) = 0 := by
    rw [← ref_eq r p f hn.1]
    exact e n _ (ref_in r p f n)
  have le := ((S n).le_opNorm (x-intoOne r p f)).trans
    (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
  rw [map_sub,eq,sub_zero] at le
  rw [dist_zero_right]
  linarith

theorem mean_fixed (n : ℕ) {v : Space} (hv : Inside (widthAt r p n) v) :
    avgOne r p n (realizeAt r p n v) = realizeAt r p n v :=
  congrArg (realizeAt r p n) (grid_patch r p n hv)

theorem residue_vanish (q : ℕ → ℂ[X]) (h : ∀ n, ((duoStage r p n).poly (q n)).Bound 2) :
    Vanishes (fun n => residue r p n ((duoStage r p n).poly (q n))) := by
  constructor
  · apply vanish_dense r p (fun n => (residue_bound r p n (h n)).1)
    intro n v hv
    rw [residue,Duo.diff_A,sub_apply]
    change _ - ((duoStage r p n).poly (q n)).A (avgOne r p n (realizeAt r p n v)) = 0
    rw [mean_fixed r p n hv,sub_self]
  · apply vanish_dense r p (fun n => (residue_bound r p n (h n)).2)
    intro n v hv
    rw [residue,Duo.diff_B,sub_apply]
    change _ - avgOne r p n (((duoStage r p n).poly (q n)).B (realizeAt r p n v)) = 0
    rw [Duo.poly_B]
    change aeval (reverseOp r p n) (q n) (realizeAt r p n v) -
      avgOne r p n (aeval (reverseOp r p n) (q n) (realizeAt r p n v)) = 0
    rw [reverseOp,poly_on_steps r p le_rfl (dual_inside r p n) (paired_cut r p n).symm (q n) hv,
      base,mean_fixed r p n (inside_poly (dual_inside r p n) (q n) hv),sub_self]

theorem stage_bound (n : ℕ) {q : ℂ[X]} (hq : q ∈ (r.a n).state.family)
    (ha : ‖aeval (p n).a q‖ ≤ 2) (hb : ‖aeval (dualCut r p n) q‖ ≤ 2) :
    ((duoStage r p n).poly q).Bound 2 := by
  rw [Duo.Bound,Duo.poly_A,Duo.poly_B]
  exact ⟨(direct_poly_bound r p hq).trans hb, (lift_poly_bound r p (dual_inside r p n)
    (acts_inside r p n) (paired_cut r p n).symm ((r.a n).state.dvd q hq)).trans ha⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
