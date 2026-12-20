module
public import NormSamples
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


def Hits (X : Exact E) (x : E) (φ : E →L[ℂ] ℂ) (S : ℕ → Duo) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∃ q ∈ (r.a n).state.family,
    ((S n).poly q).Bound 2 ∧ d ≤ (φ (X.lift ((S n).poly q) (X.lift (mean r p n) x))).re

theorem norm_hits (hzero : 0 ∈ (r.a 0).state.family) (h : OrderContinuous X)
    (x : E) (hx : x ≠ 0) (φ : E →L[ℂ] ℂ) (hf : φ ≠ 0) :
    Hits r p X x φ (duoStage r p) ∧ Hits r p X x φ (fun n => (duoStage r p n).swap) := by
  let v := fun n => grid r p n (X.read x)
  let w := fun n => grid r p n (dualProbe X φ)
  have hv (n) : Inside (widthAt r p n) (v n) := grid_in r p n _
  have hw (n) : Inside (widthAt r p n) (w n) := grid_in r p n _
  have vx : Witness r p v := sum_witness r p (X.sum x)
    (fun e => hx (X.inj (e.trans (map_zero X.read).symm)))
  have vw : Witness r p w := functional_witness r p h φ hf
  have hc := mul_nonneg (norm_nonneg φ) (norm_nonneg x)
  have cost (n) : price r p n (v n) (w n) ≤ ‖φ‖ * ‖x‖ := price_dual r p X x φ n
  constructor
  · obtain ⟨d,hd,t⟩ := joint_payoff r p hzero hv hw vx vw hc cost
    refine ⟨d,hd,?_⟩
    filter_upwards [t] with n hn
    obtain ⟨q,hq,ha,hb,he⟩ := hn
    refine ⟨q,hq,stage_bound r p n hq ha hb,?_⟩
    have eq : ((duoStage r p n).poly q).coreMap (patch r p n (v n)) =
        patch r p n (aeval (p n).a q (v n)) := by
      apply vec_inj r p
      change ((duoStage r p n).poly q).A (realizeAt r p n (v n)) = realizeAt r p n _
      rw [Duo.poly_A,duoStage]
      exact (poly_on_steps r p le_rfl (acts_inside r p n) (paired_cut r p n) q (hv n)).trans
        (by rw [base])
    rw [mean_lift,X.lift_inc,eq]
    have hp := (paired_cut r p n).poly (acts_inside r p n) (dual_inside r p n)
      ((r.a n).state.dvd q hq)
    rw [pay,← hp.exchange (hv n) (hw n)] at he
    exact he.trans_eq (grid_pay r p n (dualProbe X φ) (inside_poly (acts_inside r p n) q (hv n)))
  · have sw (n) : price r p n (w n) (v n) ≤ ‖φ‖ * ‖x‖ := by
      rw [price,Descent.symmetric]
      exact cost n
    obtain ⟨d,hd,t⟩ := joint_payoff r p hzero hw hv vw vx hc sw
    refine ⟨d,hd,?_⟩
    filter_upwards [t] with n hn
    obtain ⟨q,hq,ha,hb,he⟩ := hn
    have k := stage_bound r p n hq ha hb
    rw [Duo.Bound,Duo.poly_A,Duo.poly_B] at k
    refine ⟨q,hq,?_,?_⟩
    · rw [Duo.Bound,Duo.poly_A,Duo.poly_B]
      exact ⟨k.2,k.1⟩
    have eq : ((duoStage r p n).swap.poly q).coreMap (patch r p n (v n)) =
        patch r p n (aeval (dualCut r p n) q (v n)) := by
      apply vec_inj r p
      change ((duoStage r p n).swap.poly q).A (realizeAt r p n (v n)) = realizeAt r p n _
      rw [Duo.poly_A]
      exact (poly_on_steps r p le_rfl (dual_inside r p n) (paired_cut r p n).symm q (hv n)).trans
        (by rw [base])
    rw [mean_lift,X.lift_inc,eq]
    rw [pay_symm] at he
    exact he.trans_eq (grid_pay r p n (dualProbe X φ) (inside_poly (dual_inside r p n) q (hv n)))

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
