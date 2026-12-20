module
public import DualWitness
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


/-- The order-continuity criterion for a symmetric function norm. Bounded
integrable functions are dense and the norm tends uniformly to zero on
the unit sup ball as the L¹ mass tends to zero. -/
structure OrderContinuous (X : Exact E) : Prop where
  dense : DenseRange X.inc
  small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a : Core, ‖form a‖ ≤ 1 → ‖vec a‖ < δ → ‖X.inc a‖ < ε

theorem OrderContinuous.estimate (h : OrderContinuous X) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a : Core, ‖form a‖ ≤ 1 → ‖X.inc a‖ ≤ ε + M * ‖vec a‖ := by
  obtain ⟨δ,hd,u⟩ := h.small ε he
  refine ⟨max 1 (2*ε/δ),le_max_left _ _,?_⟩
  intro a ha
  by_cases e : ‖vec a‖ < δ
  · exact (u a ha e).le.trans (le_add_of_nonneg_right (by positivity))
  have l := le_of_not_gt e
  have p := hd.trans_le l
  let t := δ / (2*‖vec a‖)
  have tp : 0 < t := by unfold t;positivity
  have tl : t ≤ 1 := by unfold t;rw [div_le_iff₀ (by positivity)];linarith
  have b := u ((t:ℂ) • a) (by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
    exact (mul_le_of_le_one_left (norm_nonneg _) tl).trans ha) (by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith)
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp] at b
  have lim : ‖X.inc a‖ ≤ (2*ε/δ) * ‖vec a‖ := by
    unfold t at b
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at b
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith
  exact lim.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
    (le_add_of_nonneg_left he.le))

def dualProbe (X : Exact E) (φ : E →L[ℂ] ℂ) : Probe := φ.toLinearMap.comp X.inc

theorem OrderContinuous.regular (h : OrderContinuous X) (φ : E →L[ℂ] ℂ) :
    RegularProbe (dualProbe X φ) := by
  intro ε he
  obtain ⟨M,_,g⟩ := h.estimate (show 0 < ε/(‖φ‖+1) by positivity)
  refine ⟨max 1 (‖φ‖*M),le_max_left _ _,fun a ha => ?_⟩
  refine (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (g a ha) (norm_nonneg _)).trans ?_)
  rw [mul_add,← mul_assoc ‖φ‖ M]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem OrderContinuous.core_limit (h : OrderContinuous X) (a : Core) :
    Tendsto (fun n => X.inc (patch r p n (grid r p n (fromOne (vec a))))) atTop (𝓝 (X.inc a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let K := 2*‖form a‖+1
  have hk : 0 < K := by unfold K;positivity
  obtain ⟨M,hm,g⟩ := h.estimate (show 0 < ε/(2*K) by positivity)
  have mp : 0 < M := by linarith
  filter_upwards [Metric.tendsto_nhds.mp (avgOne_limit r p (vec a))
    (ε/(2*M)) (by positivity)] with n hn
  let z := patch r p n (grid r p n (fromOne (vec a)))
  have l : ‖form z‖ ≤ ‖form a‖ := by
    unfold z
    rw [grid_core]
    exact (form_patch r p n _).trans (restricted_norm r p n _)
  have b : ‖form (z-a)‖ ≤ K := by
    rw [show form (z-a) = form z - form a from rfl]
    unfold K
    linarith [norm_sub_le (form z) (form a)]
  have u := g ((K:ℂ)⁻¹ • (z-a)) (by
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
      inv_mul_le_iff₀ hk,mul_one]
    exact b)
  rw [map_smul,map_smul,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
    mul_left_comm M,inv_mul_le_iff₀ hk,mul_add,mul_inv_cancel_left₀ hk.ne'] at u
  have e : K * (ε/(2*K)) = ε/2 := by field_simp
  rw [e,show vec (z-a) = vec z - vec a from rfl,map_sub X.inc z a] at u
  rw [dist_eq_norm] at hn ⊢
  change ‖vec z - vec a‖ < _ at hn
  rw [lt_div_iff₀ (by positivity)] at hn
  change ‖X.inc z - X.inc a‖ < ε
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
