module
public import InfinityDual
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
open scoped ENNReal ComplexConjugate


theorem common_iff (x : OneSpace) (y : InfinitySpace) :
    Common x (infinityDual y) ↔ x =ᵐ[half] ⇑y := by
  constructor
  · intro h
    let _ : SigmaFinite half := by unfold half;infer_instance
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (L1.integrable_coeFn x).integrableOn) (infinity_local y)
    intro s hs ht
    let u := s ∩ Set.Ici (0:ℝ)
    have hu : MeasurableSet u := hs.inter measurableSet_Ici
    have hm : volume u < ∞ := by
      rw [half,Measure.restrict_apply hs] at ht
      exact ht
    let g := u.indicator (fun _ => (1:ℂ))
    have hg : Integrable g volume := (integrable_indicator_iff hu).mpr (integrableOn_const hm.ne)
    have b (t) : ‖g t‖ ≤ 1 := by
      by_cases he : t ∈ u <;> simp [g,he]
    let z := vec (ofFunction hg b)
    have hz : z =ᵐ[half] g := vec_function _ _
    have a : ∀ᵐ t ∂half, t ∈ Set.Ici (0:ℝ) := ae_restrict_mem measurableSet_Ici
    rw [← integral_indicator hs,← integral_indicator hs]
    refine Eq.trans ?_ ((h _ _ hg b _ hz).symm.trans ?_)
    · change _ = ∫ t, g t * x t ∂half
      apply integral_congr_ae
      filter_upwards [a] with t he
      by_cases k : t ∈ s <;> simp [g,u,he,k]
    rw [infinityDual_eval]
    apply integral_congr_ae
    filter_upwards [a,hz] with t he hx
    rw [hx]
    by_cases k : t ∈ s <;> simp [g,u,he,k]
  intro h g M hg hb z hz
  change (∫ t, y t * z t ∂half) = ∫ t, g t * x t ∂half
  apply integral_congr_ae
  filter_upwards [h,hz] with t a b
  rw [a,b,mul_comm]

def coreInfinity (a : Core) := infinityDual.symm (form a)

theorem core_graph (a : Core) : vec a =ᵐ[half] ⇑(coreInfinity a) :=
  (common_iff _ _).mp (by rw [coreInfinity,infinityDual.apply_symm_apply]; exact common_core a)

theorem form_eval (a : Core) (x : OneSpace) :
    form a x = ∫ t, vec a t * x t ∂half := by
  have e : form a = infinityDual (coreInfinity a) := (infinityDual.apply_symm_apply _).symm
  rw [e,infinityDual_eval]
  exact integral_congr_ae (by filter_upwards [core_graph a] with t h;rw [h])

theorem core_ae (a : Core) : ∀ᵐ t ∂half, ‖vec a t‖ ≤ ‖form a‖ := by
  filter_upwards [core_graph a,infinity_ae (coreInfinity a)] with t ht he
  rw [ht]
  simpa only [coreInfinity,LinearIsometryEquiv.norm_map] using he

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
