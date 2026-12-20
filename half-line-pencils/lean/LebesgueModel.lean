module
public import IndicatorMasks
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

open scoped ENNReal

/-- Measurable representatives of a K-monotone intermediate Banach function
space. All identifications are almost everywhere for the half-line measure. -/
structure Functions (X : Exact E) where
  val : E → ℝ → ℂ
  meas : ∀ x, Measurable (val x)
  finite : ∀ x s, MeasurableSet s → half s < ∞ → IntegrableOn (val x) s half
  inc : ∀ a, val (X.inc a) =ᵐ[half] ⇑(vec a)
  test : ∀ x a, X.read x a = ∫ t, vec a t * val x t ∂half

theorem test_set (s : Set ℝ) (hs : MeasurableSet s) (ht : half s < ∞) :
    ∃ a : Core, vec a =ᵐ[half] s.indicator (fun _ => (1:ℂ)) := by
  let u := s ∩ Set.Ici (0:ℝ)
  have hu : MeasurableSet u := hs.inter measurableSet_Ici
  have hm : volume u < ∞ := by
    rw [half,Measure.restrict_apply hs] at ht
    exact ht
  let g := u.indicator (fun _ => (1:ℂ))
  have hg : Integrable g volume := (integrable_indicator_iff hu).mpr (integrableOn_const hm.ne)
  have b (t) : ‖g t‖ ≤ 1 := by
    by_cases h : t ∈ u <;> simp [g,h]
  refine ⟨ofFunction hg b,(vec_function hg b).trans ?_⟩
  filter_upwards [show ∀ᵐ t ∂half, t ∈ Set.Ici (0:ℝ) from ae_restrict_mem measurableSet_Ici] with t h
  by_cases h' : t ∈ s <;> simp [g,u,h,h']

theorem integral_unique {f g : ℝ → ℂ}
    (hf : ∀ s, MeasurableSet s → half s < ∞ → IntegrableOn f s half)
    (hg : ∀ s, MeasurableSet s → half s < ∞ → IntegrableOn g s half)
    (e : ∀ a : Core, (∫ t, vec a t * f t ∂half) = ∫ t, vec a t * g t ∂half) :
    f =ᵐ[half] g := by
  let _ : SigmaFinite half := by unfold half;infer_instance
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hf hg
  intro s hs ht
  obtain ⟨a,ha⟩ := test_set s hs ht
  have k (u : ℝ → ℂ) : (∫ t, vec a t * u t ∂half) = ∫ t in s, u t ∂half := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [ha] with t h
    rw [h]
    by_cases he : t ∈ s <;> simp [he]
  exact (k f).symm.trans ((e a).trans (k g))

theorem Functions.unique (d : Functions X) {x y : E} (e : d.val x =ᵐ[half] d.val y) :
    x = y := by
  apply X.inj
  apply LinearMap.ext
  intro a
  rw [d.test,d.test]
  exact integral_congr_ae (by filter_upwards [e] with t h;rw [h])

theorem Functions.restrict (d : Functions X) {s : Set ℝ} (hs : MeasurableSet s) (x : E) :
    d.val (X.lift (spatialMask hs).pair x) =ᵐ[half] s.indicator (d.val x) := by
  refine integral_unique (d.finite _) (fun u hu ht => (d.finite x u hu ht).indicator hs) ?_
  intro a
  rw [← d.test,Exact.read_lift,Duo.act_eval,d.test]
  change (∫ t, indicatorOne hs (vec a) t * d.val x t ∂half) = _
  apply integral_congr_ae
  filter_upwards [indicator_ae hs (vec a)] with t h
  rw [h]
  by_cases he : t ∈ s <;> simp [he]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
