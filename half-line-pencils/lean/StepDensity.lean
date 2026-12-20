module
public import StepLimits
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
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

def half : Measure ℝ := volume.restrict (Set.Ici 0)
abbrev OneSpace := Lp ℂ 1 half

theorem compact_approx {f : ℝ → ℂ} (hf : Integrable f half) (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, HasCompactSupport g ∧ (∫ x, ‖f x - g x‖ ∂half) ≤ ε ∧
      Continuous g ∧ Integrable g half := by
  unfold half at *
  exact hf.exists_hasCompactSupport_integral_sub_le hε

theorem lnorm {f : ℝ → ℂ} (hf : Integrable f half) :
    ‖hf.toL1 f‖ = ∫ t, ‖f t‖ ∂half := by
  rw [Integrable.norm_toL1_eq_lintegral_enorm,integral_norm_eq_lintegral_enorm hf.1]

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem step_zero (n : ℕ) : stepFunction r p n 0 = 0 := by
  simpa using step_sub r p n 0 0

theorem step_scale (n : ℕ) (z : ℂ) (x : Space) :
    stepFunction r p n (z • x) = z • stepFunction r p n x := by
  classical
  funext t
  rw [stepFunction,Pi.smul_apply,stepFunction,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BoundedContinuousFunction.smul_apply]
  split <;> simp

theorem step_add (n : ℕ) (x y : Space) :
    stepFunction r p n (x+y) = stepFunction r p n x + stepFunction r p n y := by
  classical
  funext t
  rw [stepFunction,Pi.add_apply,stepFunction,stepFunction,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BoundedContinuousFunction.add_apply]
  split <;> simp

def spanSteps : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Dyadic r p f}
  zero_mem' := ⟨0,0,fun _ _ => rfl,step_zero r p 0⟩
  add_mem' := by
    rintro f g ⟨m,hm⟩ ⟨n,hn⟩
    obtain ⟨x,hx,rfl⟩ := SimpleAt.later r p hm (le_max_left m n)
    obtain ⟨y,hy,rfl⟩ := SimpleAt.later r p hn (le_max_right m n)
    refine ⟨max m n,x+y,?_,step_add r p _ x y⟩
    intro i hi
    rw [BoundedContinuousFunction.add_apply,hx i hi,hy i hi,zero_add]
  smul_mem' := by
    rintro z f ⟨n,x,hx,rfl⟩
    refine ⟨n,z • x,?_,step_scale r p n z x⟩
    intro i hi
    rw [BoundedContinuousFunction.smul_apply,hx i hi,smul_zero]

theorem in_one (x : spanSteps r p) : Integrable x.val half :=
  (Dyadic.integrable r p x.property).restrict

def intoOne : spanSteps r p →ₗ[ℂ] OneSpace where
  toFun x := (in_one r p x).toL1 x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem into_norm (x : spanSteps r p) : ‖intoOne r p x‖ = ∫ t, ‖x.val t‖ := by
  change ‖(in_one r p x).toL1 x.val‖ = _
  rw [lnorm,half,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  have h : Dyadic r p x.val := x.property
  obtain ⟨n,v,_,e⟩ := h
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 ≤ t
  · exact Set.indicator_of_mem (Set.mem_Ici.mpr ht) _
  rw [Set.indicator_of_notMem (show t ∉ Set.Ici (0:ℝ) from ht),← e]
  change 0 = ‖stepFunction r p n v t‖
  rw [left_zero r p n v (lt_of_not_ge ht),norm_zero]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
