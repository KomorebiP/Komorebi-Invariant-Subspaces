module
public import DensityVectors
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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

theorem interval (n j : ℕ) :
    cell n j = Set.Ico ((j:ℝ)/2^n) (((j:ℝ)+1)/2^n) := by
  ext x
  have h : (0:ℝ) < 2^n := by positivity
  simp only [cell,Set.mem_ofPred_eq,Set.mem_Ico,div_le_iff₀ h,lt_div_iff₀ h,
    mul_comm x ((2:ℝ)^n)]

theorem measurable_tile (n i : ℕ) : MeasurableSet (tile r p n i) := by
  rw [tile,interval]
  exact measurableSet_Ico

theorem length_tile (n i : ℕ) : volume.real (tile r p n i) = 1/2^n := by
  rw [tile,interval,Real.volume_real_Ico_of_le
    (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  ring

theorem piece (n i : ℕ) (z : ℂ) :
    Integrable ((tile r p n i).indicator (fun _ => z)) volume := by
  apply (integrable_indicator_iff (measurable_tile r p n i)).mpr
  refine integrableOn_const ?_
  rw [tile,interval,Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

theorem step_eq (n : ℕ) (x : Space) (t : ℝ) :
    stepFunction r p n x t = ∑ i ∈ Finset.range (widthAt r p n),
      (tile r p n i).indicator (fun _ => x i) t := by
  classical
  unfold stepFunction
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : t ∈ tile r p n i
    · rw [ite_eq_left h,Set.indicator_of_mem h]
    · rw [ite_eq_right h,Set.indicator_of_notMem h]

theorem step_integrable (n : ℕ) (x : Space) :
    Integrable (stepFunction r p n x) volume := by
  rw [funext (step_eq r p n x)]
  exact integrable_finsetSum _ fun i _ => piece r p n i _

theorem step_norm (n : ℕ) (x : Space) (t : ℝ) :
    ‖stepFunction r p n x t‖ =
      ∑ i ∈ Finset.range (widthAt r p n), (tile r p n i).indicator (fun _ => ‖x i‖) t := by
  by_cases h : ∃ i < widthAt r p n, t ∈ tile r p n i
  · obtain ⟨j,hj,hm⟩ := h
    rw [step_value r p n x hj hm,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj),
      Set.indicator_of_mem hm]
    intro i hi ne
    exact Set.indicator_of_notMem (fun h => ne ((order r p n).2 i (Finset.mem_range.mp hi)
      j hj (distinct h hm))) _
  push Not at h
  rw [off_step r p n x h,norm_zero]
  exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem
    (h i (Finset.mem_range.mp hi)) _).symm

theorem norm_integral (n : ℕ) (x : Space) :
    (∫ t : ℝ, ‖stepFunction r p n x t‖) = 1/2^n * size₁ (widthAt r p n) x := by
  simp_rw [step_norm r p n x]
  let f := fun i => (tile r p n i).indicator (fun _ => ‖x i‖)
  have hi (i : ℕ) : Integrable (f i) volume := by
    apply (integrable_indicator_iff (measurable_tile r p n i)).mpr
    refine integrableOn_const ?_
    rw [tile,interval,Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [integral_finsetSum _ (f := f) (fun i _ => hi i),size₁,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [integral_indicator_const _ (measurable_tile r p n i),length_tile,smul_eq_mul]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
