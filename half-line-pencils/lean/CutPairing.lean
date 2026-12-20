module
public import DensityLimit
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


theorem product_eq (n : ℕ) (x y : Space) (t : ℝ) :
    stepFunction r p n x t * stepFunction r p n y t =
      ∑ i ∈ Finset.range (widthAt r p n),
        (tile r p n i).indicator (fun _ => x i * y i) t := by
  rw [step_eq r p n x,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : t ∈ tile r p n i
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,
      step_value r p n y (Finset.mem_range.mp hi) h]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]

theorem product_integrable (n : ℕ) (x y : Space) :
    Integrable (fun t => stepFunction r p n x t * stepFunction r p n y t) volume := by
  simp_rw [product_eq]
  exact integrable_finsetSum _ fun i _ => piece r p n i _

theorem integrate_row (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x) :
    (∫ t, density r p n t * stepFunction r p n x t) = (p n).row x := by
  unfold density
  simp_rw [product_eq]
  rw [integral_finsetSum _ (fun i _ => piece r p n i _)]
  conv_rhs => rw [finite_expand hx,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (measurable_tile r p n i),length_tile,density_row,
    Complex.real_smul,map_smul,smul_eq_mul]
  push_cast
  field_simp

theorem orbit_integral {n k : ℕ} (h : k < widthAt r p n) :
    (∫ t, density r p n t * stepFunction r p n
      (((p n).a ^ k) (startVec (r.a n).state.o)) t) = momentAt (r.a n).state.o k := by
  refine (integrate_row r p n ?_).trans ((p n).match_at h).symm
  rw [(p n).retained_power h,start_orbit]
  intro i hi
  rw [BoundedContinuousFunction.smul_apply,(p n).col_inside k h i hi,smul_zero]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
