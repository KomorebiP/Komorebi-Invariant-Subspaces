module
public import LiftedMoments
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


def Admissible (n : ℕ) (f : ℝ → ℂ) :=
  ∀ i < widthAt r p n, IntegrableOn f (tile r p n i) volume

theorem multiply_step (n : ℕ) (x : Space) {f : ℝ → ℂ} (hf : Admissible r p n f) :
    Integrable (fun t => stepFunction r p n x t * f t) volume ∧
    (∫ t, stepFunction r p n x t * f t) =
      (∑ i ∈ Finset.range (widthAt r p n), x i * sample r p n f i) / 2^n := by
  let g := fun i => (tile r p n i).indicator (fun t => x i * f t)
  have he : (fun t => stepFunction r p n x t * f t) =
      fun t => ∑ i ∈ Finset.range (widthAt r p n), g i t := by
    funext t
    rw [step_eq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t ∈ tile r p n i <;> simp [g,h]
  have hi (i : ℕ) (h : i ∈ Finset.range (widthAt r p n)) : Integrable (g i) volume :=
    (integrable_indicator_iff (measurable_tile r p n i)).mpr
      ((hf i (Finset.mem_range.mp h)).const_mul _)
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,Finset.sum_div]
  refine Finset.sum_congr rfl fun i h => ?_
  unfold g
  rw [integral_indicator (measurable_tile r p n i),integral_const_mul,sample_at,
    ite_eq_left (Finset.mem_range.mp h)]
  field_simp

theorem finite_flip (A : Op Space) (x y : Space) (hx : Inside d x) :
    (∑ i ∈ Finset.range d, A x i * y i) =
      ∑ j ∈ Finset.range d, flip d A y j * x j := by
  have e (i : ℕ) : A x i = ∑ j ∈ Finset.range d, x j * A (atom j) i := by
    change atRow i (A x) = _
    conv_lhs => rw [finite_expand hx,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul];rfl
  simp_rw [e,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [flip_eval,ite_eq_left (Finset.mem_range.mp hj),Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transpose_lift (n : ℕ) (A : Op Space) {f g : ℝ → ℂ}
    (hf : Admissible r p n f) (hg : Admissible r p n g) :
    (∫ t, liftFn r p n A f t * g t) =
      ∫ t, f t * liftFn r p n (flip (widthAt r p n) A) g t := by
  simp_rw [mul_comm (f _)]
  unfold liftFn
  rw [(multiply_step r p n _ hg).2,(multiply_step r p n _ hf).2,
    finite_flip _ _ _ (sample_inside r p n f)]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
