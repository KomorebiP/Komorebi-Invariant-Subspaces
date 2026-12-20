module
public import CutPairing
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


def sample (n : ℕ) (f : ℝ → ℂ) : Space :=
  ∑ i ∈ Finset.range (widthAt r p n), ((2:ℂ)^n * ∫ t in tile r p n i, f t) • atom i

theorem sample_at (n : ℕ) (f : ℝ → ℂ) (i : ℕ) :
    sample r p n f i = if i < widthAt r p n then
      (2:ℂ)^n * (∫ t in tile r p n i, f t) else 0 := by
  change atRow i (sample r p n f) = _
  simp only [sample,map_sum,map_smul,smul_eq_mul,
    show ∀ j, atRow i (atom j) = spike j i from fun _ => rfl,spike,mul_ite]
  simp

theorem sample_inside (n : ℕ) (f : ℝ → ℂ) :
    Inside (widthAt r p n) (sample r p n f) := by
  intro i hi
  rw [sample_at,ite_eq_right (not_lt_of_ge hi)]

theorem average_step (n : ℕ) (x : Space) {i : ℕ} (hi : i < widthAt r p n) :
    sample r p n (stepFunction r p n x) i = x i := by
  rw [sample_at,ite_eq_left hi,setIntegral_congr_fun (measurable_tile r p n i)
    (show Set.EqOn (stepFunction r p n x) (fun _ => x i) (tile r p n i) from
      fun _ h => step_value r p n x hi h),setIntegral_const,length_tile,Complex.real_smul]
  push_cast
  field_simp

theorem sample_step (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x) :
    sample r p n (stepFunction r p n x) = x := by
  ext i
  rcases lt_or_ge i (widthAt r p n) with hi|hi
  · exact average_step r p n x hi
  · rw [sample_inside r p n _ _ hi,hx _ hi]

def liftFn (n : ℕ) (A : Op Space) (f : ℝ → ℂ) :=
  stepFunction r p n (A (sample r p n f))

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
