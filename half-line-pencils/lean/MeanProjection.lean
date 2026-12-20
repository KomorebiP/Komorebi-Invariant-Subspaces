module
public import PairConvergence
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

theorem avg_core (n : ℕ) (a : Core) :
    form (patch r p n (grid r p n (fromOne (vec a)))) = (form a).comp (avgOne r p n) := by
  rw [grid_core]
  apply ContinuousLinearMap.ext
  intro x
  exact (grid_mass r p n x (form a)).symm

theorem avg_compatible (n : ℕ) : Compatible (avgOne r p n) (avgOne r p n) := by
  intro x φ hx
  let a : Core := ⟨(x,φ),hx⟩
  have h := common_core (patch r p n (grid r p n (fromOne (vec a))))
  rw [avg_core] at h
  exact h

def mean (n : ℕ) : Duo :=
  ⟨avgOne r p n,avgOne r p n,avg_compatible r p n,avg_compatible r p n⟩

theorem mean_bound (n : ℕ) : (mean r p n).Bound 1 :=
  ⟨avgOne_bound r p n,avgOne_bound r p n⟩

theorem mean_core (n : ℕ) (a : Core) :
    (mean r p n).coreMap a = patch r p n (grid r p n (fromOne (vec a))) :=
  vec_inj r p rfl

theorem grid_swap (n : ℕ) (x y : Probe) :
    x (patch r p n (grid r p n y)) = y (patch r p n (grid r p n x)) := by
  rw [← grid_eval r p n x (grid_in r p n y),← grid_eval r p n y (grid_in r p n x)]
  exact congrArg ((rate n : ℂ) * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem mean_lift (n : ℕ) (X : Exact E) (x : E) :
    X.lift (mean r p n) x = X.inc (patch r p n (grid r p n (X.read x))) := by
  apply X.inj
  rw [X.read_lift,X.core_eq]
  apply LinearMap.ext
  intro a
  change X.read x ((mean r p n).coreMap a) = form a (vec (patch r p n _))
  rw [mean_core,grid_swap]
  exact core_symm r p (patch r p n (grid r p n (X.read x))) a

theorem mean_adjoint (h : Spatial X Y B) (n : ℕ) (x : E) (y : F) :
    B (X.lift (mean r p n) x) y = B x (Y.lift (mean r p n) y) := by
  rw [mean_lift,mean_lift,h.left,h.right,grid_swap]

include p in
theorem spatial_adjoint (h : Spatial X Y B) (S : Duo) (x : E) (y : F) :
    B (X.lift S x) y = B x (Y.lift S.swap y) := by
  let C := max ‖S.A‖ ‖S.B‖
  have hs : S.Bound C := ⟨le_max_left _ _,le_max_right _ _⟩
  have ht (n : ℕ) : (S.times (mean r p n)).Bound C := by
    simpa using hs.times (mean_bound r p n)
  have e := h.converges ht hs (fun v => S.A.continuous.continuousAt.tendsto.comp (avgOne_limit r p v))
    (fun v => avgOne_limit r p (S.B v)) x y
  have f := h.flip.converges (fun n => (ht n).swap) hs.swap (fun v => avgOne_limit r p (S.B v))
    (fun v => S.A.continuous.continuousAt.tendsto.comp (avgOne_limit r p v)) y x
  apply tendsto_nhds_unique _ f
  apply e.congr
  intro n
  change B (X.lift (S.times (mean r p n)) x) y =
    B x (Y.lift ((mean r p n).times S.swap) y)
  rw [X.lift_times,Y.lift_times,mul_apply_eq_comp,mul_apply_eq_comp,← mean_adjoint r p h,
    mean_lift,X.lift_inc,h.left,h.left,Y.read_lift]
  rfl

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
