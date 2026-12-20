module
public import AssociateTransfer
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

theorem reverse_vanish (q : ℕ → ℂ[X]) (h : ∀ n, ((duoStage r p n).swap.poly (q n)).Bound 2) :
    Vanishes (fun n => residue r p n ((duoStage r p n).swap.poly (q n))) := by
  constructor
  · apply vanish_dense r p (fun n => (residue_bound r p n (h n)).1)
    intro n v hv
    rw [residue,Duo.diff_A,sub_apply]
    change _ - ((duoStage r p n).swap.poly (q n)).A (avgOne r p n (realizeAt r p n v)) = 0
    rw [mean_fixed r p n hv,sub_self]
  · apply vanish_dense r p (fun n => (residue_bound r p n (h n)).2)
    intro n v hv
    rw [residue,Duo.diff_B,sub_apply]
    change _ - avgOne r p n (((duoStage r p n).swap.poly (q n)).B (realizeAt r p n v)) = 0
    rw [Duo.poly_B]
    change aeval (direct r p n) (q n) (realizeAt r p n v) -
      avgOne r p n (aeval (direct r p n) (q n) (realizeAt r p n v)) = 0
    rw [direct,poly_on_steps r p le_rfl (acts_inside r p n) (paired_cut r p n) (q n) hv,
      base,mean_fixed r p n (inside_poly (acts_inside r p n) (q n) hv),sub_self]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
