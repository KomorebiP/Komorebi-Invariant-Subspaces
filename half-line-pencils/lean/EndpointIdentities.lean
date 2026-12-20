module
public import OneModel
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


theorem one_read (x : OneSpace) : oneSpaceModel.exactSpace.read x = fromOne x := by
  apply LinearMap.ext
  intro a
  exact (oneSpaceModel.reads x a).trans (form_eval a x).symm

theorem infinity_read (y : InfinitySpace) :
    infinitySpaceModel.exactSpace.read y = fromRow (infinityDual y) := by
  apply LinearMap.ext
  intro a
  exact (infinitySpaceModel.reads y a).trans
    (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))

theorem one_lift (S : Duo) : oneSpaceModel.exactSpace.lift S = S.A := by
  apply ContinuousLinearMap.ext
  intro x
  apply oneSpaceModel.exactSpace.inj
  rw [Exact.read_lift,one_read,one_read,Duo.act_one]

theorem infinity_lift (S : Duo) (y : InfinitySpace) :
    infinityDual (infinitySpaceModel.exactSpace.lift S y) = infinityOp S.B (infinityDual y) := by
  apply infinityDual.symm.injective
  rw [infinityDual.symm_apply_apply]
  apply infinitySpaceModel.exactSpace.inj
  rw [Exact.read_lift,infinity_read,infinity_read,Duo.act_row,infinityDual.apply_symm_apply]
  rfl

theorem endpoint_integral (S : Duo) (x : OneSpace) (y : InfinitySpace) :
    (∫ t, y t * S.B x t ∂half) = ∫ t, infinitySpaceModel.exactSpace.lift S y t * x t ∂half := by
  rw [← infinityDual_eval,← infinityDual_eval,infinity_lift]
  rfl

theorem endpoint_agreement (S : Duo) (x : OneSpace) (y : InfinitySpace)
    (h : x =ᵐ[half] ⇑y) : S.A x =ᵐ[half] ⇑(infinitySpaceModel.exactSpace.lift S y) := by
  rw [← one_lift]
  exact common_actions oneSpaceModel.functions infinitySpaceModel.functions (x := x) (y := y) h S

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
