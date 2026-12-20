module
public import CoreFunctionals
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

variable {S : Duo}
open scoped ENNReal

variable {f : Functions X} {φ : E →L[ℂ] ℂ} {y : ℝ → ℂ}

/-- The continuous integral functionals, as a subspace of the norm dual. -/
def associate (f : Functions X) : Submodule ℂ (E →L[ℂ] ℂ) where
  carrier := {ψ | ∃ g, Density f ψ g}
  zero_mem' := by
    refine ⟨fun _ => 0,measurable_const,fun _ => ?_,fun _ => ?_⟩ <;> simp
  add_mem' := by
    rintro ψ χ ⟨g,d⟩ ⟨h,e⟩
    refine ⟨fun t => g t + h t,d.meas.add e.meas,fun x => ?_,fun x => ?_⟩
    · simp only [mul_add]
      exact (d.product x).add (e.product x)
    simp only [add_apply,d.eval,e.eval,mul_add,integral_add (d.product x) (e.product x)]
  smul_mem' := by
    rintro c ψ ⟨g,d⟩
    refine ⟨fun t => c * g t,measurable_const.mul d.meas,fun x => ?_,fun x => ?_⟩
    · apply ((d.product x).const_mul c).congr
      exact Eventually.of_forall fun _ => mul_left_comm _ _ _
    rw [smul_apply,smul_eq_mul,d.eval,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

def integralPairing (f : Functions X) : E →ₗ[ℂ] (associate f) →ₗ[ℂ] ℂ :=
  ((ContinuousLinearMap.coeLM ℂ).comp (associate f).subtype).flip

theorem Functions.tails (f : Functions X) (hs : BuiltPair S.A S.B)
    (d : Density f φ y) (hφ : φ ≠ 0) :
    Pairing.WeakTails (F := ↥(associate f)) (integralPairing f) (X.lift S) ∧
    Pairing.WeakTails (F := ↥(associate f)) (integralPairing f) (X.lift S.swap) := by
  let _ : Nontrivial (associate f) :=
    ⟨⟨φ,y,d⟩,0,fun e => hφ (congrArg Subtype.val e)⟩
  apply integral_orbits (F := ↥(associate f)) (B := integralPairing f) (S := S) hs f
  intro g hg
  exact ⟨g.val,fun e => hg (Subtype.ext e),fun _ => rfl,g.property⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
