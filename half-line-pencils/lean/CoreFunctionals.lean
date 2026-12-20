module
public import IntegralOrbits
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

theorem Exact.core_functional (X : Exact E) (hs : BuiltPair S.A S.B) (a : Core) :
    ∃ ψ : E →L[ℂ] ℂ, ∀ x, ψ x = X.read x a := by
  obtain ⟨_,_,_,_,r,p,_⟩ := hs
  let u := smallCore 0
  have hn : 0 < ‖X.inc u‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h := X.core_eq u
    rw [e,map_zero] at h
    have eq : form u (vec u) = 0 := DFunLike.congr_fun h.symm u
    have ht : 0 < ‖form u (vec u)‖ := by
      rw [small_self,small_mass]
      exact rate_pos _
    rw [eq,norm_zero] at ht
    exact (lt_irrefl _ ht)
  let P : Duo := ⟨shear u a 1,shear a u 1,shear_compatible r p u a 1,shear_compatible r p a u 1⟩
  let R := X.lift P - 1
  have eq (x) : R x = X.read x a • X.inc u := by
    apply X.inj
    change X.read (X.lift P x - x) = _
    rw [map_sub,X.read_lift,map_smul,X.core_eq]
    apply LinearMap.ext
    intro b
    have ht : P.swap.coreMap b = b + form u (vec b) • a := by
      apply vec_inj r p
      change shear a u 1 (vec b) = _
      rw [shear_apply,one_mul,map_add,map_smul]
    change X.read x (P.swap.coreMap b) - X.read x b = X.read x a * form b (vec u)
    rw [ht,map_add,map_smul,smul_eq_mul,core_symm r p u b,mul_comm,add_sub_cancel_left]
  let L : E →ₗ[ℂ] ℂ := (LinearMap.applyₗ a).comp X.read
  have le (x) : ‖L x‖ ≤ ‖R‖ / ‖X.inc u‖ * ‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    have h := R.le_opNorm x
    rw [eq,norm_smul] at h
    exact h
  exact ⟨L.mkContinuous _ le,fun _ => rfl⟩

theorem core_density (f : Functions X) (a : Core) (h : ∀ x, φ x = X.read x a)
    (hy : Measurable y) (e : vec a =ᵐ[half] y) : Density f φ y := by
  refine ⟨hy,fun x => (f.core_product x a).congr ?_,fun x => ?_⟩
  · filter_upwards [e] with t ht
    rw [ht]
  rw [h,f.test]
  apply integral_congr_ae
  filter_upwards [e] with t ht
  rw [ht,mul_comm]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
