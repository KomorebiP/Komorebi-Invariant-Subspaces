module
public import VisibilityCriterion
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


abbrev Probe := Core →ₗ[ℂ] ℂ

def fromOne (x : OneSpace) : Probe := (ContinuousLinearMap.apply ℂ ℂ x).toLinearMap.comp form
def fromRow (φ : Row) : Probe := φ.toLinearMap.comp vec

include p in
theorem vec_inj : Function.Injective vec := by
  intro x y e
  have h : form x = form y := by
    apply row_ext r p
    intro f
    rw [core_linear r p x f,core_linear r p y f,e]
  exact Subtype.ext (Prod.ext e h)

def patch (n : ℕ) : Space →ₗ[ℂ] Core where
  toFun x := coreStep r p (tiles r p n x)
  map_add' x y := vec_inj r p (map_add (realizeAt r p n) x y)
  map_smul' c x := vec_inj r p (map_smul (realizeAt r p n) c x)

theorem vec_patch (n : ℕ) (x : Space) :
    vec (patch r p n x) = realizeAt r p n x := rfl

theorem form_patch (n : ℕ) (x : Space) : ‖form (patch r p n x)‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (row_bound (step_bound r p n x))

def grid (n : ℕ) (φ : Probe) : Space :=
  ∑ i ∈ Finset.range (widthAt r p n), ((rate n : ℂ)⁻¹ * φ (patch r p n (atom i))) • atom i

theorem grid_at (n : ℕ) (φ : Probe) (i : ℕ) :
    grid r p n φ i = if i < widthAt r p n then
      (rate n : ℂ)⁻¹ * φ (patch r p n (atom i)) else 0 := by
  change atRow i (grid r p n φ) = _
  simp only [grid,map_sum,map_smul,smul_eq_mul,
    show ∀ j, atRow i (atom j) = spike j i from fun _ => rfl,spike,mul_ite]
  simp

theorem grid_in (n : ℕ) (φ : Probe) :
    Inside (widthAt r p n) (grid r p n φ) := by
  intro i hi
  rw [grid_at,ite_eq_right (not_lt_of_ge hi)]

theorem grid_eval (n : ℕ) (φ : Probe) {x : Space} (hx : Inside (widthAt r p n) x) :
    (rate n : ℂ) * (∑ i ∈ Finset.range (widthAt r p n), x i * grid r p n φ i) =
    φ (patch r p n x) := by
  conv_rhs => rw [finite_expand hx,map_sum,map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [grid_at,ite_eq_left (Finset.mem_range.mp hi),map_smul,map_smul,smul_eq_mul,
    mul_left_comm,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (rate_pos n).ne')]


theorem grid_pay (n : ℕ) (φ : Probe) {x : Space} (hx : Inside (widthAt r p n) x) :
    pay r p n x (grid r p n φ) = (φ (patch r p n x)).re := by
  rw [pay,← grid_eval r p n φ hx,Complex.re_ofReal_mul]

theorem grid_row (n : ℕ) (φ : Row) : grid r p n (fromRow φ) = restricted r p n φ := rfl

theorem grid_add (n : ℕ) (φ ψ : Probe) :
    grid r p n (φ+ψ) = grid r p n φ + grid r p n ψ := by
  ext i
  rw [BoundedContinuousFunction.add_apply,grid_at,grid_at,grid_at,LinearMap.add_apply,mul_add]
  split <;> simp

theorem grid_eq (n : ℕ) {x y : Space} (hx : Inside (widthAt r p n) x)
    (hy : Inside (widthAt r p n) y)
    (h : ∀ z : Space, Inside (widthAt r p n) z →
      (∑ i ∈ Finset.range (widthAt r p n), z i * x i) =
        ∑ i ∈ Finset.range (widthAt r p n), z i * y i) : x = y := by
  ext i
  by_cases hi : i < widthAt r p n
  · have ha : Inside (widthAt r p n) (atom i) := fun j hj => ite_eq_right (by omega : j ≠ i)
    simpa [show ∀ j, atom i j = spike i j from fun _ => rfl,spike,ite_mul,hi] using h (atom i) ha
  rw [hx i (le_of_not_gt hi),hy i (le_of_not_gt hi)]

theorem grid_patch (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x) :
    grid r p n (fromOne (vec (patch r p n x))) = x := by
  apply grid_eq r p n (grid_in r p n _) hx
  intro z hz
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (rate_pos n).ne')
  rw [grid_eval r p n _ hz]
  change asRow r p (tiles r p n z) (intoOne r p (tiles r p n x)) = _
  rw [step_eval]
  change (∫ t, stepFunction r p n z t * stepFunction r p n x t) = _
  rw [(multiply_step r p n z (fun _ _ => (step_integrable r p n x).integrableOn)).2,
    sample_step r p n hx]
  simp [rate,div_eq_mul_inv,mul_comm]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
