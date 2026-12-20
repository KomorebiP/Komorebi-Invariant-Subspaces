module
public import GridSamples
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


theorem grid_mass (n : ℕ) (a : OneSpace) (ψ : Row) :
    ψ (realizeAt r p n (grid r p n (fromOne a))) = rowMean r p n ψ a := by
  rw [← eval_restricted r p n ψ (grid_in r p n _)]
  rw [← show (rate n : ℂ) * (∑ i ∈ Finset.range (widthAt r p n),
    restricted r p n ψ i * grid r p n (fromOne a) i) = rowMean r p n ψ a from
      grid_eval r p n _ (restricted_in r p n ψ)]
  exact congrArg ((rate n : ℂ) * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem grid_contraction (n : ℕ) (a : OneSpace) :
    massAtLevel r p n (grid r p n (fromOne a)) ≤ ‖a‖ := by
  rw [massAtLevel,← realized_norm]
  let b := realizeAt r p n (grid r p n (fromOne a))
  by_cases hb : b = 0
  · change ‖b‖ ≤ ‖a‖
    rw [hb,norm_zero]
    exact norm_nonneg _
  obtain ⟨ψ,hψ,h⟩ := exists_dual_vector ℂ b (norm_ne_zero_iff.mpr hb)
  have e := ((rowMean r p n ψ).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (rowMean_norm r p n ψ) (norm_nonneg a))
  rw [← grid_mass,hψ,one_mul] at e
  change ‖ψ b‖ ≤ ‖a‖ at e
  rw [h] at e
  change ‖(↑‖b‖ : ℂ)‖ ≤ ‖a‖ at e
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_norm] at e

def avgOne (n : ℕ) : Op OneSpace :=
  let L : OneSpace →ₗ[ℂ] OneSpace := {
    toFun := fun a => realizeAt r p n (grid r p n (fromOne a))
    map_add' := by
      intro x y
      rw [show fromOne (x+y) = fromOne x + fromOne y from
        LinearMap.ext (fun z => map_add (form z) x y),grid_add,map_add]
    map_smul' := by
      intro z x
      rw [RingHom.id_apply,← map_smul]
      apply congrArg
      ext i
      rw [grid_at,BoundedContinuousFunction.smul_apply,grid_at]
      split
      · change (rate n : ℂ)⁻¹ * form (patch r p n (atom i)) (z • x) =
          z • ((rate n : ℂ)⁻¹ * form (patch r p n (atom i)) x)
        rw [map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
      · rw [smul_zero] }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    change ‖realizeAt r p n _‖ ≤ _
    rw [realized_norm]
    exact grid_contraction r p n x

theorem avgOne_bound (n : ℕ) : ‖avgOne r p n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖realizeAt r p n (grid r p n (fromOne x))‖ ≤ ‖x‖
  rw [realized_norm]
  exact grid_contraction r p n x

theorem ref_patch (z : spanSteps r p) {n : ℕ} (h : SimpleAt r p n z.val) :
    patch r p n (refAt r p z n) = coreStep r p z :=
  vec_inj r p (ref_eq r p z h)

theorem grid_ref (z : spanSteps r p) {n : ℕ} (h : SimpleAt r p n z.val) :
    grid r p n (fromOne (intoOne r p z)) = refAt r p z n := by
  rw [← ref_eq r p z h]
  exact grid_patch r p n (ref_in r p z n)

theorem avgOne_limit (x : OneSpace) :
    Tendsto (fun n => avgOne r p n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨z,hz⟩ := close_step r p x (show 0 < ε/2 by positivity)
  obtain ⟨j,hj⟩ := (show Dyadic r p z.val from z.property)
  filter_upwards [eventually_ge_atTop j] with n hn
  have e : avgOne r p n (intoOne r p z) = intoOne r p z := by
    change realizeAt r p n (grid r p n (fromOne (intoOne r p z))) = _
    rw [grid_ref r p z (SimpleAt.later r p hj hn),ref_eq r p z (SimpleAt.later r p hj hn)]
  have f := ((avgOne r p n).le_opNorm (x-intoOne r p z)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (avgOne_bound r p n))
  rw [map_sub,e] at f
  have t := dist_triangle (avgOne r p n x) (intoOne r p z) x
  rw [dist_comm (intoOne r p z) x] at t
  simp only [dist_eq_norm] at t ⊢
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
