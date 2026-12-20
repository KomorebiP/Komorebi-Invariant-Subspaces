module
public import SparseLifts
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

theorem product_mem {g : ℝ → ℂ} (hg : Integrable g volume) (hb : ∀ t, ‖g t‖ ≤ M)
    (f : OneSpace) : Integrable (fun t => g t * f t) half :=
  (L1.integrable_coeFn f).bdd_mul hg.restrict.1 (Eventually.of_forall hb)

theorem row_bound {g : ℝ → ℂ} (hb : ∀ t, ‖g t‖ ≤ M) (f : OneSpace) :
    ‖∫ t, g t * f t ∂half‖ ≤ M * ‖f‖ := by
  have hf := L1.integrable_coeFn f
  have he : ‖f‖ = ∫ t, ‖f t‖ ∂half := by simpa only [Integrable.toL1_coeFn] using lnorm hf
  rw [he,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
  exact Eventually.of_forall fun t => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

def functional {g : ℝ → ℂ} (hg : Integrable g volume) (hb : ∀ t, ‖g t‖ ≤ M) :
    OneSpace →L[ℂ] ℂ :=
  let L : OneSpace →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ t, g t * f t ∂half
      map_add' := by
        intro f h
        rw [← integral_add (product_mem hg hb f) (product_mem hg hb h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f h] with t ht
        rw [ht,Pi.add_apply,mul_add]
      map_smul' := by
        intro z f
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z f] with t ht
        rw [ht,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  L.mkContinuous M (row_bound hb)

theorem functional_gap {g h : ℝ → ℂ} (hg : Integrable g volume) (hh : Integrable h volume)
    (hb : ∀ t, ‖g t‖ ≤ M) (hc : ∀ t, ‖h t‖ ≤ C) (he : ∀ t, ‖g t - h t‖ ≤ D) :
    ‖functional hg hb - functional hh hc‖ ≤ D := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (he 0)) fun f => ?_
  change ‖(∫ t, g t * f t ∂half) - (∫ t, h t * f t ∂half)‖ ≤ _
  rw [← integral_sub (product_mem hg hb f) (product_mem hh hc f)]
  simp_rw [← sub_mul]
  exact row_bound (g := fun t => g t - h t) he f

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


def cutRow (n : ℕ) : OneSpace →L[ℂ] ℂ :=
  functional (density_integrable r p n) (step_bound r p n (densityVec r p n))

theorem cutRow_eval (n : ℕ) (f : spanSteps r p) :
    cutRow r p n (intoOne r p f) = ∫ t, density r p n t * f.val t := by
  change (∫ t, density r p n t * ((in_one r p f).toL1 f.val) t ∂half) = _
  refine Eq.trans (b := ∫ t, density r p n t * f.val t ∂half) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [(in_one r p f).coeFn_toL1] with t ht
    rw [ht]
  rw [half,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 ≤ t
  · exact Set.indicator_of_mem (Set.mem_Ici.mpr ht) _
  rw [Set.indicator_of_notMem (show t ∉ Set.Ici (0:ℝ) from ht)]
  change 0 = density r p n t * f.val t
  rw [density,left_zero r p n _ (lt_of_not_ge ht),zero_mul]

theorem rows_cauchy : CauchySeq (cutRow r p) := by
  apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
  intro n
  rw [dist_comm,dist_eq_norm]
  exact functional_gap _ _ _ _ (point_step r p n)

theorem row_limit {g : ℝ → ℂ} (hg : Integrable g volume) (hb : ∀ t, ‖g t‖ ≤ M)
    (he : ∀ n t, ‖density r p n t - g t‖ ≤ 4*(1/2:ℝ)^n) :
    Tendsto (cutRow r p) atTop (𝓝 (functional hg hb)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 4
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro n
  rw [dist_eq_norm]
  exact functional_gap _ hg _ hb (he n)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
