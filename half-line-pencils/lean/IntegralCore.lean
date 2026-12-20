module
public import HalfLineTheorem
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

def boundedRow {g : ℝ → ℂ} (hg : AEStronglyMeasurable g half) (hb : ∀ᵐ t ∂half, ‖g t‖ ≤ M) :
    OneSpace →L[ℂ] ℂ :=
  let L : OneSpace →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ t, g t * f t ∂half
      map_add' := by
        intro f h
        rw [← integral_add ((L1.integrable_coeFn f).bdd_mul hg hb) ((L1.integrable_coeFn h).bdd_mul hg hb)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f h] with t ht
        rw [ht,Pi.add_apply,mul_add]
      map_smul' := by
        intro z f
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z f] with t ht
        rw [ht,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  L.mkContinuous M fun x => by
    change ‖∫ t, g t * x t ∂half‖ ≤ M * ‖x‖
    rw [norm_one_half,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn x).norm.const_mul _)
    filter_upwards [hb] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)


theorem core_sup (hS : BuiltPair S.A S.B) (a : Core) :
    ∀ᵐ t ∂half, ‖vec a t‖ ≤ ‖form a‖ := by
  obtain ⟨_,_,_,_,r,p,_⟩ := hS
  have lim := avgOne_limit r p (vec a)
  obtain ⟨j,_,h⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have e (n : ℕ) : ∀ᵐ t ∂half, ‖avgOne r p n (vec a) t‖ ≤ ‖form a‖ := by
    let v := grid r p n (fromOne (vec a))
    filter_upwards [(in_one r p (tiles r p n v)).coeFn_toL1] with t ht
    have eq : avgOne r p n (vec a) t = stepFunction r p n v t := ht
    rw [eq]
    apply (step_bound r p n v t).trans
    unfold v
    rw [grid_core]
    exact restricted_norm r p n _
  filter_upwards [ae_all_iff.mpr e,h] with t ht u
  exact le_of_tendsto u.norm (Eventually.of_forall fun i => ht (j i))

theorem core_integral (hS : BuiltPair S.A S.B) (a : Core) (x : OneSpace) :
    form a x = ∫ t, vec a t * x t ∂half := by
  have hb := core_sup hS a
  obtain ⟨_,_,_,_,r,p,_⟩ := hS
  let ψ := boundedRow (L1.integrable_coeFn (vec a)).1 hb
  have eq : form a = ψ := by
    apply row_ext r p
    intro f
    rw [core_linear r p a f,eval_half]
    change _ = ∫ t, vec a t * ((in_one r p f).toL1 f.val) t ∂half
    apply integral_congr_ae
    filter_upwards [(in_one r p f).coeFn_toL1] with t ht
    rw [ht,mul_comm]
  exact DFunLike.congr_fun eq x

/-- The Köthe tests on X. The representing function need only be measurable
and define the indicated continuous integral on all of X. -/
structure Density (f : Functions X) (φ : E →L[ℂ] ℂ) (y : ℝ → ℂ) : Prop where
  meas : Measurable y
  product : ∀ x, Integrable (fun t => f.val x t * y t) half
  eval : ∀ x, φ x = ∫ t, f.val x t * y t ∂half

variable {f : Functions X} {φ : E →L[ℂ] ℂ} {y : ℝ → ℂ}
theorem Density.eval_core (h : Density f φ y) (a : Core) :
    dualProbe X φ a = ∫ t, vec a t * y t ∂half := by
  apply (h.eval (X.inc a)).trans
  apply integral_congr_ae
  filter_upwards [f.inc a] with t ht
  rw [ht]

theorem Density.core_product (h : Density f φ y) (a : Core) :
    Integrable (fun t => vec a t * y t) half := by
  apply (h.product (X.inc a)).congr
  filter_upwards [f.inc a] with t ht
  rw [ht]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
