module
public import CommonActions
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

structure Mult where
  m : ℝ → ℂ
  meas : Measurable m
  bound : ∀ t, ‖m t‖ ≤ 1

namespace Mult
variable (a : Mult)

theorem integrable {u : ℝ → ℂ} {μ : Measure ℝ} (hu : Integrable u μ) :
    Integrable (fun t => a.m t * u t) μ :=
  hu.bdd_mul a.meas.aestronglyMeasurable (Eventually.of_forall a.bound)

def prod (x : OneSpace) := (a.integrable (L1.integrable_coeFn x)).toL1 _

theorem prod_val (x : OneSpace) : a.prod x =ᵐ[half] (fun t => a.m t * x t) :=
  (a.integrable (L1.integrable_coeFn x)).coeFn_toL1

theorem le (x : OneSpace) : ‖a.prod x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul,norm_one_half,norm_one_half]
  apply integral_mono_ae (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm
  filter_upwards [a.prod_val x] with t ht
  rw [ht,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (a.bound t)

def op : Op OneSpace :=
  let A : OneSpace →ₗ[ℂ] OneSpace :=
    { toFun := a.prod
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [a.prod_val (x+y),a.prod_val x,a.prod_val y,Lp.coeFn_add x y,
          Lp.coeFn_add (a.prod x) (a.prod y)] with t h i j e k
        rw [h,k,Pi.add_apply,i,j,e,Pi.add_apply,mul_add]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [a.prod_val (c • x),a.prod_val x,Lp.coeFn_smul c x,
          Lp.coeFn_smul c (a.prod x)] with t h i e k
        rw [h,k,Pi.smul_apply,i,e,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  A.mkContinuous 1 a.le

theorem compatible : Compatible a.op a.op := by
  intro x φ h g M hg hb v hv
  have b (t) : ‖a.m t * g t‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a.bound t)).trans (hb t)
  have e : a.prod v =ᵐ[half] (fun t => a.m t * g t) := by
    filter_upwards [a.prod_val v,hv] with t h k
    rw [h,k]
  refine (h _ M (a.integrable hg) b _ e).trans ?_
  change (∫ t, a.m t * g t * x t ∂half) = ∫ t, g t * a.prod x t ∂half
  apply integral_congr_ae
  filter_upwards [a.prod_val x] with t ht
  rw [ht,mul_assoc,mul_left_comm]

def pair : Duo := ⟨a.op,a.op,a.compatible,a.compatible⟩

theorem action (f : Functions X) (x : E) :
    f.val (X.lift a.pair x) =ᵐ[half] (fun t => a.m t * f.val x t) := by
  refine integral_unique (f.finite _) (fun u hu ht => a.integrable (f.finite x u hu ht)) ?_
  intro z
  rw [← f.test,Exact.read_lift,Duo.act_eval,f.test]
  change (∫ t, a.prod (vec z) t * f.val x t ∂half) = _
  apply integral_congr_ae
  filter_upwards [a.prod_val (vec z)] with t ht
  rw [ht,mul_assoc,mul_left_comm]

theorem contract (X : Exact E) (x : E) : ‖X.lift a.pair x‖ ≤ ‖x‖ := by
  have b : ‖a.op‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one a.le
  exact ((X.lift a.pair).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (X.bound _ ⟨b,b⟩))

end Mult
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
