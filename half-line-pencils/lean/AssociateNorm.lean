module
public import PhaseAction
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

/-- The absolute-integral bound defining membership in the associate. -/
def Kothe (f : Functions X) (y : ℝ → ℂ) (C : ℝ) : Prop :=
  Measurable y ∧ (∀ x, Integrable (fun t => f.val x t * y t) half) ∧
    ∀ x, (∫ t, ‖f.val x t * y t‖ ∂half) ≤ C * ‖x‖

theorem Density.kothe (d : Density f φ y) : Kothe f y ‖φ‖ := by
  refine ⟨d.meas,d.product,fun x => ?_⟩
  let u := fun t => f.val x t * y t
  have hm : Measurable u := (f.meas x).mul d.meas
  let a : Mult := ⟨fun t => phase (u t),(Complex.measurable_ofReal.comp hm.norm).div hm,
    fun _ => phase_le _⟩
  have e : φ (X.lift a.pair x) = ((∫ t, ‖f.val x t * y t‖ ∂half : ℝ) : ℂ) := by
    rw [d.eval,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [a.action f x] with t ht
    rw [ht,mul_assoc]
    exact phase_mul (u t)
  have h := (Complex.re_le_norm _).trans ((φ.le_opNorm (X.lift a.pair x)).trans
    (mul_le_mul_of_nonneg_left (a.contract X x) (norm_nonneg _)))
  rwa [e,Complex.ofReal_re] at h

theorem Functions.add_val (f : Functions X) (x z : E) :
    f.val (x+z) =ᵐ[half] fun t => f.val x t + f.val z t := by
  refine integral_unique (f.finite _) (fun u hu ht => (f.finite x u hu ht).add (f.finite z u hu ht)) ?_
  intro a
  rw [← f.test,map_add,LinearMap.add_apply]
  have eq (v) : X.read v a = ∫ t, f.val v t * vec a t ∂half :=
    (f.test v a).trans (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))
  rw [eq,eq,← integral_add (f.core_product x a) (f.core_product z a)]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only;ring)

theorem Functions.smul_val (f : Functions X) (c : ℂ) (x : E) :
    f.val (c • x) =ᵐ[half] fun t => c * f.val x t := by
  refine integral_unique (f.finite _) (fun u hu ht => (f.finite x u hu ht).const_mul c) ?_
  intro a
  rw [← f.test,map_smul,LinearMap.smul_apply,smul_eq_mul,f.test,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

theorem Kothe.density (h : Kothe f y C) :
    ∃ φ : E →L[ℂ] ℂ, Density f φ y ∧ ‖φ‖ ≤ max C 0 := by
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∫ t, f.val x t * y t ∂half
      map_add' := by
        intro x z
        rw [← integral_add (h.2.1 x) (h.2.1 z)]
        apply integral_congr_ae
        filter_upwards [f.add_val x z] with t ht
        rw [ht,add_mul]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [f.smul_val c x] with t ht
        rw [ht,mul_assoc] }
  have b (x) : ‖L x‖ ≤ max C 0 * ‖x‖ :=
    (norm_integral_le_integral_norm _).trans ((h.2.2 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  exact ⟨L.mkContinuous _ b,⟨h.1,h.2.1,fun _ => rfl⟩,
    ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) b⟩

theorem associate_iff (f : Functions X) (y : ℝ → ℂ) {C : ℝ} (hc : 0 ≤ C) :
    Kothe f y C ↔ ∃ φ ∈ associate f, Density f φ y ∧ ‖φ‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨ψ,d,k⟩ := h.density
    exact ⟨ψ,⟨y,d⟩,d,by rwa [max_eq_left hc] at k⟩
  rintro ⟨ψ,_,d,k⟩
  exact ⟨d.meas,d.product,fun x => (d.kothe.2.2 x).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
