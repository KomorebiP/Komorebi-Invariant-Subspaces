module
public import OrderDensity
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


theorem below_indicator (a z : Core) (ha : 0 < ‖vec a‖) (hb : ‖form a‖ ≤ 1)
    (he : ‖form a (vec a)‖ = ‖vec a‖) (hz : ‖vec z‖ ≤ ‖vec a‖) (hu : ‖form z‖ ≤ 1)
    (eq : fromOne (vec z) = fromRow (form z)) :
    KBelow (fromOne (vec z)) (fromOne (vec a)) 1 := by
  intro t ht x φ h ε hε
  have k := DFunLike.congr_fun h a
  change form a (vec a) = form a x + φ (vec a) at k
  have l := ((form a).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have u := (norm_add_le (form a x) (φ (vec a))).trans (add_le_add l (φ.le_opNorm (vec a)))
  rw [← k,he] at u
  rw [one_mul]
  rcases le_total ‖vec a‖ t with e|e
  · refine ⟨vec z,0,?_,?_⟩
    · have f : fromRow 0 = 0 := rfl
      rw [f,add_zero]
    rw [norm_zero,mul_zero,add_zero]
    linarith [mul_le_mul_of_nonneg_left e (norm_nonneg φ)]
  · refine ⟨0,form z,?_,?_⟩
    · have f : fromOne 0 = 0 := LinearMap.ext fun a => map_zero (form a)
      rw [f,zero_add,eq]
    rw [norm_zero,zero_add]
    apply (mul_le_of_le_one_right ht.le hu).trans
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left u ht.le,mul_le_mul_of_nonneg_right e (norm_nonneg x),
      mul_pos ha hε]

def smallSet (n : ℕ) := Set.Ioc (0:ℝ) (rate n)

def smallFn (n : ℕ) := (smallSet n).indicator (fun _ => (1:ℂ))

theorem small_integrable (n : ℕ) : Integrable (smallFn n) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)

theorem small_bound (n : ℕ) (t) : ‖smallFn n t‖ ≤ 1 := by
  by_cases h : t ∈ smallSet n <;> simp [smallFn,h]

def smallCore (n : ℕ) := ofFunction (small_integrable n) (small_bound n)

theorem small_core_ae (n : ℕ) : vec (smallCore n) =ᵐ[half] smallFn n :=
  vec_function _ _

theorem small_size (n : ℕ) : half.real (smallSet n) = rate n := by
  rw [Measure.real,half,smallSet,Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (show Set.Ioc (0:ℝ) (rate n) ⊆ Set.Ici 0 from
      fun _ h => h.1.le),Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (rate_pos n).le]

theorem small_mass (n : ℕ) : ‖vec (smallCore n)‖ = rate n := by
  rw [norm_one_half]
  have h : (∫ t, ‖vec (smallCore n) t‖ ∂half) =
      ∫ t, (smallSet n).indicator (fun _ => (1:ℝ)) t ∂half := by
    apply integral_congr_ae
    filter_upwards [small_core_ae n] with t ht
    rw [ht]
    by_cases e : t ∈ smallSet n <;> simp [smallFn,e]
  rw [h,integral_indicator_const _ (show MeasurableSet (smallSet n) from measurableSet_Ioc),small_size,smul_eq_mul,mul_one]

theorem small_self (n : ℕ) : ‖form (smallCore n) (vec (smallCore n))‖ = ‖vec (smallCore n)‖ := by
  have h : form (smallCore n) (vec (smallCore n)) =
      ∫ t, (smallSet n).indicator (fun _ => (1:ℂ)) t ∂half := by
    change (∫ t, smallFn n t * vec (smallCore n) t ∂half) = _
    apply integral_congr_ae
    filter_upwards [small_core_ae n] with t ht
    rw [ht]
    by_cases e : t ∈ smallSet n <;> simp [smallFn,e]
  rw [h,integral_indicator_const _ (show MeasurableSet (smallSet n) from measurableSet_Ioc),small_size,norm_smul,norm_one,mul_one,
    Real.norm_eq_abs,abs_of_pos (rate_pos n),small_mass]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
