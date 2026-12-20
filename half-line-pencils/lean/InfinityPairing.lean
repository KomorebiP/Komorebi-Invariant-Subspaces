module
public import WeightedDensity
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


theorem infinity_ae (y : InfinitySpace) : ∀ᵐ t ∂half, ‖y t‖ ≤ ‖y‖ := by
  simp only [← enorm_le_iff_norm_le,Lp.enorm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable y)]
  exact ae_le_eLpNormEssSup

theorem infinity_bound (y : InfinitySpace) (hC : 0 ≤ C) (h : ∀ᵐ t ∂half, ‖y t‖ ≤ C) :
    ‖y‖ ≤ C := by
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable y)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)).trans_eq
    (ENNReal.toReal_ofReal hC)

theorem infinity_integrable (y : InfinitySpace) (x : OneSpace) :
    Integrable (fun t => y t * x t) half :=
  (L1.integrable_coeFn x).bdd_mul (Lp.aestronglyMeasurable y) (infinity_ae y)

def infinityRow (y : InfinitySpace) : Row :=
  boundedRow (Lp.aestronglyMeasurable y) (infinity_ae y)

theorem infinity_eval (y : InfinitySpace) (x : OneSpace) :
    infinityRow y x = ∫ t, y t * x t ∂half := rfl

theorem infinity_row_le (y : InfinitySpace) : ‖infinityRow y‖ ≤ ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [infinity_eval,norm_one_half,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn x).norm.const_mul _)
  filter_upwards [infinity_ae y] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

theorem infinity_local (y : InfinitySpace) (s : Set ℝ) (_hs : MeasurableSet s)
    (h : half s < ∞) : IntegrableOn (⇑y) s half :=
  (integrableOn_const (C := ‖y‖) h.ne).mono' (Lp.aestronglyMeasurable y).restrict
    (ae_restrict_of_ae (infinity_ae y))

theorem infinity_inj : Function.Injective infinityRow := by
  intro y z e
  apply Lp.ext
  apply integral_unique (infinity_local y) (infinity_local z)
  intro a
  calc
    _ = infinityRow y (vec a) := integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = _ := by rw [e,infinity_eval];exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
