module
public import HighValues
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


theorem Density.finite_high (d : Density f φ y) (hS : BuiltPair S.A S.B) :
    half {t | cutoffHeight X φ ≤ ‖y t‖} ≤ 1 := by
  let U := {t | cutoffHeight X φ ≤ ‖y t‖}
  let V := fun n : ℕ => U ∩ Set.Icc (-(n:ℝ)) (n:ℝ)
  have hu : MeasurableSet U := measurableSet_le measurable_const d.meas.norm
  have mon : Monotone V := by
    intro i j h t ht
    have l : (i:ℝ) ≤ j := by exact_mod_cast h
    exact ⟨ht.1,le_trans (neg_le_neg l) ht.2.1,ht.2.2.trans l⟩
  have sub : U ⊆ ⋃ n, V n := by
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact Set.mem_iUnion.mpr ⟨n,ht,abs_le.mp hn.le⟩
  apply le_trans (measure_mono sub)
  rw [mon.measure_iUnion]
  apply iSup_le
  intro n
  apply d.high_bound hS (hu.inter measurableSet_Icc)
  · exact (measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top
  · exact fun t ht => ht.1

theorem Density.asSum (d : Density f φ y) (hS : BuiltPair S.A S.B) :
    SumProbe (dualProbe X φ) := by
  let K := cutoffHeight X φ
  let U := {t | K ≤ ‖y t‖}
  have hu : MeasurableSet U := measurableSet_le measurable_const d.meas.norm
  obtain ⟨a,ha⟩ := test_set U hu (lt_of_le_of_lt (d.finite_high hS) ENNReal.one_lt_top)
  have hi : Integrable (U.indicator y) half := by
    apply (d.core_product a).congr
    filter_upwards [ha] with t ht
    rw [ht]
    by_cases he : t ∈ U <;> simp [he]
  let b := Uᶜ.indicator y
  have bm : AEStronglyMeasurable b half := (d.meas.indicator hu.compl).aestronglyMeasurable
  have bp : 0 ≤ K := by unfold K cutoffHeight; positivity
  have hb : ∀ᵐ t ∂half, ‖b t‖ ≤ K := by
    refine Eventually.of_forall fun t => ?_
    by_cases he : t ∈ U
    · simpa [b,he] using bp
    simpa [b,he] using (le_of_not_ge he : ‖y t‖ ≤ K)
  refine ⟨hi.toL1 _,boundedRow bm hb,?_⟩
  apply LinearMap.ext
  intro z
  rw [d.eval_core]
  change _ = form z (hi.toL1 _) + ∫ t, b t * vec z t ∂half
  rw [core_integral hS,← integral_add
    ((L1.integrable_coeFn (hi.toL1 _)).bdd_mul (L1.integrable_coeFn (vec z)).1 (core_sup hS z))
    ((L1.integrable_coeFn (vec z)).bdd_mul bm hb)]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toL1] with t ht
  rw [ht]
  by_cases he : t ∈ U <;> simp [b,he,mul_comm]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
