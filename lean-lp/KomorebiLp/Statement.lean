import KomorebiLp.Decay
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The concrete space and the existential statement of the manuscript.
The theorem below uses explicit tower data. Constructing those data on the
Lebesgue-space model is a separate obligation.
-/

namespace KomorebiLp

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable abbrev UnitLp (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :=
  Lp 𝕜 p ((volume : Measure ℝ).restrict (Set.Ioo 0 1))

theorem unitLp_nontrivial (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Nontrivial (UnitLp 𝕜 p) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have hμ : μ Set.univ = 1 := by simp [μ, Real.volume_Ioo]
  have hf : μ Set.univ ≠ ∞ := by simp [hμ]
  let one : UnitLp 𝕜 p :=
    indicatorConstLp p MeasurableSet.univ hf (1 : 𝕜)
  have hn : ‖one‖ = 1 := by
    have hp : p ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le (Fact.out))
    have hpos : μ Set.univ ≠ 0 := by simp [hμ]
    change ‖indicatorConstLp p MeasurableSet.univ hf (1 : 𝕜)‖ = 1
    rw [norm_indicatorConstLp' hp hpos]
    simp [measureReal_def, hμ]
  exact ⟨⟨one, 0, fun he => by simp [he] at hn⟩⟩

def LpConclusion (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ T : UnitLp 𝕜 p →L[𝕜] UnitLp 𝕜 p, ‖T‖ ≤ 1 ∧
    spectralRadius 𝕜 T = 0 ∧ Limit.NoInvariant T

/-- The individual-space existence statement, with both field choices and all
finite exponents quantified. The manuscript supplies its written proof. -/
def AllFiniteLpConclusion : Prop :=
  (∀ (p : ℝ≥0∞) (hp : 1 ≤ p), p < ⊤ → @LpConclusion ℝ _ p ⟨hp⟩) ∧
  (∀ (p : ℝ≥0∞) (hp : 1 ≤ p), p < ⊤ → @LpConclusion ℂ _ p ⟨hp⟩)

/-- The half-line model used for the simultaneous compatibility assertion. -/
noncomputable abbrev HalfLineLp (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :=
  Lp 𝕜 p ((volume : Measure ℝ).restrict (Set.Ioi 0))

section Tower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

structure TowerCertificate (T : E →L[𝕜] E) where
  stages : ℕ → (E →L[𝕜] E)
  dimensions : ℕ → ℕ
  rates : ℕ → ℝ
  norm_T : ‖T‖ ≤ 1
  norm_stage : ∀ n, ‖stages n‖ ≤ 1
  dim_pos : ∀ n, 0 < dimensions n
  rate_nonneg : ∀ n, 0 ≤ rates n
  nilpotent : ∀ n, stages n ^ dimensions n = 0
  tail : ∀ n, (dimensions n : ℝ) * ‖T - stages n‖ ≤ rates n ^ dimensions n
  rates_tendsto : Tendsto rates atTop (𝓝 0)
  witnesses : ∀ (x : E) (φ : E →L[𝕜] 𝕜), x ≠ 0 → φ ≠ 0 →
    Nonempty (Limit.Witness T x φ)

theorem TowerCertificate.conclusion [CompleteSpace E] [Nontrivial E] {T : E →L[𝕜] E}
    (W : TowerCertificate T) :
    ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 ∧ Limit.NoInvariant T := by
  refine ⟨W.norm_T, ?_, Limit.noInvariant_of_witnesses T W.witnesses⟩
  exact Decay.spectralRadius_eq_zero T
    (Decay.fastDecay_of_stages T W.stages W.dimensions W.rates W.norm_T W.norm_stage
      W.dim_pos W.rate_nonneg W.nilpotent W.tail W.rates_tendsto)

end Tower

theorem lp_of_tower {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : UnitLp 𝕜 p →L[𝕜] UnitLp 𝕜 p) (W : TowerCertificate T) : LpConclusion 𝕜 p := by
  let : Nontrivial (UnitLp 𝕜 p) := unitLp_nontrivial 𝕜 p
  exact ⟨T, W.conclusion⟩

end KomorebiLp
