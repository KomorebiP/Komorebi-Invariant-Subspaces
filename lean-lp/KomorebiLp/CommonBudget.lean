import KomorebiLp.CommonMatrix
import KomorebiLp.CoefficientBudget

/-! A single coefficient budget for all geometries of a fixed real matrix. -/

namespace KomorebiLp.CommonBudget

open CommonMatrix
open scoped ENNReal Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Valid (𝕜 : Type*) [RCLike 𝕜] (T : Matrix ι ι ℝ) (L : ℝ) : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Space 𝕜 p ι →L[𝕜] Space 𝕜 p ι),
    A ∈ LinearMap.range (CoefficientBudget.squareEval (realAction T)) → ‖A‖ ≤ 1 →
    ∃ r : 𝕜[X], Polynomial.aeval (realAction T) (Polynomial.X ^ 2 * r) = A ∧ Split.weightedCost r ≤ L

theorem exists_valid (𝕜 : Type*) [RCLike 𝕜] (T : Matrix ι ι ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ Valid 𝕜 T L := by
  let : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let S := realAction (𝕜 := 𝕜) (p := 1) T
  let C : ℝ := (Fintype.card ι : ℝ) ^ 2
  obtain ⟨L, hL, hbudget⟩ := CoefficientBudget.exists_coefficient_budget_of_bound S C (by positivity)
  refine ⟨L, hL, ?_⟩
  intro p inst A hA hn
  let G := (recode (𝕜 := 𝕜) (ι := ι) (p := p) 1).conjContinuousAlgEquiv.toAlgEquiv
  let B := (action (p := p)).symm A
  have hB : G A = action (p := 1) B := by
    rw [← conjugate_action (p := p) 1 B, RingEquiv.apply_symm_apply]
  have hT : G (realAction T) = S := conjugate_action (p := p) 1 _
  have hnorm : ‖G A‖ ≤ C := by
    rw [hB]
    apply (norm_action_compare (p := 1) (q := p) B).trans
    rw [RingEquiv.apply_symm_apply]
    exact mul_le_of_le_one_right (by positivity) hn
  have hrange : G A ∈ LinearMap.range (CoefficientBudget.squareEval S) := by
    obtain ⟨r, hr⟩ := hA
    refine ⟨r, ?_⟩
    rw [CoefficientBudget.squareEval_apply] at hr ⊢
    rw [← hT, Polynomial.aeval_algHom_apply G (realAction (p := p) T) _, hr]
  obtain ⟨r, hr, hc⟩ := hbudget _ hrange hnorm
  refine ⟨r, G.injective ?_, hc⟩
  rw [← Polynomial.aeval_algHom_apply G (realAction (p := p) T) _, hT]
  exact hr

theorem exists_common (T : Matrix ι ι ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ Valid ℝ T L ∧ Valid ℂ T L := by
  obtain ⟨Lr, hLr, hr⟩ := exists_valid ℝ T
  obtain ⟨Lc, _, hc⟩ := exists_valid ℂ T
  refine ⟨max Lr Lc, hLr.trans (le_max_left _ _), ?_, ?_⟩
  · intro p inst A hA hnorm
    obtain ⟨r, her, hcost⟩ := hr p A hA hnorm
    exact ⟨r, her, hcost.trans (le_max_left _ _)⟩
  · intro p inst A hA hnorm
    obtain ⟨r, her, hcost⟩ := hc p A hA hnorm
    exact ⟨r, her, hcost.trans (le_max_right _ _)⟩

end KomorebiLp.CommonBudget
