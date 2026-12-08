import KomorebiLp.PositiveLebesgueTower
import KomorebiLp.PositiveAffinePairing

/-! The concrete stage preadjoints, and weak-* continuity of the bounded endpoint. -/

namespace KomorebiLp.PositiveWeakLimit

open MeasureTheory Set Filter PositiveCompanion WeightedSuccessor PositiveMatrixTower
  PositiveLebesgueTower PositivePreadjoint
open scoped ENNReal Topology ComplexOrder

noncomputable def preStage (n : ℕ) : Space 1 →L[ℂ] Space 1 :=
  realize n (transpose (weights n) (normStages n).op)
    (bound_transpose (cell_length_pos n) (normStages n).bound_one)

noncomputable abbrev B : Space ∞ →L[ℂ] Space 1 →L[ℂ] ℂ :=
  WeakEndpoint.integralPairing μ ∞ 1

private theorem integral_eq_on_cells (n : ℕ) (F : ℝ → ℂ)
    (hzero : ∀ x ∉ (⋃ i, Ico (cell n i).left (cell n i).right), F x = 0) :
    (∫ x, F x ∂μ) = ∫ x in ⋃ i, Ico (cell n i).left (cell n i).right, F x := by
  let V := ⋃ i, Ico (cell n i).left (cell n i).right
  have hm : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hsub : V ⊆ Icc (0 : ℝ) 1 := iUnion_subset (cell_in_unit n)
  have hF : V.indicator F = F := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hzero x hx]
  change (∫ x, F x ∂μ) = ∫ x in V, F x
  conv_lhs => rw [← hF, integral_indicator hm, Measure.restrict_restrict_of_subset hsub]

theorem matrix_pair {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (n : ℕ) (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (f : Space p) (g : Space q) :
    WeakEndpoint.integralPairing μ p q (realize n A hA f) g =
      WeakEndpoint.integralPairing μ p q f
        (realize n (transpose (weights n) A) (bound_transpose (cell_length_pos n) hA) g) := by
  let A' := transpose (weights n) A
  have hA' := bound_transpose (cell_length_pos n) hA
  let F : ℝ → ℂ := fun x => cellAction (cell n) (Matrix.of (entry A)) f x * g x
  let G : ℝ → ℂ := fun x => f x * cellAction (cell n) (Matrix.of (entry A')) g x
  have hF := (realize_coe n A hA f).mul (Filter.EventuallyEq.rfl (f := (g : ℝ → ℂ)))
  have hG := (Filter.EventuallyEq.rfl (f := (f : ℝ → ℂ))).mul (realize_coe n A' hA' g)
  have hFI : Integrable F μ :=
    (memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp (realize n A hA f)) (Lp.memLp g))).congr hF
  have hGI : Integrable G μ :=
    (memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp f) (Lp.memLp (realize n A' hA' g)))).congr hG
  have hFzero (x : ℝ) (hx : x ∉ ⋃ i, Ico (cell n i).left (cell n i).right) : F x = 0 := by
    dsimp only [F]
    rw [cellAction_off_cells _ _ _ (fun i hi => hx (mem_iUnion_of_mem i hi)), zero_mul]
  have hGzero (x : ℝ) (hx : x ∉ ⋃ i, Ico (cell n i).left (cell n i).right) : G x = 0 := by
    dsimp only [G]
    rw [cellAction_off_cells _ _ _ (fun i hi => hx (mem_iUnion_of_mem i hi)), mul_zero]
  rw [WeakEndpoint.integralPairing_apply, WeakEndpoint.integralPairing_apply]
  calc
    _ = ∫ x, F x ∂μ := integral_congr_ae hF
    _ = ∫ x in ⋃ i, Ico (cell n i).left (cell n i).right, F x :=
      integral_eq_on_cells n F hFzero
    _ = ∫ x in ⋃ i, Ico (cell n i).left (cell n i).right, G x := by
      apply PositiveAffinePairing.integral_cellAction_adjoint _ (cell_length_pos n)
        (cell_real_disjoint n) A f g
      · intro i
        have h := hFI.integrableOn (s := Ico (cell n i).left (cell n i).right)
        rwa [IntegrableOn, Measure.restrict_restrict_of_subset (cell_in_unit n i)] at h
      · intro i
        have h := hGI.integrableOn (s := Ico (cell n i).left (cell n i).right)
        rwa [IntegrableOn, Measure.restrict_restrict_of_subset (cell_in_unit n i)] at h
    _ = ∫ x, G x ∂μ := (integral_eq_on_cells n G hGzero).symm
    _ = _ := (integral_congr_ae hG).symm

theorem stage_pair (n : ℕ) (f : Space ∞) (g : Space 1) :
    B ((normLimitData ∞).op n f) g = B f (preStage n g) :=
  matrix_pair n _ _ f g

theorem preStage_step (n : ℕ) :
    ‖preStage (n + 1) - preStage n‖ ≤ (normLimitData ∞).delta n := by
  apply realize_matrixStep_le (p := 1) n _ _ _ _ (normLimit_delta_pos n)
  have h := bound_transpose (w := weights (n + 1)) (cell_length_pos (n + 1))
    (normLimit_matrixStep n)
  have he : transpose (weights (n + 1)) (repeated (normStages n)) =
      (show MatrixOp (dim (n + 1)) from
        (standardCopies (dim n)).alpha (transpose (weights n) (normStages n).op)) :=
    transpose_repeat n (normStages n).op
  rw [transpose_sub, he] at h
  exact h

/-- The common norm limit at infinity is weak-* continuous for the concrete integral pairing. -/
theorem endpoint_continuous (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) :
    Continuous (WeakEndpoint.weakAction B T) := by
  let := space_nontrivial ∞
  obtain ⟨T', _, hT', _, _, _, hcont⟩ := (normLimitData ∞).exists_weak_endpoint B
    preStage preStage_step stage_pair
  exact tendsto_nhds_unique hT' hT ▸ hcont

/-- The positive norm-limit family with its actual weak-* continuous endpoint. -/
theorem exists_common_weakly_continuous_limit :
    ∃ T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Space p →L[ℂ] Space p,
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖T p‖ ≤ 1 ∧ spectralRadius ℂ (T p) = 0 ∧
        ∀ f : Space p, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T p f x) ∧
      (∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : Space p) (y : Space q),
        x =ᵐ[μ] y → T p x =ᵐ[μ] T q y) ∧
      Continuous (WeakEndpoint.weakAction B (T ∞)) := by
  obtain ⟨T, hT, hagree⟩ := exists_common_norm_limit
  refine ⟨T, ?_, hagree, endpoint_continuous (T ∞) (hT ∞).1⟩
  intro p _
  exact ⟨(hT p).2.1, (hT p).2.2, fun f hf => norm_limit_nonneg p (T p) (hT p).1 f hf⟩

end KomorebiLp.PositiveWeakLimit
