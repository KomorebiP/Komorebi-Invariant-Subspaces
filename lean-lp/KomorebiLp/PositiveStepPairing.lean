import KomorebiLp.PositiveStepFunctions
import KomorebiLp.PositiveWeakLimit

/-! Exact pairing identities on step functions and their images by affine matrices. -/

namespace KomorebiLp.PositiveStepPairing

open MeasureTheory Set PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
  PositiveStepFunctions PositiveReach WeightedSuccessor PositivePreadjoint
open scoped ENNReal BigOperators

theorem norm_render_one (n : ℕ) (x : K (dim n)) : ‖render (p := 1) n x‖ = mass (weights n) x := by
  have he : ∫⁻ t, ‖render (p := 1) n x t‖ₑ ^ (1 : ℝ) ∂μ = ∑ i, ‖x i‖ₑ ^ (1 : ℝ) * μ (region n i) :=
    StepSpace.lintegral_rpow_enorm_step (p := 1) (region n) (region_measurable n)
      (fun i => measure_ne_top μ (region n i)) (cell_real_disjoint n) _ zero_lt_one
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.rpow_one] at he
  rw [he, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (enorm_ne_top) (measure_ne_top μ _))]
  simp only [mass, ENNReal.toReal_mul, toReal_enorm, ← measureReal_def, real_measure_region]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem realize_render {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (x : K (dim n)) :
    realize (p := p) n A hA (render n x) = render n (A x) := by
  let h : ℝ → ℂ := fun t => ∑ i, (region n i).indicator (fun _ => x i) t
  have hcell (i : Fin (dim n)) {t : ℝ} (ht : t ∈ region n i) : h t = x i := by
    unfold h
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem ht _
    · intro j _ hj
      exact indicator_of_notMem (fun h => (cell_real_disjoint n hj).le_bot ⟨h, ht⟩) _
    · simp
  apply Lp.ext
  refine (realize_coe n A hA _).trans ((cellAction_congr_ae _ (cell_length_pos n)
    (cell_real_disjoint n) _ (cell_in_unit n) (render_coe n x)).trans ?_)
  filter_upwards [render_coe (p := p) n (A x)] with t ht
  rw [ht]
  by_cases hm : ∃ i, t ∈ region n i
  · obtain ⟨i, hi⟩ := hm
    have hy : (∑ j, (region n j).indicator (fun _ => (A x) j) t) = (A x) i := by
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hj
        exact indicator_of_notMem (fun h => (cell_real_disjoint n hj).le_bot ⟨h, hi⟩) _
      · simp
    rw [cellAction_on_cell (cell n) (cell_real_disjoint n) _ _ hi, hy, apply_eq_sum_entry]
    apply Finset.sum_congr rfl
    intro j _
    change Matrix.of (entry A) i j * h ((cell n i).transport (cell n j) t) = _
    rw [hcell j ((cell n i).transport_mem (cell n j) (cell_length_pos n i)
      (cell_length_pos n j) hi)]
    exact mul_comm _ _
  · push Not at hm
    rw [cellAction_off_cells _ _ _ hm]
    simp [hm]

theorem integral_render_mul {p : ℝ≥0∞} (n : ℕ) (x : K (dim n))
    {g : ℝ → ℂ} (hg : Integrable g μ) :
    (∫ t, render (p := p) n x t * g t ∂μ) = pair (weights n) x (values n g) := by
  have he : (fun t => render (p := p) n x t * g t) =ᵐ[μ]
      fun t => ∑ i, (region n i).indicator (fun u => x i * g u) t := by
    filter_upwards [render_coe (p := p) n x] with t ht
    rw [ht, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ∈ region n i <;> simp [indicator, h]
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => (hg.const_mul _).indicator (region_measurable n i))]
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (region_measurable n i), integral_const_mul, values_apply]
  have hw : (weights n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cell_length_pos n i).ne'
  field_simp

theorem pair_project_right {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (n : ℕ) (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (f : Space p) (g : Space q) :
    WeakEndpoint.integralPairing μ p q (realize n A hA f) (average n g) =
      pair (weights n) (A (values n f)) (values n g) := by
  rw [PositiveWeakLimit.matrix_pair n A hA, average, realize_render, WeakEndpoint.integralPairing_apply]
  simp_rw [mul_comm (f _)]
  rw [integral_render_mul n _ ((Lp.memLp f).integrable Fact.out)]
  unfold pair
  calc
    _ = ∑ i, (weights n i : ℂ) * values n f i * (transpose (weights n) A (values n g)) i :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := (weighted_pair_transpose (weights n) (cell_length_pos n) A (values n f) (values n g)).symm

end KomorebiLp.PositiveStepPairing
