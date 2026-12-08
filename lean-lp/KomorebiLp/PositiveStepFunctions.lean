import KomorebiLp.PositiveLebesgueTower
import KomorebiLp.StepSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Cell averages on the actual affine partitions, independent of the exponent. -/

namespace KomorebiLp.PositiveStepFunctions

open MeasureTheory Set Filter PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
open scoped ENNReal BigOperators

instance : IsFiniteMeasure μ := ⟨by simp [μ]⟩

def region (n : ℕ) (i : Fin (dim n)) : Set ℝ :=
  Ico (cell n i).left (cell n i).right

theorem region_measurable (n : ℕ) (i : Fin (dim n)) : MeasurableSet (region n i) :=
  measurableSet_Ico

theorem measure_region (n : ℕ) (i : Fin (dim n)) : μ (region n i) = ENNReal.ofReal (weights n i) := by
  rw [show μ = volume.restrict (Icc 0 1) from rfl, Measure.restrict_apply (region_measurable n i),
    inter_eq_left.mpr (show region n i ⊆ Icc 0 1 from cell_in_unit n i)]
  exact Real.volume_Ico

theorem real_measure_region (n : ℕ) (i : Fin (dim n)) : μ.real (region n i) = weights n i := by
  rw [measureReal_def, measure_region,
    ENNReal.toReal_ofReal (show 0 ≤ weights n i from (cell_length_pos n i).le)]

theorem region_ne_zero (n : ℕ) (i : Fin (dim n)) : μ (region n i) ≠ 0 := by
  rw [measure_region]
  exact (ENNReal.ofReal_pos.mpr (cell_length_pos n i)).ne'

noncomputable def render {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) : Space p :=
  StepSpace.step (region n) (region_measurable n) (fun i => measure_ne_top μ (region n i)) (fun i => x i)

theorem render_coe {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) :
    render (p := p) n x =ᵐ[μ] fun t => ∑ i, (region n i).indicator (fun _ => x i) t :=
  StepSpace.coe_step _ _ _ _

theorem render_on {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) (i : Fin (dim n)) :
    ∀ᵐ t ∂μ.restrict (region n i), render (p := p) n x t = x i := by
  filter_upwards [ae_restrict_of_ae (render_coe (p := p) n x),
    ae_restrict_mem (region_measurable n i)] with t ht hti
  rw [ht, Finset.sum_eq_single i]
  · exact indicator_of_mem hti _
  · intro j _ hj
    exact indicator_of_notMem (fun htj => (cell_real_disjoint n hj).le_bot ⟨htj, hti⟩) _
  · simp

noncomputable def values (n : ℕ) (f : ℝ → ℂ) : K (dim n) :=
  WithLp.toLp 2 fun i => (∫ t in region n i, f t ∂μ) / (weights n i : ℂ)

@[simp] theorem values_apply (n : ℕ) (f : ℝ → ℂ) (i : Fin (dim n)) :
    values n f i = (∫ t in region n i, f t ∂μ) / (weights n i : ℂ) := rfl

theorem values_congr (n : ℕ) {f g : ℝ → ℂ} (hfg : f =ᵐ[μ] g) : values n f = values n g := by
  apply PiLp.ext
  intro i
  simp only [values_apply, integral_congr_ae (ae_restrict_of_ae hfg)]

theorem values_render {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) : values n (render (p := p) n x) = x := by
  apply PiLp.ext
  intro i
  have hw : (weights n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cell_length_pos n i).ne'
  simp only [values_apply, integral_congr_ae (render_on (p := p) n x i), integral_const,
    measureReal_restrict_apply_univ, real_measure_region, Complex.real_smul]
  field_simp

noncomputable def average {p : ℝ≥0∞} (n : ℕ) (f : Space p) : Space p := render n (values n f)

private theorem values_condExp_bot (n : ℕ) (f : ℝ → ℂ) (i : Fin (dim n)) :
    (μ.restrict (region n i))[f | ⊥] =ᵐ[μ.restrict (region n i)] fun _ => values n f i := by
  refine (condExp_bot_ae_eq f).trans (Eventually.of_forall fun _ => ?_)
  simp only [values_apply, measureReal_restrict_apply_univ, real_measure_region,
    Complex.real_smul, Complex.ofReal_inv]
  rw [div_eq_mul_inv, mul_comm]

/-- Jensen on one cell bounds the constant average in the restricted norm. -/
theorem eLpNorm_const_values_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f : Space p)
    (i : Fin (dim n)) : eLpNorm (fun _ => values n f i) p (μ.restrict (region n i)) ≤
      eLpNorm f p (μ.restrict (region n i)) := by
  have hmem := (Lp.memLp f).restrict (s := region n i)
  have hce := hmem.condExp (m := ⊥) Fact.out
  calc
    _ = eLpNorm ((μ.restrict (region n i))[f | ⊥]) p (μ.restrict (region n i)) :=
      eLpNorm_congr_ae (values_condExp_bot n f i).symm
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hce.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      apply ENNReal.ofReal_le_ofReal
      simpa only [toReal_eLpNorm] using hmem.lpNorm_condExp_le_lpNorm (m := ⊥) Fact.out

/-- The zero-extended cell average is a contraction on the entire scale. -/
theorem average_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f : Space p) :
    ‖average n f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
  by_cases hp : p = ∞
  · subst p
    have hval (i : Fin (dim n)) : ‖values n f i‖ₑ ≤ eLpNorm f ∞ μ := by
      have hν : μ.restrict (region n i) ≠ 0 := by
        intro he
        have hm := congrArg (fun m : Measure ℝ => m univ) he
        exact region_ne_zero n i (by simpa [Measure.restrict_apply_univ] using hm)
      have h := (eLpNorm_const_values_le n f i).trans
        (eLpNorm_mono_measure f Measure.restrict_le_self)
      simpa [eLpNorm_const _ ENNReal.top_ne_zero hν] using h
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [render_coe (p := ∞) n (values n f)] with t ht
    rw [show average n f t = _ from ht]
    by_cases ht' : ∃ i, t ∈ region n i
    · obtain ⟨i, hi⟩ := ht'
      rw [Finset.sum_eq_single i]
      · simpa only [indicator_of_mem hi] using hval i
      · intro j _ hj
        exact indicator_of_notMem (fun h => (cell_real_disjoint n hj).le_bot ⟨h, hi⟩) _
      · simp
    · push Not at ht'
      simp [ht']
  · have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (Lp.aestronglyMeasurable f)]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    change ∫⁻ t, ‖render (p := p) n (values n f) t‖ₑ ^ p.toReal ∂μ ≤ _
    calc
      _ = ∑ i, ‖values n f i‖ₑ ^ p.toReal * μ (region n i) :=
        StepSpace.lintegral_rpow_enorm_step (p := p) (region n) (region_measurable n)
          (fun i => measure_ne_top μ (region n i)) (cell_real_disjoint n) _ hr
      _ ≤ ∑ i, ∫⁻ t in region n i, ‖f t‖ₑ ^ p.toReal ∂μ := by
        apply Finset.sum_le_sum
        intro i _
        have h := eLpNorm_const_values_le n f i
        have hf : MemLp (⇑f) p (μ.restrict (region n i)) := (Lp.memLp f).restrict (s := region n i)
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp aestronglyMeasurable_const,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf.aestronglyMeasurable] at h
        have h' := ENNReal.rpow_le_rpow h hr.le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
          lintegral_const, Measure.restrict_apply_univ] using h'
      _ = ∫⁻ t in ⋃ i, region n i, ‖f t‖ₑ ^ p.toReal ∂μ := by
        rw [lintegral_iUnion (region_measurable n) (cell_real_disjoint n), tsum_fintype]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end KomorebiLp.PositiveStepFunctions
