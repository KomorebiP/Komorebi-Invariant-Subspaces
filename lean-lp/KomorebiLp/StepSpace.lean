import KomorebiLp.Dyadic
import KomorebiLp.Statement
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Finite disjoint step-function charts for the Lebesgue model. -/

namespace KomorebiLp.StepSpace

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {α ι 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] [RCLike 𝕜]
variable {μ : Measure α} {p : ℝ≥0∞}

variable (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i))
variable (hfin : ∀ i, μ (s i) ≠ ⊤)

noncomputable def step (c : ι → 𝕜) : Lp 𝕜 p μ :=
  ∑ i, indicatorConstLp p (hs i) (hfin i) (c i)

theorem coe_step (c : ι → 𝕜) :
    ⇑(step s hs hfin c : Lp 𝕜 p μ) =ᵐ[μ] fun x => ∑ i, (s i).indicator (fun _ => c i) x := by
  unfold step
  have h₁ := Lp.coeFn_finsetSum Finset.univ
    (fun i => indicatorConstLp p (hs i) (hfin i) (c i))
  have h₂ : (∑ i, (⇑(indicatorConstLp p (hs i) (hfin i) (c i)) : α → 𝕜)) =ᵐ[μ]
      ∑ i, (s i).indicator (fun _ => c i) :=
    eventuallyEq_sum (fun _ _ => indicatorConstLp_coeFn)
  exact (h₁.trans h₂).mono fun x h => by simpa only [Finset.sum_apply] using h

omit [MeasurableSpace α] in
theorem rpow_enorm_step_pointwise (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (c : ι → 𝕜) {q : ℝ} (hq : 0 < q) (x : α) :
    ‖∑ i, (s i).indicator (fun _ => c i) x‖ₑ ^ q =
      ∑ i, (s i).indicator (fun _ => ‖c i‖ₑ ^ q) x := by
  classical
  by_cases h : ∃ j, x ∈ s j
  · obtain ⟨j, hj⟩ := h
    have hn (i : ι) (hij : i ≠ j) : x ∉ s i := fun hi => (Set.disjoint_left.mp (hd hij)) hi hj
    have hv : (∑ i, (s i).indicator (fun _ => c i) x) = c j := by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hi
        simp [hn i hi]
      · simp
    rw [hv, Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      simp [hn i hi]
    · simp
  · push Not at h
    simp [h, ENNReal.zero_rpow_of_pos hq]

theorem lintegral_rpow_enorm_step (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (c : ι → 𝕜) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ‖(step s hs hfin c : Lp 𝕜 p μ) x‖ₑ ^ q ∂μ =
      ∑ i, ‖c i‖ₑ ^ q * μ (s i) := by
  calc
    _ = ∫⁻ x, ∑ i, (s i).indicator (fun _ => ‖c i‖ₑ ^ q) x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [coe_step s hs hfin c (p := p)] with x hx
      rw [hx, rpow_enorm_step_pointwise s hd c hq]
    _ = ∑ i, ∫⁻ x, (s i).indicator (fun _ => ‖c i‖ₑ ^ q) x ∂μ := by
      exact lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hs i))
    _ = _ := by simp only [lintegral_indicator_const (hs _)]

/-- Every cell indicator is an exact linear operation in the scalar value. -/
theorem smul_indicatorConstLp {S : Set α} (hS : MeasurableSet S) (hSfin : μ S ≠ ⊤)
    (a c : 𝕜) :
    a • indicatorConstLp p hS hSfin c = indicatorConstLp p hS hSfin (a * c) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (indicatorConstLp p hS hSfin c),
    indicatorConstLp_coeFn (c := c) (hs := hS) (hμs := hSfin) (p := p),
    indicatorConstLp_coeFn (c := a * c) (hs := hS) (hμs := hSfin) (p := p)] with x h₀ h₁ h₂
  rw [h₀, h₂]
  change a * (indicatorConstLp p hS hSfin c) x = _
  by_cases hx : x ∈ S <;> simp [h₁, hx]

noncomputable def stepLinear : PiLp p (fun _ : ι => 𝕜) →ₗ[𝕜] Lp 𝕜 p μ where
  toFun c := step s hs hfin (fun i => c i)
  map_add' c e := by
    unfold step
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => indicatorConstLp_add.symm
  map_smul' a c := by
    unfold step
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_indicatorConstLp (p := p) (hs i) (hfin i) a (c i)).symm

section FiniteExponent

variable [Fact (1 ≤ p)]

theorem norm_step_equal_measure (hp : p ≠ ⊤)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (w : ℝ) (hw : 0 ≤ w)
    (hm : ∀ i, μ (s i) = ENNReal.ofReal w) (c : PiLp p (fun _ : ι => 𝕜)) :
    ‖stepLinear s hs hfin c‖ = w ^ (1 / p.toReal) * ‖c‖ := by
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  have hp₀ : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hr).1.ne'
  change ‖step s hs hfin (fun i => c i)‖ = _
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (Lp.aestronglyMeasurable _)]
  rw [lintegral_rpow_enorm_step s hs hfin hd (fun i => c i) hr, ← ENNReal.toReal_rpow]
  rw [ENNReal.toReal_sum (fun i _ => by
    have : μ (s i) ≠ ⊤ := hfin i
    finiteness)]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, hm, ENNReal.toReal_ofReal hw]
  rw [← Finset.sum_mul, Real.mul_rpow (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (c i)) _)) hw]
  rw [PiLp.norm_eq_sum hr]
  exact mul_comm _ _

/-- Normalization of the cell indicators produces the finite ℓᵖ chart. -/
noncomputable def isometricChart (hp : p ≠ ⊤)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (w : ℝ) (hw : 0 < w)
    (hm : ∀ i, μ (s i) = ENNReal.ofReal w) :
    PiLp p (fun _ : ι => 𝕜) →ₗᵢ[𝕜] Lp 𝕜 p μ where
  toLinearMap := (↑((w ^ (1 / p.toReal))⁻¹) : 𝕜) • stepLinear s hs hfin
  norm_map' c := by
    change ‖(↑((w ^ (1 / p.toReal))⁻¹) : 𝕜) • stepLinear s hs hfin c‖ = _
    have hwq : 0 < w ^ (1 / p.toReal) := Real.rpow_pos_of_pos hw _
    rw [norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hwq.le), norm_step_equal_measure s hs hfin hp hd w hw.le hm]
    rw [← mul_assoc, inv_mul_cancel₀ hwq.ne', one_mul]

end FiniteExponent

section HalfLine

noncomputable abbrev halfMeasure : Measure ℝ := volume.restrict (Set.Ioi 0)

theorem halfMeasure_cell (n k : ℕ) :
    halfMeasure (Dyadic.cell n k) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
  have he : Dyadic.cell n k ∩ Set.Ioi (0 : ℝ) = Dyadic.cell n k \ {0} := by
    ext x
    constructor
    · rintro ⟨hx, hpos⟩
      exact ⟨hx, by exact ne_of_gt hpos⟩
    · rintro ⟨hx, hne⟩
      have hx' : 0 ≤ x := (by positivity : 0 ≤ (k : ℝ) / 2 ^ n).trans hx.1
      exact ⟨hx, lt_of_le_of_ne hx' (Ne.symm hne)⟩
  rw [halfMeasure, Measure.restrict_apply (Dyadic.measurableSet_cell n k), he,
    measure_sdiff_null (measure_singleton (0 : ℝ)), Dyadic.volume_cell]

/-- The first d normalized dyadic cells in the half-line model. -/
noncomputable def dyadicChart [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n d : ℕ) :
    PiLp p (fun _ : Fin d => 𝕜) →ₗᵢ[𝕜] HalfLineLp 𝕜 p :=
  isometricChart (μ := halfMeasure) (fun i : Fin d => Dyadic.cell n i)
    (fun i => Dyadic.measurableSet_cell n i)
    (fun i => (halfMeasure_cell n i).trans_ne ENNReal.ofReal_ne_top)
    hp (fun _ _ hij => Dyadic.cells_disjoint n (fun h => hij (Fin.ext h))) _
    (by positivity) (fun i => halfMeasure_cell n i)

end HalfLine

end KomorebiLp.StepSpace
