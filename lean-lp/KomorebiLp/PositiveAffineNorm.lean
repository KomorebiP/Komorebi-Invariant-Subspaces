import KomorebiLp.PositiveCells
import KomorebiLp.WeightedSuccessor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Integration of the weighted finite-exponent estimate over the affine cell fibers. -/

namespace KomorebiLp.PositiveAffineNorm

open MeasureTheory Set PositiveCompanion WeightedSuccessor
open scoped ENNReal BigOperators

variable {d : ℕ}

theorem lintegral_cell_fibers (cells : Fin d → Cell) (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in ⋃ i, Ico (cells i).left (cells i).right, g x) =
      ∫⁻ u in Ico (0 : ℝ) 1, ∑ i, ENNReal.ofReal (cells i).length * g ((cells i).affine u) := by
  rw [lintegral_iUnion (fun _ => measurableSet_Ico) disjoint, tsum_fintype]
  rw [lintegral_finsetSum (f := fun i u => ENNReal.ofReal (cells i).length *
      g ((cells i).affine u)) Finset.univ (fun i _ =>
    measurable_const.mul (hg.comp (cells i).affine_measurable))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_const_mul (f := fun u => g ((cells i).affine u)) _
    (hg.comp (cells i).affine_measurable)]
  exact (((cells i).affine_measurePreserving (hpos i)).lintegral_comp hg).symm.trans
    (lintegral_smul_measure _ _)

/-- For every finite real exponent at least one, the concrete affine action
decreases the corresponding power integral on its active support. -/
theorem lintegral_rpow_cellAction_le (cells : Fin d → Cell)
    (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : MatrixOp d) (hA : Bound (fun i => (cells i).length) A 1)
    (f : ℝ → ℂ) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x in ⋃ i, Ico (cells i).left (cells i).right,
      ENNReal.ofReal (‖cellAction cells (Matrix.of (entry A)) f x‖ ^ p)) ≤
    ∫⁻ x in ⋃ i, Ico (cells i).left (cells i).right, ENNReal.ofReal (‖f x‖ ^ p) := by
  let g := cellAction cells (Matrix.of (entry A)) f
  have hg : Measurable g := cellAction_measurable cells _ hf
  change (∫⁻ x in ⋃ i, Ico (cells i).left (cells i).right, ENNReal.ofReal (‖g x‖ ^ p)) ≤ _
  rw [lintegral_cell_fibers cells hpos disjoint (fun x => ENNReal.ofReal (‖g x‖ ^ p))
      (by fun_prop),
    lintegral_cell_fibers cells hpos disjoint (fun x => ENNReal.ofReal (‖f x‖ ^ p))
      (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ico (0 : ℝ) 1) measurableSet_Ico] with u hu
  let x : K d := WithLp.toLp 2 (fun j : Fin d => f ((cells j).affine u))
  have hAx (i : Fin d) : g ((cells i).affine u) = A x i := by
    have hi : (cells i).affine u ∈ Ico (cells i).left (cells i).right := by
      change u ∈ (cells i).affine ⁻¹' Ico (cells i).left (cells i).right
      rwa [(cells i).affine_preimage (hpos i)]
    rw [show g = cellAction cells (Matrix.of (entry A)) f from rfl,
      cellAction_on_cell cells disjoint _ _ hi, apply_eq_sum_entry]
    apply Finset.sum_congr rfl
    intro j _
    change entry A i j * f (((cells i).transport (cells j) ∘ (cells i).affine) u) =
      f ((cells j).affine u) * entry A i j
    rw [congrFun ((cells i).transport_comp_affine (cells j) (hpos i)) u]
    exact mul_comm _ _
  simp only [hAx]
  simp_rw [← ENNReal.ofReal_mul (hpos _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hpos i).le
      (Real.rpow_nonneg (norm_nonneg _) p)),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hpos i).le
      (Real.rpow_nonneg (norm_nonneg _) p))]
  exact ENNReal.ofReal_le_ofReal (hA.weighted_rpow_le (fun i => (hpos i).le) x hp)

/-- The bounded endpoint uses the same affine action and the absolute row estimate. -/
theorem ae_norm_cellAction_le (cells : Fin d → Cell)
    (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : MatrixOp d) (hA : Bound (fun i => (cells i).length) A 1)
    {U : Set ℝ} (hU : ∀ i, Ico (cells i).left (cells i).right ⊆ U)
    {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂volume.restrict U, ‖cellAction cells (Matrix.of (entry A)) f x‖ ≤ M := by
  have h i j :
      ∀ᵐ x ∂volume, x ∈ Ico (cells i).left (cells i).right →
        ‖f ((cells i).transport (cells j) x)‖ ≤ M := by
    apply (ae_restrict_iff' measurableSet_Ico).mp
    exact ((cells i).transport_quasiMeasurePreserving (cells j) (hpos i) (hpos j)
      (hU j)).tendsto_ae.eventually hf
  have h' := ae_all_iff.mpr (fun i : Fin d => ae_all_iff.mpr (fun j : Fin d => h i j))
  filter_upwards [h'.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le] with x hx
  by_cases hx' : ∃ i, x ∈ Ico (cells i).left (cells i).right
  · obtain ⟨i, hi⟩ := hx'
    rw [cellAction_on_cell cells disjoint _ _ hi]
    change ‖∑ j, entry A i j * f ((cells i).transport (cells j) x)‖ ≤ M
    calc
      _ ≤ ∑ j, ‖entry A i j‖ * ‖f ((cells i).transport (cells j) x)‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ
          (fun j => entry A i j * f ((cells i).transport (cells j) x))
      _ ≤ ∑ j, ‖entry A i j‖ * M := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hx i j hi) (norm_nonneg _)
      _ ≤ M := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right (hA.2.1 i) hM
  · push Not at hx'
    rw [cellAction_off_cells _ _ _ hx', norm_zero]
    exact hM

/-- The common function-level matrix action is contractive for all \(L^p\) seminorms. -/
theorem eLpNorm_cellAction_le (cells : Fin d → Cell)
    (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : MatrixOp d) (hA : Bound (fun i => (cells i).length) A 1)
    {U : Set ℝ} (hU : ∀ i, Ico (cells i).left (cells i).right ⊆ U)
    {f : ℝ → ℂ} (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hmem : MemLp f p (volume.restrict U)) :
    eLpNorm (cellAction cells (Matrix.of (entry A)) f) p (volume.restrict U) ≤
      eLpNorm f p (volume.restrict U) := by
  let V := ⋃ i, Ico (cells i).left (cells i).right
  let g := cellAction cells (Matrix.of (entry A)) f
  have hg : Measurable g := cellAction_measurable cells _ hf
  change eLpNorm g p (volume.restrict U) ≤ _
  by_cases htop : p = ∞
  · subst p
    have hbound := ae_norm_cellAction_le cells hpos disjoint A hA hU
      (by rw [← toReal_eLpNorm]; exact ENNReal.toReal_nonneg :
        0 ≤ lpNorm f ∞ (volume.restrict U)) (ae_le_lpNorm_exponent_top hmem)
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_bound hbound).trans_eq
      (by rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top])
  · have hsub : V ⊆ U := iUnion_subset hU
    have hV : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_Ico
    have hzero : V.indicator g = g := by
      funext x
      by_cases hx : x ∈ V
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        exact (cellAction_off_cells _ _ _ (fun i hi => hx (mem_iUnion_of_mem i hi))).symm
    conv_lhs => rw [← hzero, eLpNorm_indicator_eq_eLpNorm_restrict hV,
      Measure.restrict_restrict_of_subset hsub]
    apply le_trans _ (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl))
    have hp₀ : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
    have hp₁ : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono htop hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ htop hg.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ htop hf.aestronglyMeasurable]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p.toReal)]
    exact lintegral_rpow_cellAction_le cells hpos disjoint A hA f hf hp₁

section Operator

variable (cells : Fin d → Cell) (hpos : ∀ i, 0 < (cells i).length)
  (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
    (Ico (cells j).left (cells j).right))
  (A : MatrixOp d) (hA : Bound (fun i => (cells i).length) A 1)
  {U : Set ℝ} (hU : ∀ i, Ico (cells i).left (cells i).right ⊆ U)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "M" => (Matrix.of (entry A))
local notation "μ" => (volume.restrict U)

include hpos disjoint hA hU in
theorem memLp_cellAction (f : Lp ℂ p μ) : MemLp (cellAction cells M f) p μ :=
  (eLpNorm_cellAction_le cells hpos disjoint A hA hU (Lp.stronglyMeasurable f).measurable
    Fact.out (Lp.memLp f)).trans_lt (Lp.memLp f).eLpNorm_lt_top

private noncomputable def actionValue (f : Lp ℂ p μ) : Lp ℂ p μ :=
  (memLp_cellAction cells hpos disjoint A hA hU f).toLp _

theorem actionValue_coe (f : Lp ℂ p μ) :
    actionValue cells hpos disjoint A hA hU f =ᵐ[μ] cellAction cells M f :=
  (memLp_cellAction cells hpos disjoint A hA hU f).coeFn_toLp

/-- The affine cell action descends to a contraction on the actual \(L^p\) equivalence classes. -/
noncomputable def cellOperator : Lp ℂ p μ →L[ℂ] Lp ℂ p μ := by
  let V := actionValue cells hpos disjoint A hA hU (p := p)
  have hV (f : Lp ℂ p μ) : V f =ᵐ[μ] cellAction cells M f :=
    actionValue_coe cells hpos disjoint A hA hU f
  let L : Lp ℂ p μ →ₗ[ℂ] Lp ℂ p μ :=
    { toFun := V
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := cellAction_congr_ae cells hpos disjoint M hU (Lp.coeFn_add f g)
        change cellAction cells M ((f + g : Lp ℂ p μ) : ℝ → ℂ) =ᵐ[μ]
          cellAction cells M (fun x => f x + g x) at h1
        rw [cellAction_add] at h1
        exact (hV (f + g)).trans (h1.trans (((hV f).add (hV g)).symm.trans
          (Lp.coeFn_add (V f) (V g)).symm))
      map_smul' := fun c f => by
        apply Lp.ext
        have h1 := cellAction_congr_ae cells hpos disjoint M hU (Lp.coeFn_smul c f)
        change cellAction cells M ((c • f : Lp ℂ p μ) : ℝ → ℂ) =ᵐ[μ]
          cellAction cells M (fun x => c * f x) at h1
        rw [cellAction_smul] at h1
        refine (hV (c • f)).trans (h1.trans ?_)
        filter_upwards [hV f, Lp.coeFn_smul c (V f)] with x hfx hcx
        simp [hcx, hfx] }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  change ‖V f‖ ≤ ‖f‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hV f)]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
  exact eLpNorm_cellAction_le cells hpos disjoint A hA hU (Lp.stronglyMeasurable f).measurable
    Fact.out (Lp.memLp f)

theorem cellOperator_coe (f : Lp ℂ p μ) :
    cellOperator cells hpos disjoint A hA hU f =ᵐ[μ] cellAction cells M f :=
  actionValue_coe cells hpos disjoint A hA hU f

theorem norm_cellOperator_le : ‖cellOperator cells hpos disjoint A hA hU (p := p)‖ ≤ 1 := by
  unfold cellOperator
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem cellOperator_agrees {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℂ p μ) (g : Lp ℂ q μ) (hfg : f =ᵐ[μ] g) :
    cellOperator cells hpos disjoint A hA hU f =ᵐ[μ]
      cellOperator cells hpos disjoint A hA hU g :=
  (cellOperator_coe cells hpos disjoint A hA hU f).trans
    ((cellAction_congr_ae cells hpos disjoint M hU hfg).trans
      (cellOperator_coe cells hpos disjoint A hA hU g).symm)

end Operator

end KomorebiLp.PositiveAffineNorm
