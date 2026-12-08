import KomorebiLp.PositiveLebesgueTower
import Mathlib.Analysis.Complex.OperatorNorm

/-! Restrict the concrete complex positive stages and their limit to the real spaces. -/

namespace KomorebiLp.PositiveRealLimit

open MeasureTheory Filter Polynomial PositiveCompanion PositiveLebesgueTower
open scoped ENNReal Topology ComplexOrder

noncomputable abbrev RealSpace (p : ℝ≥0∞) := Lp ℝ p μ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def embed : RealSpace p →L[ℝ] Space p := Complex.ofRealCLM.compLpL p μ

noncomputable def realPart : Space p →L[ℝ] RealSpace p := Complex.reCLM.compLpL p μ

theorem embed_ae (x : RealSpace p) : embed x =ᵐ[μ] fun t => (x t : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL x

theorem realPart_ae (x : Space p) : realPart x =ᵐ[μ] fun t => (x t).re :=
  Complex.reCLM.coeFn_compLpL x

@[simp] theorem realPart_embed (x : RealSpace p) : realPart (embed x) = x := by
  apply Lp.ext
  filter_upwards [realPart_ae (embed x), embed_ae x] with t h₁ h₂
  rw [h₁, h₂, Complex.ofReal_re]

theorem norm_embed_le : ‖embed (p := p)‖ ≤ 1 := by
  exact (Complex.ofRealCLM.norm_compLpL_le (p := p) (μ := μ)).trans_eq Complex.ofRealCLM_norm

theorem norm_realPart_le : ‖realPart (p := p)‖ ≤ 1 := by
  exact (Complex.reCLM.norm_compLpL_le (p := p) (μ := μ)).trans_eq Complex.reCLM_norm

noncomputable def restrict (T : Space p →L[ℂ] Space p) : RealSpace p →L[ℝ] RealSpace p :=
  realPart.comp ((T.restrictScalars ℝ).comp embed)

theorem restrict_apply (T : Space p →L[ℂ] Space p) (x : RealSpace p) :
    restrict T x = realPart (T (embed x)) := rfl

theorem norm_restrict_le (T : Space p →L[ℂ] Space p) : ‖restrict T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  rw [restrict_apply]
  have h₁ := realPart.le_opNorm (T (embed x))
  have h₂ := T.le_opNorm (embed x)
  have h₃ := embed.le_opNorm x
  calc
    _ ≤ ‖T (embed x)‖ := h₁.trans (by
      simpa using mul_le_mul_of_nonneg_right (norm_realPart_le (p := p)) (norm_nonneg (T (embed x))))
    _ ≤ ‖T‖ * ‖embed x‖ := h₂
    _ ≤ ‖T‖ * ‖x‖ := mul_le_mul_of_nonneg_left (h₃.trans (by
      simpa using mul_le_mul_of_nonneg_right (norm_embed_le (p := p)) (norm_nonneg x))) (norm_nonneg T)

theorem embed_realPart_of_real {x : Space p} (hx : ∀ᵐ t ∂μ, (x t).im = 0) :
    embed (realPart x) = x := by
  apply Lp.ext
  filter_upwards [embed_ae (realPart x), realPart_ae x, hx] with t h₁ h₂ h₃
  rw [h₁, h₂]
  exact Complex.ext rfl (by simpa using h₃.symm)

theorem real_stage (n : ℕ) (x : RealSpace p) :
    embed (restrict ((normLimitData p).op n) x) = (normLimitData p).op n (embed x) := by
  apply embed_realPart_of_real
  let s := normStages n
  have h := realize_coe (p := p) n s.op s.bound_one (embed x)
  have hreal := cellAction_congr_ae (cell n) (cell_length_pos n) (cell_real_disjoint n)
    (Matrix.of (entry s.op)) (cell_in_unit n) (embed_ae x)
  filter_upwards [h.trans hreal] with t ht
  change (realize (p := p) n s.op s.bound_one (embed x) t).im = 0
  rw [ht]
  unfold cellAction
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : t ∈ Set.Ico (cell n i).left (cell n i).right
  · rw [Set.indicator_of_mem hi, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hij := (Complex.nonneg_iff.mp (s.triangular.nonnegative i j)).2.symm
    simp [Complex.mul_im, hij]
  · rw [Set.indicator_of_notMem hi, Complex.zero_im]

theorem real_limit (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (x : RealSpace p) :
    embed (restrict T x) = T (embed x) := by
  have h := (ContinuousLinearMap.apply ℂ (Space p) (embed x)).continuous.continuousAt.tendsto.comp hT
  have h' := (embed.continuous.comp realPart.continuous).continuousAt.tendsto.comp h
  exact tendsto_nhds_unique (h'.congr (real_stage (p := p) · x)) h

theorem pow_intertwine (T : Space p →L[ℂ] Space p)
    (h : ∀ x, embed (restrict T x) = T (embed x)) (k : ℕ) (x : RealSpace p) :
    embed ((restrict T ^ k) x) = (T ^ k) (embed x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

theorem restrict_pow (T : Space p →L[ℂ] Space p)
    (h : ∀ x, embed (restrict T x) = T (embed x)) (k : ℕ) :
    restrict (T ^ k) = restrict T ^ k := by
  ext x
  rw [restrict_apply, ← pow_intertwine T h, realPart_embed]

theorem restrict_nonneg (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (x : RealSpace p)
    (hx : ∀ᵐ t ∂μ, 0 ≤ x t) : ∀ᵐ t ∂μ, 0 ≤ restrict T x t := by
  have hx' : ∀ᵐ t ∂μ, 0 ≤ embed x t := by
    filter_upwards [embed_ae x, hx] with t ht hpos
    rw [ht]
    simpa using hpos
  filter_upwards [realPart_ae (T (embed x)), norm_limit_nonneg p T hT (embed x) hx'] with t h₁ h₂
  change 0 ≤ realPart (T (embed x)) t
  rw [h₁]
  exact (Complex.nonneg_iff.mp h₂).1

theorem restrict_spectralRadius (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) : spectralRadius ℝ (restrict T) = 0 := by
  let := space_nontrivial p
  let : Nontrivial (RealSpace p) := by
    have hμ : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
    have hf : μ Set.univ ≠ ∞ := by simp [hμ]
    let f : RealSpace p := indicatorConstLp p MeasurableSet.univ hf (1 : ℝ)
    have hn : ‖f‖ = 1 := by
      have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
      have hpos : μ Set.univ ≠ 0 := by simp [hμ]
      change ‖indicatorConstLp p MeasurableSet.univ hf (1 : ℝ)‖ = 1
      rw [norm_indicatorConstLp' hp hpos]
      simp [measureReal_def, hμ]
    exact ⟨⟨f, 0, fun he => by simp [he] at hn⟩⟩
  obtain ⟨U, hU, hn, _, htail⟩ := (normLimitData p).exists_limit
  have h := tendsto_nhds_unique hU hT
  subst U
  let D := normLimitData p
  have hf := Decay.fastDecay_of_stages T D.op D.size D.root hn D.contract D.size_pos
    D.root_nonneg D.nilpotent
    (fun n => (mul_le_mul_of_nonneg_left (htail n) (by positivity)).trans (D.power_budget n)) D.root_zero
  apply Decay.spectralRadius_eq_zero
  intro r hr
  obtain ⟨k, hk, hpow⟩ := hf r hr
  refine ⟨k, hk, ?_⟩
  rw [← restrict_pow T (real_limit T hT)]
  exact (norm_restrict_le _).trans hpow

private theorem realPart_smul_embed (c : ℂ) (x : RealSpace p) :
    realPart (c • embed x) = c.re • x := by
  apply Lp.ext
  filter_upwards [realPart_ae (c • embed x), Lp.coeFn_smul c (embed x), embed_ae x,
    Lp.coeFn_smul c.re x] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄]
  simp [h₃, Complex.mul_re]

theorem polynomial_shadow (T : Space p →L[ℂ] Space p)
    (h : ∀ x, embed (restrict T x) = T (embed x)) (q : ℂ[X]) (x : RealSpace p) :
    ∃ r : ℝ[X], aeval (restrict T) r x = realPart (aeval T q (embed x)) := by
  induction q using Polynomial.induction_on' with
  | add q u hq hu =>
    obtain ⟨r, hr⟩ := hq
    obtain ⟨s, hs⟩ := hu
    exact ⟨r + s, by simp only [map_add, add_apply, hr, hs]⟩
  | monomial k c =>
    refine ⟨monomial k c.re, ?_⟩
    simp only [aeval_monomial, ← Algebra.smul_def, smul_apply]
    rw [← pow_intertwine T h, realPart_smul_embed]

end KomorebiLp.PositiveRealLimit
