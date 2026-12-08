import KomorebiLp.FiniteLpFunctional
import KomorebiLp.PositiveOrbit

/-! Norm-dense polynomial orbits for the positive family at finite exponents. -/

namespace KomorebiLp.PositiveFiniteOrbit

open MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
  PositiveStepFunctions PositiveProjection PositiveStepPairing PositiveReach PositiveOrbit
  FiniteLpFunctional
open scoped ENNReal Topology

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem separates_normalized (hp : p ≠ ∞) (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space p) (φ : Space p →L[ℂ] ℂ) (g : Space 1)
    (hf : ‖oneView f‖ = 1) (hg : ‖g‖ = 1)
    (hφg : ∀ n (x : K (dim n)), φ (render n x) = pair (weights n) x (values n g)) :
    ∃ r : ℂ[X], 0 < (φ (aeval T r f)).re := by
  let H := 2 * (1 + ‖φ‖ * ‖f‖)
  have hH : 0 < H := by dsimp [H]; positivity
  have hrate : Tendsto (fun n => H * PositiveSchedule.rate (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := H)).mul
      (rate_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlarge : ∀ᶠ n in atTop, ‖oneView f - average n (oneView f)‖ < 1 / 64 ∧
      ‖g - average n g‖ < 1 / 64 ∧ H * PositiveSchedule.rate (n + 1) < 1 := by
    exact ((eventually_small_error (oneView f)).eventually_lt_const (by norm_num)).and
      (((eventually_small_error g).eventually_lt_const (by norm_num)).and
        (hrate.eventually_lt_const (by norm_num)))
  obtain ⟨n, hfn, hgn, hr⟩ := hlarge.exists
  let m := PositiveSchedule.margin (n + 1) (normStages (n + 1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..
  have hclose (k : ℕ) : ∃ (A : Space p →L[ℂ] Space p) (r : ℂ[X]), ‖A‖ ≤ 1 ∧
      m / 2 ≤ (φ (A (average (n + 1 + k) f))).re ∧ ‖aeval T r - A‖ ≤ m / 2 / H := by
    obtain ⟨C, hC, hsep, hsplit⟩ := exists_stage_separator n k (oneView f) g hf hg hfn.le hgn.le
    obtain ⟨r, hr'⟩ := eventually_approximating_polynomial T hT hn n k C hC hsplit
    refine ⟨realize (n + 1 + k) C hC, r, realize_norm _ _ _, ?_, ?_⟩
    · rw [average, realize_render, hφg, ← values_congr (n + 1 + k) (oneView_ae f)]
      exact hsep
    · have he : PositiveSchedule.rate (n + 1) / 2 * m ≤ m / 2 / H := by
        apply (le_div_iff₀ hH).2
        have hh := mul_le_mul_of_nonneg_right hr.le hm.le
        linarith only [hh, show PositiveSchedule.rate (n + 1) / 2 * m * H =
          H * PositiveSchedule.rate (n + 1) * m / 2 by ring]
      exact hr'.trans he
  choose A r hA hpairs herr using hclose
  have havg : Tendsto (fun k => average (n + 1 + k) f) atTop (𝓝 f) := by
    have h := (average_tendsto hp f).comp (tendsto_add_atTop_nat (n + 1))
    change Tendsto (fun k => average (k + (n + 1)) f) atTop (𝓝 f) at h
    simpa only [Nat.add_comm (n + 1)] using h
  let W : Limit.Witness T f φ :=
    ⟨fun k => average (n + 1 + k) f, A, r, m / 2, by positivity, havg, hA, hpairs, herr⟩
  exact W.exists_positive

theorem finite_separates (hp : p ≠ ∞) (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space p) (φ : Space p →L[ℂ] ℂ) (hf : f ≠ 0) (hφ : φ ≠ 0) :
    ∃ r : ℂ[X], 0 < (φ (aeval T r f)).re := by
  obtain ⟨g, hg⟩ := exists_density_on_indicators hp φ
  have hg₀ : g ≠ 0 := by
    intro hz
    apply hφ
    ext y
    change φ y = 0
    have hc : IsClosed {z | φ z = 0} := isClosed_eq φ.continuous continuous_const
    have hs : (⋃ n, Set.range (render (p := p) n)) ⊆ {z | φ z = 0} := by
      intro z hz'
      obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.mp hz'
      change φ (render n x) = 0
      rw [density_on_render φ g hg, hz]
      have he : values n (⇑(0 : Space 1)) = 0 := by
        apply PiLp.ext
        intro i
        rw [values_apply, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℂ 1 μ))]
        simp
      rw [he]
      simp [pair]
    exact closure_minimal hs hc (render_dense hp y)
  let a := ‖oneView f‖⁻¹
  let b := ‖g‖⁻¹
  have hf₀ := norm_pos_iff.mpr (oneView_ne_zero hf)
  have hg₁ := norm_pos_iff.mpr hg₀
  have ha : 0 < a := inv_pos.mpr hf₀
  have hb : 0 < b := inv_pos.mpr hg₁
  have hfn : ‖oneView ((a : ℂ) • f)‖ = 1 := by
    rw [oneView_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact inv_mul_cancel₀ hf₀.ne'
  have hgn : ‖(b : ℂ) • g‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact inv_mul_cancel₀ hg₁.ne'
  have hnormPair : ∀ s (hs : MeasurableSet s), ((b : ℂ) • φ) (ind s hs) =
      ∫ t in s, ((b : ℂ) • g) t ∂μ := by
    intro s hs
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul (b : ℂ) g)), smul_apply, hg]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  obtain ⟨r, hr⟩ := separates_normalized hp T hT hn ((a : ℂ) • f) ((b : ℂ) • φ)
    ((b : ℂ) • g) hfn hgn (density_on_render _ _ hnormPair)
  refine ⟨r, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hr ha.le) hb.le

theorem noInvariant (hp : p ≠ ∞) (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1) : Limit.NoInvariant T :=
  Limit.noInvariant_of_separates T (finite_separates hp T hT hn)

end KomorebiLp.PositiveFiniteOrbit
