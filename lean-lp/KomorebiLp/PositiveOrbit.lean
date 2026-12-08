import KomorebiLp.PositiveProjection
import KomorebiLp.PositiveStepPairing
import KomorebiLp.PositivePolynomialLimit

/-! Orbit separation for the positive limit using a common (L^1) estimate. -/

namespace KomorebiLp.PositiveOrbit

open MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
  PositiveStepFunctions PositiveProjection PositiveStepPairing PositiveReach PositiveSeparation
  PositivePathSplit WeightedSuccessor PositivePolynomialLimit
open scoped ENNReal Topology

noncomputable def oneView {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Space p) : Space 1 :=
  ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p)).toLp f

theorem oneView_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Space p) : oneView f =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

theorem oneView_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Space p} (hf : f ≠ 0) :
    oneView f ≠ 0 := by
  intro h
  apply hf
  apply Lp.ext
  exact (oneView_ae f).symm.trans ((h ▸ Lp.coeFn_zero ℂ 1 μ).trans (Lp.coeFn_zero ℂ p μ).symm)

theorem oneView_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) (f : Space p) :
    oneView (c • f) = c • oneView f := by
  apply Lp.ext
  exact (oneView_ae (c • f)).trans ((Lp.coeFn_smul c f).trans
    (((oneView_ae f).fun_comp (c * ·)).symm.trans (Lp.coeFn_smul c (oneView f)).symm))

private theorem average_fix_earlier (n k : ℕ) (f : Space 1) :
    average (n + k) (average n f) = average n f := by
  change average (n + k) (render n (values n f)) = render n (values n f)
  rw [show render (p := 1) n (values n f) =
    render (n + k) (extendPath n (values n f) k) from (render_extendPath n k _).symm,
    average, values_render]

theorem exists_stage_separator (n k : ℕ) (f g : Space 1) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hfn : ‖f - average n f‖ ≤ 1 / 64) (hgn : ‖g - average n g‖ ≤ 1 / 64) :
    ∃ C : MatrixOp (dim (n + 1 + k)), Bound (weights (n + 1 + k)) C 1 ∧
      PositiveSchedule.margin (n + 1) (normStages (n + 1)) / 2 ≤
        (pair (weights (n + 1 + k)) (C (values (n + 1 + k) f)) (values (n + 1 + k) g)).re ∧
      ∃ G ∈ squareIdeal (normStages (n + 1 + k)).op, Bound (weights (n + 1 + k)) G 1 ∧
        Bound (weights (n + 1 + k)) (G - C) (splitError PositiveSchedule.gamma (n + 1) k) := by
  let a := values n f
  let b := values n g
  have hmass (u : Space 1) (hu : ‖u‖ = 1) (hun : ‖u - average n u‖ ≤ 1 / 64) :
      3 / 4 ≤ mass (weights n) (values n u) ∧ mass (weights n) (values n u) ≤ 1 := by
    rw [← norm_render_one, ← average]
    have h := norm_le_insert' u (average n u)
    constructor
    · linarith
    · exact (average_norm_le n u).trans_eq hu
  have herr (u : Space 1) (hu : ‖u - average n u‖ ≤ 1 / 64) :
      mass (weights (n + 1 + k))
        (values (n + 1 + k) u - extendPath (n + 1) (extend n (values n u)) k) ≤ 1 / 64 := by
    rw [← norm_render_one, render_sub, render_extendPath, render_extend, ← average, ← average]
    have hz := average_norm_le (n + 1 + k) (u - average n u)
    have he : average (n + 1 + k) (average n u) = average n u := by
      simpa only [Nat.add_assoc] using average_fix_earlier n (1 + k) u
    rw [average_sub, he] at hz
    exact hz.trans hu
  obtain ⟨leaf, hleaf, hpair⟩ := exists_large_pair n k a b (hmass f hf hfn).2 (hmass g hg hgn).2
    (hmass f hf hfn).1 (hmass g hg hgn).1 _ _ (herr f hfn) (herr g hgn)
  exact ⟨assemble (n + 1) k leaf, assemble_bound (n + 1) k leaf (fun s => (hleaf s).2), hpair,
    exists_separator PositiveSchedule.stage PositiveSchedule.gamma PositiveSchedule.splits (n + 1) k
      leaf (fun s => (hleaf s).1) (fun s => (hleaf s).2)⟩

theorem eventually_approximating_polynomial {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Space p →L[ℂ] Space p) (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (n k : ℕ) (C : MatrixOp (dim (n + 1 + k))) (hC : Bound (weights (n + 1 + k)) C 1)
    (h : ∃ G ∈ squareIdeal (normStages (n + 1 + k)).op, Bound (weights (n + 1 + k)) G 1 ∧
      Bound (weights (n + 1 + k)) (G - C) (splitError PositiveSchedule.gamma (n + 1) k)) :
    ∃ r : ℂ[X], ‖aeval T r - realize (n + 1 + k) C hC‖ ≤
      PositiveSchedule.rate (n + 1) / 2 * PositiveSchedule.margin (n + 1) (normStages (n + 1)) := by
  let N := n + 1 + k
  let ε := splitError PositiveSchedule.gamma (n + 1) k
  let γ := PositiveSchedule.gamma N
  obtain ⟨G, hI, hG, hε⟩ := h
  have hγ : 0 < γ := (PositiveSchedule.states N).gamma_pos
  have hε₀ : 0 ≤ ε := hε.1
  have hdiff := realize_sub_le (p := p) N C G hC hG (show 0 < ε + γ by linarith)
    (hε.mono (fun i => (cell_length_pos N i).le) (show ε ≤ ε + γ by linarith))
  obtain ⟨q, hq⟩ := exists_polynomial_close T hT hn N G hG hI
  refine ⟨X ^ 2 * q, ?_⟩
  have htri := dist_triangle (aeval T (X ^ 2 * q)) (realize (p := p) N G hG) (realize N C hC)
  simp only [dist_eq_norm] at htri
  have hb := PositiveSchedule.split_and_limit_budget (n + 1) k
  change ε + γ ≤ PositiveSchedule.rate (n + 1) / 4 * PositiveSchedule.margin (n + 1) (normStages (n + 1)) at hb
  change ‖aeval T (X ^ 2 * q) - realize N G hG‖ ≤ γ at hq
  linarith

theorem rate_tendsto : Tendsto PositiveSchedule.rate atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)

theorem eventually_small_error (f : Space 1) :
    Tendsto (fun n => ‖f - average n f‖) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    ((tendsto_const_nhds (x := f)).sub (average_tendsto ENNReal.one_ne_top f)).norm

open PositiveWeakLimit in
theorem endpoint_separates (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space ∞) (g : Space 1) (hf : ‖oneView f‖ = 1) (hg : ‖g‖ = 1) :
    ∃ r : ℂ[X], 0 < (B (aeval T r f) g).re := by
  let H := ‖B‖ * ‖f‖ * ‖g‖
  have hrate : Tendsto (fun n => H * PositiveSchedule.rate (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := H)).mul
      (rate_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlarge : ∀ᶠ n in atTop, ‖oneView f - average n (oneView f)‖ < 1 / 64 ∧
      ‖g - average n g‖ < 1 / 64 ∧ H * PositiveSchedule.rate (n + 1) < 1 / 4 := by
    exact ((eventually_small_error (oneView f)).eventually_lt_const (by norm_num)).and
      (((eventually_small_error g).eventually_lt_const (by norm_num)).and
        (hrate.eventually_lt_const (by norm_num)))
  obtain ⟨n, hfn, hgn, hr⟩ := hlarge.exists
  let m := PositiveSchedule.margin (n + 1) (normStages (n + 1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..
  let K := ‖B‖ * ‖f‖
  have hsmall : Tendsto (fun k => K * ‖g - average (n + 1 + k) g‖) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, Nat.add_comm (n + 1)] using (tendsto_const_nhds (x := K)).mul
      ((eventually_small_error g).comp (tendsto_add_atTop_nat (n + 1)))
  obtain ⟨k, hk⟩ := (hsmall.eventually_lt_const (show 0 < m / 8 by positivity)).exists
  let N := n + 1 + k
  obtain ⟨C, hC, hsep, hsplit⟩ := exists_stage_separator n k (oneView f) g hf hg hfn.le hgn.le
  let A := realize (p := ∞) N C hC
  let z := pair (weights N) (C (values N f)) (values N g)
  have hz : m / 2 ≤ z.re := by
    rw [values_congr N (oneView_ae f)] at hsep
    exact hsep
  obtain ⟨r, hr'⟩ := eventually_approximating_polynomial T hT hn n k C hC hsplit
  refine ⟨r, PositiveLimit.exists_positive_of_pairing_estimates B T A r f g z (m / 2)
    (by positivity) hz ?_ ?_⟩
  · have hz' : B (A f) (average N g) = z := pair_project_right N C hC f g
    rw [← hz', ← map_sub]
    have hA : ‖A f‖ ≤ ‖f‖ := by
      simpa using (A.le_opNorm f).trans (mul_le_mul_of_nonneg_right (realize_norm N C hC) (norm_nonneg f))
    have hy := (PositiveLimit.pairing_norm_le B (A f) (g - average N g)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (norm_nonneg B)) (norm_nonneg _))
    change K * ‖g - average N g‖ < m / 8 at hk
    exact hy.trans (by linarith)
  · have hH : 0 ≤ H := by dsimp [H]; positivity
    have h₁ := mul_le_mul_of_nonneg_left hr' hH
    have h₂ := mul_le_mul_of_nonneg_right hr.le hm.le
    change ‖aeval T r - A‖ ≤ PositiveSchedule.rate (n + 1) / 2 * m at hr'
    change H * ‖aeval T r - A‖ ≤ H * (PositiveSchedule.rate (n + 1) / 2 * m) at h₁
    rw [show ‖B‖ * (‖aeval T r - A‖ * ‖f‖) * ‖g‖ = H * ‖aeval T r - A‖ by dsimp [H]; ring]
    calc
      _ ≤ _ := h₁
      _ = (H * PositiveSchedule.rate (n + 1) * m) / 2 := by ring
      _ ≤ (m / 2) / 4 := by linarith only [h₂]

open PositiveWeakLimit in
theorem endpoint_polynomial_positive (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space ∞) (hf : f ≠ 0) (g : Space 1) (hg : g ≠ 0) :
    ∃ r : ℂ[X], 0 < (B (aeval T r f) g).re := by
  let a := ‖oneView f‖⁻¹
  let b := ‖g‖⁻¹
  have hf₀ := norm_pos_iff.mpr (oneView_ne_zero hf)
  have hg₀ := norm_pos_iff.mpr hg
  have ha : 0 < a := inv_pos.mpr hf₀
  have hb : 0 < b := inv_pos.mpr hg₀
  have hnormf : ‖oneView ((a : ℂ) • f)‖ = 1 := by
    rw [oneView_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact inv_mul_cancel₀ hf₀.ne'
  have hnormg : ‖(b : ℂ) • g‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact inv_mul_cancel₀ hg₀.ne'
  obtain ⟨r, hr⟩ := endpoint_separates T hT hn ((a : ℂ) • f) ((b : ℂ) • g) hnormf hnormg
  refine ⟨r, ?_⟩
  have he : B (aeval T r ((a : ℂ) • f)) ((b : ℂ) • g) = (↑(a * b) : ℂ) * B (aeval T r f) g := by
    rw [map_smul (aeval T r), map_smul B, smul_apply, map_smul]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  exact pos_of_mul_pos_right hr (mul_nonneg ha.le hb.le)

open PositiveWeakLimit in
theorem endpoint_dense_orbit (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space ∞) (hf : f ≠ 0) : Dense (Set.range (WeakEndpoint.weakOrbit B T f)) :=
  WeakEndpoint.dense_orbit_of_separates B T f (endpoint_polynomial_positive T hT hn f hf)

end KomorebiLp.PositiveOrbit
