import KomorebiLp.PositiveStepFunctions
import KomorebiLp.PositiveSeparation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Strong convergence of the cell averages, including the (L^1) testing space. -/

namespace KomorebiLp.PositiveProjection

open MeasureTheory Set Filter PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
  PositiveStepFunctions PositiveSeparation
open scoped ENNReal Topology BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] PositiveCompanion.dim

theorem region_union (n : ℕ) : (⋃ i, region n i) = Ico 0 (1 - dyadic (n + 1)) := by
  ext x
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hI := cell_in_unit n i hi
    have hpre : (⟨x, hI⟩ : unitInterval) ∈ ⋃ i, (cell n i).carrier := mem_iUnion.mpr ⟨i, hi⟩
    rw [(cells_spec n).2.2.1] at hpre
    exact hpre
  · intro h
    have hd : 0 ≤ dyadic (n + 1) := by unfold dyadic; positivity
    have hI : x ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.le.trans (sub_le_self _ hd)⟩
    have hpre : (⟨x, hI⟩ : unitInterval) ∈ ⋃ i, (cell n i).carrier := by
      rw [(cells_spec n).2.2.1]
      exact h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpre
    exact mem_iUnion.mpr ⟨i, hi⟩

theorem render_extend {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) :
    render (p := p) (n + 1) (extend n x) = render n x := by
  apply Lp.ext
  filter_upwards [render_coe (p := p) (n + 1) (extend n x), render_coe (p := p) n x] with t ht hs
  rw [ht, hs, ← (slotIndex (dim n)).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, extend_copy, extend_fresh]
  rw [show (∑ i : FreshSlot (dim n), (region (n + 1) (slotIndex (dim n) (.inr i))).indicator
    (fun _ => (0 : ℂ)) t) = 0 by simp [indicator], add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ : cell (n + 1) (slotIndex (dim n) (.inl (i, false))) = (cell n i).half false := by
    rw [slot_minus]; exact ((cells_spec n).2.2.2 i).1
  have h₁ : cell (n + 1) (slotIndex (dim n) (.inl (i, true))) = (cell n i).half true := by
    rw [slot_plus]; exact ((cells_spec n).2.2.2 i).2
  unfold region
  rw [h₀, h₁]
  let c := cell n i
  have hc : c.left < c.right := (cells_spec n).1 i |>.2.1
  have hl : c.left ≤ (c.left + c.right) / 2 := by linarith
  have hr : (c.left + c.right) / 2 ≤ c.right := by linarith
  change (Ico ((c.half true).left) ((c.half true).right)).indicator (fun _ => x i) t +
    (Ico ((c.half false).left) ((c.half false).right)).indicator (fun _ => x i) t = _
  simp only [Cell.half, Bool.false_eq_true, ite_false, ite_true]
  by_cases ht : t < (c.left + c.right) / 2
  · have hnot : t ∉ Ico ((c.left + c.right) / 2) c.right := fun h => (not_le_of_gt ht) h.1
    have he : t ∈ Ico c.left ((c.left + c.right) / 2) ↔ t ∈ Ico c.left c.right :=
      ⟨fun h => ⟨h.1, h.2.trans_le hr⟩, fun h => ⟨h.1, ht⟩⟩
    simp [hnot, indicator, he, c]
  · have hnot : t ∉ Ico c.left ((c.left + c.right) / 2) := fun h => ht h.2
    have he : t ∈ Ico ((c.left + c.right) / 2) c.right ↔ t ∈ Ico c.left c.right :=
      ⟨fun h => ⟨hl.trans h.1, h.2⟩, fun h => ⟨le_of_not_gt ht, h.2⟩⟩
    simp [hnot, indicator, he, c]

theorem render_extendPath {p : ℝ≥0∞} (n k : ℕ) (x : K (dim n)) :
    render (p := p) (n + k) (extendPath n x k) = render n x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (render_extend (n + k) _).trans ih

theorem values_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f g : Space p) :
    values n (↑(f - g) : ℝ → ℂ) = values n f - values n g := by
  apply PiLp.ext
  intro i
  have hf := (Lp.memLp f).integrable (Fact.out : 1 ≤ p)
  have hg := (Lp.memLp g).integrable (Fact.out : 1 ≤ p)
  simp only [values_apply, PiLp.sub_apply]
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub f g))]
  simp only [Pi.sub_apply, integral_sub hf.integrableOn hg.integrableOn, sub_div]

theorem render_sub {p : ℝ≥0∞} (n : ℕ) (x y : K (dim n)) :
    render (p := p) n (x - y) = render n x - render n y :=
  (StepSpace.stepLinear (p := p) (μ := μ) (region n) (region_measurable n)
    (fun i => measure_ne_top μ (region n i))).map_sub (WithLp.toLp p x.ofLp) (WithLp.toLp p y.ofLp)

theorem average_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f g : Space p) :
    average n (f - g) = average n f - average n g := by
  rw [average, values_sub, render_sub]
  rfl

set_option maxHeartbeats 900000 in
theorem render_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (⋃ n, range (render (p := p) n)) := by
  let U := ⋃ n, range (render (p := p) n)
  have hc : DenseRange (BoundedContinuousFunction.toLp p μ ℂ) :=
    BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ hp
  suffices sub : range (BoundedContinuousFunction.toLp p μ ℂ) ⊆ closure U from
    fun x => closure_minimal sub isClosed_closure (hc x)
  rintro _ ⟨f, rfl⟩
  let c (n : ℕ) : K (dim n) := WithLp.toLp 2 fun i => f (cell n i).left
  let a (n : ℕ) : Space p := render n (c n)
  let F : Space p := BoundedContinuousFunction.toLp p μ ℂ f
  have v_on (n : ℕ) : ∀ᵐ x ∂μ, ∀ i, x ∈ region n i → a n x = f (cell n i).left := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff' (region_measurable n i)).mp (render_on n (c n) i)
  have v_off (n : ℕ) : ∀ᵐ x ∂μ, x ∉ ⋃ i, region n i → a n x = 0 := by
    filter_upwards [render_coe (p := p) n (c n)] with x hx h
    rw [show a n x = _ from hx]
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h (mem_iUnion_of_mem i hi)) _
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖a n x‖ ≤ ‖f‖ := by
    filter_upwards [v_on n, v_off n] with x hx hxo
    by_cases h : x ∈ ⋃ i, region n i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      rw [hx i hi]; exact f.norm_coe_le_norm _
    · rw [hxo h, norm_zero]; exact norm_nonneg _
  have hdec : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hfull : ∀ᵐ x ∂μ, 0 ≤ x ∧ x < 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)),
      ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with x hx hne
    exact ⟨hx.1, hx.2.lt_of_ne hne⟩
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_all_iff.mpr v_on, hfull, BoundedContinuousFunction.coeFn_toLp p μ ℂ f]
      with x hx hI hf
    change F x = f x at hf
    rw [hf]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt f x from f.continuous.continuousAt) ε hε
    have hshift := hdec.comp (tendsto_add_atTop_nat 1)
    filter_upwards [hdec.eventually_lt_const hδ, hshift.eventually_lt_const (sub_pos.mpr hI.2)]
      with n hn hs
    change dyadic (n + 1) < 1 - x at hs
    have hm : x ∈ ⋃ i, region n i := by
      rw [region_union]
      exact ⟨hI.1, by linarith⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    rw [hx n i hi]
    apply hcont
    change (cell n i).left ≤ x ∧ x < (cell n i).right at hi
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.1)]
    have hw := cell_length_le_dyadic n i
    dsimp [Cell.length] at hw
    linarith [hi.2]
  have hui : UnifIntegrable (fun n => ⇑(a n)) p μ := by
    have hb : UnifIntegrable (fun (_ : ℕ) (_ : ℝ) => (‖f‖ : ℂ)) p μ :=
      unifIntegrable_const Fact.out hp (memLp_const _)
    apply hb.ae_mono (fun n => (Lp.stronglyMeasurable (a n)).aestronglyMeasurable)
    intro n
    filter_upwards [hbound n] with x hx
    exact enorm_le_iff_norm_le.mpr (by simpa using hx)
  have ht : Tendsto a atTop (𝓝 F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact tendsto_Lp_finite_of_tendsto_ae_of_meas Fact.out hp
      (fun n => Lp.stronglyMeasurable (a n)) (Lp.stronglyMeasurable F) (Lp.memLp F) hui hpoint
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_iUnion.mpr ⟨n, c n, rfl⟩)

theorem average_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Space p) :
    Tendsto (fun n => average n f) atTop (𝓝 f) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (render_dense hp f) (ε / 2) (by positivity)
  obtain ⟨n, x, rfl⟩ := mem_iUnion.mp hy
  refine ⟨n, fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  let y := render (p := p) n x
  have hv : average (n + k) y = y := by
    rw [show y = render (p := p) (n + k) (extendPath n x k) from (render_extendPath n k x).symm,
      average, values_render]
  have h := average_norm_le (n + k) (f - y)
  rw [average_sub, hv] at h
  have ht := dist_triangle (average (n + k) f) y f
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
  change dist f y < ε / 2 at hdist
  rw [dist_eq_norm] at hdist
  rw [dist_eq_norm]
  linarith [norm_sub_rev y f]

end KomorebiLp.PositiveProjection
