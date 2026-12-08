import KomorebiLp.CommonMatrix
import KomorebiLp.CompatibleLimits

/-! Normalization of the dyadic chart does not change the action on cell values. -/

namespace KomorebiLp.DyadicMatrixValues

open MeasureTheory DyadicStages CommonMatrix
open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

noncomputable def render (n d : ℕ) (x : Fin d → 𝕜) : HalfLineLp 𝕜 p :=
  rawChart n d (WithLp.toLp p x)

omit [Fact (1 ≤ p)] in
theorem render_ae (n d : ℕ) (x : Fin d → 𝕜) :
    (render (p := p) n d x) =ᵐ[StepSpace.halfMeasure]
      fun t => ∑ i : Fin d, (Dyadic.cell n i).indicator (fun _ => x i) t := by
  exact StepSpace.coe_step _ _ _ x

omit [Fact (1 ≤ p)] in
theorem exists_render (n d : ℕ) (x : HalfLineLp 𝕜 p) (hx : x ∈ stage 𝕜 p n d) :
    ∃ v : Fin d → 𝕜, render n d v = x := by
  rw [← rawChart_range] at hx
  obtain ⟨v, h⟩ := hx
  exact ⟨WithLp.ofLp v, h⟩

omit [Fact (1 ≤ p)] in
theorem eval_cell (n d : ℕ) (v : Fin d → 𝕜) (i : Fin d) {t : ℝ} (ht : t ∈ Dyadic.cell n i) :
    (∑ j : Fin d, (Dyadic.cell n j).indicator (fun _ => v j) t) = v i := by
  rw [Finset.sum_eq_single i]
  · simp [ht]
  · intro j _ hj
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
    have htj : t ∉ Dyadic.cell n j := fun h => Set.disjoint_left.mp (Dyadic.cells_disjoint n hne) h ht
    simp [htj]
  · simp

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
theorem values_eq (n d : ℕ) (v w : Fin d → 𝕜)
    (h : render (p := p) n d v =ᵐ[StepSpace.halfMeasure] render (p := q) n d w) : v = w := by
  funext i
  let s := Dyadic.cell n i
  let μ := StepSpace.halfMeasure
  have hμ : μ s ≠ 0 := by rw [StepSpace.halfMeasure_cell]; exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  let : Filter.NeBot (ae (μ.restrict s)) := ae_neBot.mpr (fun hzero => hμ (Measure.restrict_eq_zero.mp hzero))
  have he := (render_ae (p := p) n d v).symm.trans (h.trans (render_ae (p := q) n d w))
  have he' := he.filter_mono (ae_mono (Measure.restrict_le_self (s := s)))
  have hb : ∀ᵐ t ∂μ.restrict s, v i = w i := by
    filter_upwards [he', ae_restrict_mem (μ := μ) (Dyadic.measurableSet_cell n i)] with t ht hs
    rwa [eval_cell n d v i hs, eval_cell n d w i hs] at ht
  exact hb.exists.choose_spec

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
theorem render_compat (n d : ℕ) (x : Fin d → 𝕜) :
    (render (p := p) n d x) =ᵐ[StepSpace.halfMeasure] render (p := q) n d x :=
  (render_ae n d x).trans (render_ae n d x).symm

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
theorem render_real_complex (n d : ℕ) (x : Fin d → ℝ) :
    (fun t => ((render (p := p) n d x t : ℝ) : ℂ)) =ᵐ[StepSpace.halfMeasure]
      render (p := q) n d (fun i => (x i : ℂ)) := by
  filter_upwards [render_ae (p := p) n d x, render_ae (p := q) n d (fun i => (x i : ℂ))] with t hp hq
  rw [hp, hq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t ∈ Dyadic.cell n i <;> simp [h]

noncomputable def chartInput (p : ℝ≥0∞) (n d : ℕ) (x : Fin d → 𝕜) : Space 𝕜 p (Fin d) :=
  ((normalization p n : 𝕜)⁻¹) • WithLp.toLp p x

theorem chartInput_value (hp : p ≠ ⊤) (n d : ℕ) (x : Fin d → 𝕜) :
    StepSpace.dyadicChart (p := p) hp n d (chartInput p n d x) = render n d x := by
  have hc : (normalization p n : 𝕜) ≠ 0 := by exact_mod_cast (normalization_pos (p := p) n).ne'
  change (normalization p n : 𝕜) • (rawChart n d ((normalization p n : 𝕜)⁻¹ • WithLp.toLp p x)) = _
  rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rfl

theorem action_in_chart (hp : p ≠ ⊤) (n d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → 𝕜) :
    StepSpace.dyadicChart hp n d (realAction A (chartInput p n d x)) =
      render n d (fun i => ∑ j, (A i j : 𝕜) * x j) := by
  have h : realAction A (WithLp.toLp p x) = WithLp.toLp p (fun i => ∑ j, (A i j : 𝕜) * x j) := by
    ext i
    exact realAction_apply _ _ _
  rw [← chartInput_value hp n d]
  change StepSpace.dyadicChart hp n d (realAction A ((normalization p n : 𝕜)⁻¹ • WithLp.toLp p x)) =
    StepSpace.dyadicChart hp n d ((normalization p n : 𝕜)⁻¹ • WithLp.toLp p (fun i => ∑ j, (A i j : 𝕜) * x j))
  rw [map_smul, h]

theorem chart_actions_agree (hp : p ≠ ⊤) (hq : q ≠ ⊤) (n d : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → 𝕜) :
    StepSpace.dyadicChart hp n d (realAction A (chartInput p n d x)) =ᵐ[StepSpace.halfMeasure]
      StepSpace.dyadicChart hq n d (realAction A (chartInput q n d x)) := by
  rw [action_in_chart, action_in_chart]
  exact render_compat n d _

theorem chart_actions_real_complex (hp : p ≠ ⊤) (hq : q ≠ ⊤) (n d : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (fun t => ((StepSpace.dyadicChart hp n d (realAction A (chartInput p n d x)) t : ℝ) : ℂ))
      =ᵐ[StepSpace.halfMeasure]
      StepSpace.dyadicChart hq n d (realAction A (chartInput q n d (fun i => (x i : ℂ)))) := by
  simp only [action_in_chart, RCLike.ofReal_real_eq_id, id_eq]
  have h := render_real_complex (p := p) (q := q) n d (fun i => ∑ j, A i j * x j)
  have hcast : (fun i => ((∑ j, A i j * x j : ℝ) : ℂ)) =
      fun i => ∑ j, (A i j : ℂ) * (x j : ℂ) := by
    funext i
    push_cast
    rfl
  rw [hcast] at h
  exact h

end KomorebiLp.DyadicMatrixValues
