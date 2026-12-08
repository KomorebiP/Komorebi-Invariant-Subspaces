import KomorebiLp.DyadicStages

/-! The normalized coordinates are onto the actual dyadic stages. -/

namespace KomorebiLp.DyadicStages

open MeasureTheory
open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

noncomputable def rawChart (n d : ℕ) :
    PiLp p (fun _ : Fin d => 𝕜) →ₗ[𝕜] HalfLineLp 𝕜 p :=
  StepSpace.stepLinear (fun i : Fin d => Dyadic.cell n i)
    (fun i => Dyadic.measurableSet_cell n i)
    (fun i => (StepSpace.halfMeasure_cell n i).trans_ne ENNReal.ofReal_ne_top)

theorem rawChart_apply (n d : ℕ) (v : PiLp p (fun _ : Fin d => 𝕜)) :
    rawChart n d v = ∑ i : Fin d, indicator n i (v i) := rfl

theorem rawChart_single (n d : ℕ) (i : Fin d) (a : 𝕜) :
    rawChart n d (PiLp.single p i a) = indicator n i a := by
  classical
  rw [rawChart_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [PiLp.single_eq_of_ne p hj, indicator_smul, zero_smul]
  · simp

theorem rawChart_range (n d : ℕ) :
    LinearMap.range (rawChart (p := p) (𝕜 := 𝕜) n d) = stage 𝕜 p n d := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [rawChart_apply]
    exact Submodule.sum_mem _ fun i _ => indicator_mem_stage i.isLt (v i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨PiLp.single p i 1, rawChart_single n d i 1⟩

variable [Fact (1 ≤ p)]

theorem dyadicChart_range (hp : p ≠ ⊤) (n d : ℕ) :
    LinearMap.range (StepSpace.dyadicChart (𝕜 := 𝕜) hp n d).toLinearMap = stage 𝕜 p n d := by
  change LinearMap.range
    ((↑((((1 / (2 : ℝ) ^ n) ^ (1 / p.toReal))⁻¹)) : 𝕜) • rawChart n d) = _
  have h : (↑((((1 / (2 : ℝ) ^ n) ^ (1 / p.toReal))⁻¹)) : 𝕜) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < (((1 / (2 : ℝ) ^ n) ^ (1 / p.toReal))⁻¹)).ne'
  rw [LinearMap.range_smul _ _ h, rawChart_range]

/-- The stage, with the norm inherited from the half-line, is exactly finite ℓᵖ. -/
noncomputable def dyadicEquiv (hp : p ≠ ⊤) (n d : ℕ) :
    PiLp p (fun _ : Fin d => 𝕜) ≃ₗᵢ[𝕜] stage 𝕜 p n d := by
  let Q := StepSpace.dyadicChart (𝕜 := 𝕜) hp n d
  let f : PiLp p (fun _ : Fin d => 𝕜) →ₗᵢ[𝕜] stage 𝕜 p n d :=
    { toLinearMap := Q.toLinearMap.codRestrict _ (fun v => by
        rw [← dyadicChart_range (𝕜 := 𝕜) hp n d]
        exact ⟨v, rfl⟩)
      norm_map' := Q.norm_map }
  refine LinearIsometryEquiv.ofSurjective f ?_
  intro y
  have hy : y.1 ∈ LinearMap.range Q.toLinearMap := (dyadicChart_range (𝕜 := 𝕜) hp n d).symm ▸ y.2
  obtain ⟨v, hv⟩ := hy
  exact ⟨v, Subtype.ext hv⟩

noncomputable def normalization (p : ℝ≥0∞) (n : ℕ) : ℝ :=
  ((1 / (2 : ℝ) ^ n) ^ (1 / p.toReal))⁻¹

omit [Fact (1 ≤ p)] in
theorem normalization_pos (n : ℕ) : 0 < normalization p n := by
  unfold normalization
  positivity

theorem dyadicChart_single (hp : p ≠ ⊤) (n d : ℕ) (i : Fin d) (a : 𝕜) :
    StepSpace.dyadicChart hp n d (PiLp.single p i a) =
      indicator n i ((normalization p n : 𝕜) * a) := by
  change (normalization p n : 𝕜) • rawChart n d (PiLp.single p i a) = _
  rw [rawChart_single]
  exact StepSpace.smul_indicatorConstLp _ _ _ _

/-- The two children of a cell each receive the same normalized coordinate. -/
theorem dyadicChart_refine_single (hp : p ≠ ⊤) (n : ℕ) {d e : ℕ} (h : 2 * d ≤ e)
    (i : Fin d) (a : 𝕜) :
    let left : Fin e := ⟨2 * i.val, by have hi := i.isLt; omega⟩
    let right : Fin e := ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩
    let scale : 𝕜 := (normalization p n : 𝕜) / (normalization p (n + 1) : 𝕜)
    StepSpace.dyadicChart hp (n + 1) e
      (PiLp.single p left (scale * a) + PiLp.single p right (scale * a)) =
      StepSpace.dyadicChart hp n d (PiLp.single p i a) := by
  dsimp only
  have hnorm : (normalization p (n + 1) : 𝕜) ≠ 0 := by
    exact_mod_cast (normalization_pos (p := p) (n + 1)).ne'
  have he : (normalization p (n + 1) : 𝕜) *
      (((normalization p n : 𝕜) / (normalization p (n + 1) : 𝕜)) * a) =
      (normalization p n : 𝕜) * a := by
    rw [← mul_assoc, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hnorm, mul_one]
  rw [map_add, dyadicChart_single, dyadicChart_single, dyadicChart_single, he,
    indicator_bisect n i]

omit [Fact (1 ≤ p)] in
theorem normalization_ratio (n : ℕ) :
    normalization p n / normalization p (n + 1) = (2 : ℝ) ^ (-(1 / p.toReal)) := by
  set q := 1 / p.toReal
  have hpos : 0 < (1 : ℝ) / 2 ^ n := by positivity
  have he : (1 : ℝ) / 2 ^ (n + 1) = (1 / 2 ^ n) * (2 : ℝ)⁻¹ := by
    rw [pow_succ]
    field_simp
  have hf : ((1 / (2 : ℝ) ^ n) ^ q) ≠ 0 := (Real.rpow_pos_of_pos hpos q).ne'
  change ((1 / (2 : ℝ) ^ n) ^ q)⁻¹ / ((1 / (2 : ℝ) ^ (n + 1)) ^ q)⁻¹ = _
  rw [he, Real.mul_rpow hpos.le (by norm_num), div_inv_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hf, one_mul, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

end KomorebiLp.DyadicStages
