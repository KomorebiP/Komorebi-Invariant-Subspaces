import KomorebiLp.DyadicWiring
import KomorebiLp.ScalarFiber

/-! Local identities for weighted tests on the two endpoint packets. -/

namespace KomorebiLp.SlotFibers

open SlotOperators DyadicWiring
open scoped ENNReal BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

noncomputable def join (c : 𝕜) (x y : E) : Slots p (Fin (N + 1)) E :=
  c • (PiLp.single p 0 x + PiLp.single p (Fin.last N) y)

omit [Fact (1 ≤ p)] in
theorem norm_join_pow (hr : 0 < p.toReal) (hN : 0 < N) (c : 𝕜) (x y : E) :
    ‖join (p := p) (N := N) c x y‖ ^ p.toReal = ‖c‖ ^ p.toReal * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) := by
  classical
  have hne := DyadicLayout.first_ne_last hN
  have hf (i : Fin (N + 1)) : ‖join (p := p) (N := N) c x y i‖ ^ p.toReal =
      (if i = 0 then ‖c‖ ^ p.toReal * ‖x‖ ^ p.toReal else 0) +
      (if i = Fin.last N then ‖c‖ ^ p.toReal * ‖y‖ ^ p.toReal else 0) := by
    simp only [join, PiLp.smul_apply, PiLp.add_apply]
    by_cases hi : i = 0
    · subst i
      simp only [PiLp.single_eq_same, PiLp.single_eq_of_ne p hne, add_zero, ite_true, hne,
        ite_false, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg x)]
    · by_cases hj : i = Fin.last N
      · subst i
        simp only [PiLp.single_eq_same, PiLp.single_eq_of_ne p hne.symm, zero_add, ite_true, hne.symm,
          ite_false, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg y)]
      · simp only [PiLp.single_eq_of_ne p hi, PiLp.single_eq_of_ne p hj, add_zero, smul_zero,
          norm_zero, Real.zero_rpow hr.ne', hi, hj, ite_false]
  rw [PiLp.norm_eq_sum hr, one_div, Real.rpow_inv_rpow (by positivity) hr.ne']
  simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add]

theorem scale_norm_pow (hp : p ≠ ⊤) (n : ℕ) : ‖scale 𝕜 p n‖ ^ p.toReal = 1 / 2 := by
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  let u : ℝ := (2 : ℝ) ^ (-(1 / p.toReal))
  have he : scale 𝕜 p n = (u : 𝕜) := by
    unfold scale
    rw [← RCLike.ofReal_div, DyadicStages.normalization_ratio]
  rw [he, RCLike.norm_ofReal, abs_of_nonneg (by positivity : 0 ≤ u)]
  unfold u
  rw [← Real.rpow_mul (by norm_num)]
  rw [show -(1 / p.toReal) * p.toReal = -1 by field_simp]
  norm_num

theorem join_mean_pow (hp : p ≠ ⊤) (hN : 0 < N) (n : ℕ) (x y : E) :
    ‖join (p := p) (N := N) (scale 𝕜 p n) x y‖ ^ p.toReal = (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) / 2 := by
  rw [norm_join_pow (p.toReal_pos_iff_ne_top.mpr hp) hN, scale_norm_pow hp]
  ring

theorem inv_scale_pow (hp : p ≠ ⊤) (n : ℕ) : ‖(scale 𝕜 p n)⁻¹‖ ^ p.toReal = 2 := by
  rw [norm_inv, Real.inv_rpow (norm_nonneg _) _, scale_norm_pow hp]
  norm_num

theorem scale_bounds (hp : p ≠ ⊤) (n : ℕ) : 1 / 2 ≤ ‖scale 𝕜 p n‖ ∧ ‖scale 𝕜 p n‖ ≤ 1 := by
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  have hr₁ : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr Fact.out
  have he := scale_norm_pow (𝕜 := 𝕜) hp n
  constructor
  · apply (Real.rpow_le_rpow_iff (by norm_num) (norm_nonneg _) hr).mp
    rw [he]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) hr₁
  · apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hr).mp
    rw [he, Real.one_rpow]
    norm_num

theorem scaled_projections (hp : p ≠ ⊤) (hN : 0 < N) (n : ℕ) (v : Slots p (Fin (N + 1)) E) :
    (‖(scale 𝕜 p n)⁻¹ • v 0‖ ^ p.toReal + ‖(scale 𝕜 p n)⁻¹ • v (Fin.last N)‖ ^ p.toReal) / 2 ≤ ‖v‖ ^ p.toReal := by
  classical
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  have hne := DyadicLayout.first_ne_last hN
  have hsum : ‖v 0‖ ^ p.toReal + ‖v (Fin.last N)‖ ^ p.toReal ≤ ∑ i, ‖v i‖ ^ p.toReal := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin (N + 1) => ‖v i‖ ^ p.toReal) (Finset.subset_univ ({0, Fin.last N} : Finset (Fin (N + 1))))
      (fun _ _ _ => by positivity)
    simpa only [Finset.sum_pair hne] using h
  simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), inv_scale_pow hp]
  rw [PiLp.norm_eq_sum hr, one_div, Real.rpow_inv_rpow (by positivity) hr.ne']
  linarith

omit [Fact (1 ≤ p)] in
theorem dual_join (c : 𝕜) (φ : Slots p (Fin (N + 1)) E →L[𝕜] 𝕜) (x y : E) :
    φ (join c x y) = c * (φ (PiLp.single p 0 x) + φ (PiLp.single p (Fin.last N) y)) := by
  simp only [join, map_smul, smul_eq_mul, map_add]

end KomorebiLp.SlotFibers
