import KomorebiLp.Limit

/-! Norm bounds for splitting two endpoint actions. -/

namespace KomorebiLp.Split

open scoped Polynomial BigOperators

variable {A : Type*} [NormedRing A]

theorem norm_sq_gap (Y Z : A) (hY : ‖Y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgap : ‖Y - Z‖ ≤ 3 * δ) :
    ‖Y ^ 2 - Z ^ 2‖ ≤ 9 * δ := by
  have he : Y ^ 2 - Z ^ 2 = Y * (Y - Z) + (Y - Z) * Z := by
    simp only [pow_two, mul_sub, sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖Y‖ * ‖Y - Z‖ + ‖Y - Z‖ * ‖Z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 2 * (3 * δ) + (3 * δ) * 1 :=
      add_le_add (mul_le_mul hY hgap (norm_nonneg _) (by norm_num))
        (mul_le_mul hgap hZ (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem norm_mixed_gap (S X Y Z : A) (hS : ‖S‖ ≤ 1) (hZ : ‖Z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgap : ‖Y - Z‖ ≤ 3 * δ) (hclose : ‖S - X‖ ≤ δ) :
    ‖S * Y - X * Z‖ ≤ 4 * δ := by
  have he : S * Y - X * Z = S * (Y - Z) + (S - X) * Z := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖S‖ * ‖Y - Z‖ + ‖S - X‖ * ‖Z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 1 * (3 * δ) + δ * 1 :=
      add_le_add (mul_le_mul hS hgap (norm_nonneg _) zero_le_one)
        (mul_le_mul hclose hZ (norm_nonneg _) hδ)
    _ = _ := by ring

section Algebra

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 A]

noncomputable def endpoint (s : 𝕜) (S Y : A) : A :=
  (((1 / 2 : ℝ) : 𝕜)) • (Y ^ 2 + s • (S * Y))

theorem endpoint_gap (s : 𝕜) (hs : ‖s‖ ≤ 1)
    (S X Y Z : A) (hS : ‖S‖ ≤ 1) (hY : ‖Y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgap : ‖Y - Z‖ ≤ 3 * δ) (hclose : ‖S - X‖ ≤ δ) :
    ‖endpoint s S Y - endpoint s X Z‖ ≤ 13 * δ / 2 := by
  unfold endpoint
  rw [← smul_sub]
  have he : Y ^ 2 + s • (S * Y) - (Z ^ 2 + s • (X * Z)) =
      (Y ^ 2 - Z ^ 2) + s • (S * Y - X * Z) := by rw [smul_sub]; abel
  rw [he, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
  rw [norm_smul]
  calc
    _ ≤ (1 / 2 : ℝ) * (9 * δ + 1 * (4 * δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (norm_sq_gap Y Z hY hZ hδ hgap)
        (mul_le_mul hs (norm_mixed_gap S X Y Z hS hZ hδ hgap hclose) (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Adding two approximate endpoint actions can be followed by normalization
without leaving the linear space of candidate polynomials. -/
theorem normalize_error (B C : A) {β : ℝ} (hβ : 0 ≤ β) (hC : ‖C‖ ≤ 1)
    (h : ‖B - C‖ ≤ β) :
    ‖((((1 + β)⁻¹ : ℝ) : 𝕜) • B)‖ ≤ 1 ∧
      ‖((((1 + β)⁻¹ : ℝ) : 𝕜) • B) - C‖ ≤ 2 * β := by
  let q := (1 + β)⁻¹
  have hb : 0 < 1 + β := by linarith
  have hq : 0 ≤ q := inv_nonneg.mpr hb.le
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hiden : q * (1 + β) = 1 := inv_mul_cancel₀ hb.ne'
  constructor
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hq]
    have hB : ‖B‖ ≤ 1 + β := by
      have ht := norm_add_le (B - C) C
      rw [sub_add_cancel] at ht
      linarith
    exact (mul_le_mul_of_nonneg_left hB hq).trans hiden.le
  · change ‖(q : 𝕜) • B - C‖ ≤ 2 * β
    have he : (q : 𝕜) • B - C = (q : 𝕜) • (B - C) + ((q - 1 : ℝ) : 𝕜) • C := by
      push_cast
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg hq, abs_of_nonpos (sub_nonpos.mpr hq₁)]
    have hq₂ : 1 - q ≤ β := by
      nlinarith [mul_le_mul_of_nonneg_right hq₁ hβ]
    nlinarith [mul_le_mul hq₁ h (norm_nonneg _) zero_le_one,
      mul_le_mul hq₂ hC (norm_nonneg C) hβ]

/-- The sewn power identity puts each endpoint action in the square ideal. -/
theorem endpoint_in_square (s : 𝕜) (S Y : A) (d : ℕ) (hd : 2 ≤ d)
    {ε : 𝕜} (hε : ε ≠ 0) (hseam : S ^ d = ε • Y) :
    ∃ r : 𝕜[X], endpoint s S Y = Polynomial.aeval S (Polynomial.X ^ 2 * r) := by
  let y : 𝕜[X] := ε⁻¹ • Polynomial.X ^ (d - 2)
  have hy : Polynomial.aeval S (Polynomial.X ^ 2 * y) = Y := by
    simp only [y, map_pow, Polynomial.aeval_X, map_smul, mul_smul_comm,
      ← pow_add, Nat.add_sub_of_le hd, hseam, smul_smul, inv_mul_cancel₀ hε, one_smul]
  let r : 𝕜[X] := (↑(1 / 2 : ℝ) : 𝕜) •
    (y * (Polynomial.X ^ 2 * y) + s • (Polynomial.X * y))
  refine ⟨r, ?_⟩
  have hpoly : Polynomial.X ^ 2 * r = (↑(1 / 2 : ℝ) : 𝕜) •
      ((Polynomial.X ^ 2 * y) ^ 2 + s • (Polynomial.X * (Polynomial.X ^ 2 * y))) := by
    simp only [r, mul_smul_comm, mul_add]
    rw [mul_left_comm y (Polynomial.X ^ 2), mul_left_comm (Polynomial.X ^ 2) Polynomial.X y,
      mul_pow, pow_two (Polynomial.X ^ 2 : 𝕜[X]), pow_two y, mul_assoc]
  rw [hpoly]
  simp only [endpoint, map_smul, map_add, map_pow, map_mul, Polynomial.aeval_X, ← hy]

variable [NormOneClass A]

def weightedCost (h : 𝕜[X]) : ℝ :=
  ∑ j ∈ Finset.range (h.natDegree + 1), ((j : ℝ) + 1) * ‖h.coeff j‖

theorem norm_eval_le_weightedCost (S : A) (hS : ‖S‖ ≤ 1) (q : 𝕜[X]) :
    ‖Polynomial.aeval S q‖ ≤ weightedCost q := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hS)) (norm_nonneg _)).trans
  nlinarith [show 0 ≤ (i : ℝ) * ‖q.coeff i‖ by positivity]

theorem norm_eval_difference_le_weightedCost (S X : A) (hS : ‖S‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    (q : 𝕜[X]) :
    ‖Polynomial.aeval S q - Polynomial.aeval X q‖ ≤ weightedCost q * ‖S - X‖ := by
  refine (Limit.norm_aeval_sub_le S X hS hX q).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Finset.sum_le_sum fun i _ => by nlinarith [norm_nonneg (q.coeff i)]

/-- Realizes two polynomial endpoint actions by one contractive polynomial in the square ideal. -/
theorem split_polynomial (S X Y Z : A) (hS : ‖S‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 1 ≤ L)
    (hgap : ‖Y - Z‖ ≤ 3 * δ) (hclose : ‖S - X‖ ≤ δ)
    (d : ℕ) (hd : 2 ≤ d) {ε : 𝕜} (hε : ε ≠ 0) (hseam : S ^ d = ε • Y)
    (qLeft qRight : 𝕜[X]) (hcLeft : weightedCost qLeft ≤ L) (hcRight : weightedCost qRight ≤ L)
    (heLeft : ‖endpoint (-1 : 𝕜) X Z‖ ≤ 1) (heRight : ‖endpoint (1 : 𝕜) X Z‖ ≤ 1)
    (C : A) (hC : ‖C‖ ≤ 1)
    (hCeq : C = Polynomial.aeval X qLeft * endpoint (-1 : 𝕜) X Z +
      Polynomial.aeval X qRight * endpoint (1 : 𝕜) X Z) :
    ∃ r : 𝕜[X], ‖Polynomial.aeval S (Polynomial.X ^ 2 * r)‖ ≤ 1 ∧
      ‖Polynomial.aeval S (Polynomial.X ^ 2 * r) - C‖ ≤ 32 * L * δ := by
  have hterm (s : 𝕜) (hs : ‖s‖ ≤ 1) (q : 𝕜[X]) (hc : weightedCost q ≤ L)
      (he : ‖endpoint s X Z‖ ≤ 1) :
      ‖Polynomial.aeval S q * endpoint s S Y - Polynomial.aeval X q * endpoint s X Z‖ ≤
        15 * L * δ / 2 := by
    have h₁ := (norm_eval_le_weightedCost S hS q).trans hc
    have h₂ := endpoint_gap s hs S X Y Z hS hY hZ hδ hgap hclose
    have h₃ : ‖Polynomial.aeval S q - Polynomial.aeval X q‖ ≤ L * δ :=
      (norm_eval_difference_le_weightedCost S X hS hX q).trans
        (mul_le_mul hc hclose (norm_nonneg _) (by linarith))
    have hdiff : Polynomial.aeval S q * endpoint s S Y - Polynomial.aeval X q * endpoint s X Z =
        Polynomial.aeval S q * (endpoint s S Y - endpoint s X Z) +
        (Polynomial.aeval S q - Polynomial.aeval X q) * endpoint s X Z := by
      rw [mul_sub, sub_mul]
      abel
    rw [hdiff]
    refine ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
    calc
      _ ≤ L * (13 * δ / 2) + (L * δ) * 1 :=
        add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (by linarith))
          (mul_le_mul h₃ he (norm_nonneg _) (by positivity))
      _ = _ := by ring
  obtain ⟨rLeft, hrLeft⟩ := endpoint_in_square (-1 : 𝕜) S Y d hd hε hseam
  obtain ⟨rRight, hrRight⟩ := endpoint_in_square (1 : 𝕜) S Y d hd hε hseam
  let B := Polynomial.aeval S qLeft * endpoint (-1 : 𝕜) S Y +
      Polynomial.aeval S qRight * endpoint (1 : 𝕜) S Y
  have hB : B = Polynomial.aeval S (Polynomial.X ^ 2 * (qLeft * rLeft + qRight * rRight)) := by
    simp only [B, hrLeft, hrRight, ← map_mul, ← map_add]
    congr 1
    ring
  have herror : ‖B - C‖ ≤ 16 * L * δ := by
    have hLeft := hterm (-1 : 𝕜) (by simp) qLeft hcLeft heLeft
    have hRight := hterm (1 : 𝕜) (by simp) qRight hcRight heRight
    rw [hCeq]
    dsimp only [B]
    rw [add_sub_add_comm]
    exact ((norm_add_le _ _).trans (add_le_add hLeft hRight)).trans (by nlinarith)
  have hn := normalize_error (𝕜 := 𝕜) B C (by positivity : 0 ≤ 16 * L * δ) hC herror
  rw [show 2 * (16 * L * δ) = 32 * L * δ by ring] at hn
  refine ⟨(↑((1 + 16 * L * δ)⁻¹ : ℝ) : 𝕜) • (qLeft * rLeft + qRight * rRight), ?_, ?_⟩
  · simpa only [hB, ← map_smul, mul_smul_comm] using hn.1
  · simpa only [hB, ← map_smul, mul_smul_comm] using hn.2

end Algebra
end KomorebiLp.Split
