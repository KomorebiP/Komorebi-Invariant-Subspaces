import TransitiveOperators.SeqSpace.StepAux

/-! Uniform norm comparisons for transporting the signed successor to the
weighted coordinate step. The constants do not depend on the middle space. -/

open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators

/-- The sum of nonnegative coordinates bounds their three-coordinate norm. -/
theorem pcomb_le_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    pcomb p x y z ≤ x + y + z := by
  have hxy := pcomb_add_le (p := p) x 0 0 0 y 0
  have hxyz := pcomb_add_le (p := p) x y 0 0 0 z
  simp only [add_zero, zero_add, pcomb_left, pcomb_mid, abs_of_nonneg hx,
    abs_of_nonneg hy] at hxy
  simp only [add_zero, zero_add, pcomb_right, abs_of_nonneg hz] at hxyz
  linarith

/-- The ordinary and auxiliary chart norms are uniformly equivalent to the
sum of the three slot norms. Choose the constants using the old norm
equivalence and weights, before choosing the middle space. -/
theorem exists_uniform_chart_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a w : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : E ≃L[ℂ] E) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {M E' : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
        [NormedAddCommGroup E'] [NormedSpace ℂ E'] (G' : E' ≃L[ℂ] E')
        (S : SeqStep p a w E M E' (fun x => ‖G x‖) (fun x => ‖G' x‖))
        (z : E'),
        let slots := ‖S.fst z‖ + ‖S.lst z‖ + ‖S.mid z‖
        ‖z‖ ≤ A * slots ∧ slots ≤ B * ‖z‖ ∧
          ‖G' z‖ ≤ A * slots ∧ slots ≤ B * ‖G' z‖ := by
  let g := ‖G.toContinuousLinearMap‖
  let k := ‖G.symm.toContinuousLinearMap‖
  let l := pw p a
  let r := pw p (1 - a)
  have hg : 0 ≤ g := norm_nonneg _
  have hk : 0 ≤ k := norm_nonneg _
  have hl : 0 < l := pw_pos p ha0
  have hr : 0 < r := pw_pos p (sub_pos.mpr ha1)
  have hG (x : E) : ‖G x‖ ≤ g * ‖x‖ := G.toContinuousLinearMap.le_opNorm x
  have hGinv (x : E) : ‖x‖ ≤ k * ‖G x‖ := by
    simpa [k] using G.symm.toContinuousLinearMap.le_opNorm (G x)
  let A := 1 + w * g + (l + r) * g
  let B := 3 + k / w + k / l + k / r
  refine ⟨A, B, by dsimp [A]; positivity, by dsimp [B]; positivity, ?_⟩
  intro M E' _ _ _ _ G' S z
  dsimp only
  let u := S.fst z
  let v := S.lst z
  let c := S.mid z
  let U := ‖u‖ + ‖v‖ + ‖c‖
  have hU : 0 ≤ U := by dsimp [U]; positivity
  change ‖z‖ ≤ A * U ∧ U ≤ B * ‖z‖ ∧ ‖G' z‖ ≤ A * U ∧ U ≤ B * ‖G' z‖
  have ho : ‖z‖ = pcomb p ‖v‖ (w * ‖G (u - v)‖) ‖c‖ := S.norm_eq z
  have hy : ‖G' z‖ = pcomb p (l * ‖G u‖) (r * ‖G v‖) ‖c‖ := S.ny_eq z
  have hvU : ‖v‖ ≤ U := by dsimp [U]; linarith [norm_nonneg u, norm_nonneg c]
  have huU : ‖u‖ ≤ U := by dsimp [U]; linarith [norm_nonneg v, norm_nonneg c]
  have huvU : ‖u‖ + ‖v‖ ≤ U := le_add_of_nonneg_right (norm_nonneg c)
  have hvcU : ‖v‖ + ‖c‖ ≤ U := by dsimp [U]; linarith [norm_nonneg u]
  have hcU : ‖c‖ ≤ U := by dsimp [U]; linarith [norm_nonneg u, norm_nonneg v]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmove : w * ‖G (u - v)‖ ≤ (w * g) * U := by
      calc
        _ ≤ w * (g * ‖u - v‖) := mul_le_mul_of_nonneg_left (hG _) hw.le
        _ = (w * g) * ‖u - v‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans huvU) (by positivity)
    have hsum := pcomb_le_sum (p := p) (norm_nonneg v)
      (mul_nonneg hw.le (norm_nonneg (G (u - v)))) (norm_nonneg c)
    rw [ho]
    calc
      _ ≤ ‖v‖ + w * ‖G (u - v)‖ + ‖c‖ := hsum
      _ ≤ U + (w * g) * U := by linarith
      _ ≤ A * U := by
        rw [← one_add_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hU
  · have hv : ‖v‖ ≤ ‖z‖ := by
      rw [ho]
      simpa only [abs_norm] using abs_le_pcomb_left (p := p) ‖v‖ (w * ‖G (u - v)‖) ‖c‖
    have hc : ‖c‖ ≤ ‖z‖ := by
      rw [ho]
      simpa only [abs_norm] using abs_le_pcomb_right (p := p) ‖v‖ (w * ‖G (u - v)‖) ‖c‖
    have hwD : w * ‖G (u - v)‖ ≤ ‖z‖ := by
      rw [ho]
      simpa only [abs_of_nonneg (mul_nonneg hw.le (norm_nonneg (G (u - v))))] using
        abs_le_pcomb_mid (p := p) ‖v‖ (w * ‖G (u - v)‖) ‖c‖
    have hD : ‖G (u - v)‖ ≤ ‖z‖ / w := (le_div_iff₀ hw).2 (by rwa [mul_comm])
    have hdiff : ‖u - v‖ ≤ (k / w) * ‖z‖ :=
      (hGinv (u - v)).trans <| (mul_le_mul_of_nonneg_left hD hk).trans_eq (by ring)
    have hu : ‖u‖ ≤ ‖v‖ + (k / w) * ‖z‖ := by
      have h := (norm_sub_norm_le u v).trans hdiff
      linarith
    calc
      U ≤ (3 + k / w) * ‖z‖ := by dsimp [U]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by dsimp [B]; linarith [div_nonneg hk hl.le, div_nonneg hk hr.le]) (norm_nonneg _)
  · have hleft : l * ‖G u‖ ≤ l * g * U := by
      exact (mul_le_mul_of_nonneg_left ((hG u).trans (mul_le_mul_of_nonneg_left huU hg))
        hl.le).trans_eq (by ring)
    have hright : r * ‖G v‖ ≤ r * g * U := by
      exact (mul_le_mul_of_nonneg_left ((hG v).trans (mul_le_mul_of_nonneg_left hvU hg))
        hr.le).trans_eq (by ring)
    rw [hy]
    calc
      _ ≤ l * ‖G u‖ + r * ‖G v‖ + ‖c‖ :=
        pcomb_le_sum (by positivity) (by positivity) (norm_nonneg c)
      _ ≤ (1 + (l + r) * g) * U := by nlinarith
      _ ≤ A * U := by
        apply mul_le_mul_of_nonneg_right _ hU
        dsimp [A]
        linarith [mul_nonneg hw.le hg]
  · have hleft : l * ‖G u‖ ≤ ‖G' z‖ := by
      rw [hy]
      simpa only [abs_of_nonneg (mul_nonneg hl.le (norm_nonneg (G u)))] using
        abs_le_pcomb_left (p := p) (l * ‖G u‖) (r * ‖G v‖) ‖c‖
    have hright : r * ‖G v‖ ≤ ‖G' z‖ := by
      rw [hy]
      simpa only [abs_of_nonneg (mul_nonneg hr.le (norm_nonneg (G v)))] using
        abs_le_pcomb_mid (p := p) (l * ‖G u‖) (r * ‖G v‖) ‖c‖
    have hc : ‖c‖ ≤ ‖G' z‖ := by
      rw [hy]
      simpa only [abs_norm] using abs_le_pcomb_right (p := p) (l * ‖G u‖) (r * ‖G v‖) ‖c‖
    have hu : ‖u‖ ≤ (k / l) * ‖G' z‖ := by
      have h : ‖G u‖ ≤ ‖G' z‖ / l := (le_div_iff₀ hl).2 (by rwa [mul_comm])
      exact (hGinv u).trans ((mul_le_mul_of_nonneg_left h hk).trans_eq (by ring))
    have hv : ‖v‖ ≤ (k / r) * ‖G' z‖ := by
      have h : ‖G v‖ ≤ ‖G' z‖ / r := (le_div_iff₀ hr).2 (by rwa [mul_comm])
      exact (hGinv v).trans ((mul_le_mul_of_nonneg_left h hk).trans_eq (by ring))
    calc
      U ≤ (1 + k / l + k / r) * ‖G' z‖ := by dsimp [U]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by dsimp [B]; linarith [div_nonneg hk hw.le]) (norm_nonneg _)

/-- A bound on an error operator in the sum of the slot norms gives a
bound in both chart norms with the same dimension-independent factor. -/
theorem exists_uniform_chart_operator_bound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a w : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : E ≃L[ℂ] E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M E' : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
        [NormedAddCommGroup E'] [NormedSpace ℂ E'] (G' : E' ≃L[ℂ] E')
        (S : SeqStep p a w E M E' (fun x => ‖G x‖) (fun x => ‖G' x‖))
        (D : E' →L[ℂ] E') {ε : ℝ}, 0 ≤ ε →
        (∀ z, ‖S.fst (D z)‖ + ‖S.lst (D z)‖ + ‖S.mid (D z)‖ ≤
          ε * (‖S.fst z‖ + ‖S.lst z‖ + ‖S.mid z‖)) →
        ‖D‖ ≤ C * ε ∧ ∀ z, ‖G' (D z)‖ ≤ C * ε * ‖G' z‖ := by
  obtain ⟨A, B, hA, hB, hChart⟩ := exists_uniform_chart_bounds (p := p) ha0 ha1 hw G
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro M E' _ _ _ _ G' S D ε hε hD
  have hmove (z : E') (q : ℝ) (hz : ‖S.fst z‖ + ‖S.lst z‖ + ‖S.mid z‖ ≤ B * q) :
      A * (‖S.fst (D z)‖ + ‖S.lst (D z)‖ + ‖S.mid (D z)‖) ≤ A * B * ε * q := by
    calc
      _ ≤ A * (ε * (‖S.fst z‖ + ‖S.lst z‖ + ‖S.mid z‖)) :=
        mul_le_mul_of_nonneg_left (hD z) hA.le
      _ ≤ A * (ε * (B * q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hε) hA.le
      _ = _ := by ring
  refine ⟨ContinuousLinearMap.opNorm_le_bound D (by positivity) ?_, ?_⟩
  · intro z
    exact (hChart G' S (D z)).1.trans (hmove z ‖z‖ (hChart G' S z).2.1)
  · intro z
    exact (hChart G' S (D z)).2.2.1.trans (hmove z ‖G' z‖ (hChart G' S z).2.2.2)

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_uniform_chart_bounds
#print axioms KomorebiAtomic.exists_uniform_chart_operator_bound
