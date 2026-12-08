import KomorebiAtomicRealSeqLp

/-! The interleaving map preserves vanishing at infinity. -/

noncomputable section

open Filter Topology Polynomial

namespace KomorebiAtomic

open TransitiveOperators

abbrev RealC0 := ZeroAtInftyContinuousMap ℕ ℝ

private theorem cocompact_nat : cocompact ℕ = atTop := by
  rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

private def weaveC0 (x : C0) : RealC0 :=
  ⟨⟨fun n => (parityIndex n).elim (fun j => (x j).re) (fun j => (x j).im),
    continuous_of_discreteTopology⟩, by
    rw [cocompact_nat, Metric.tendsto_atTop]
    intro ε hε
    have hx := x.zero_at_infty'
    rw [cocompact_nat, Metric.tendsto_atTop] at hx
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨2 * N, fun n hn => ?_⟩
    have hb : ‖x (n / 2)‖ < ε := by simpa [dist_zero_right] using hN (n / 2) (by omega)
    change dist (Sum.elim (fun j => (x j).re) (fun j => (x j).im)
      (if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2))) 0 < ε
    rw [dist_zero_right]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans_lt hb
    · exact (Complex.abs_im_le_norm _).trans_lt hb⟩

private def unweaveC0 (x : RealC0) : C0 :=
  ⟨⟨fun n => (x (2 * n) : ℂ) + Complex.I * (x (2 * n + 1) : ℂ),
    continuous_of_discreteTopology⟩, by
    rw [cocompact_nat, Metric.tendsto_atTop]
    intro ε hε
    have hx := x.zero_at_infty'
    rw [cocompact_nat, Metric.tendsto_atTop] at hx
    obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    change dist ((x (2 * n) : ℂ) + Complex.I * (x (2 * n + 1) : ℂ)) 0 < ε
    rw [dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    have he := hN (2 * n) (by omega)
    have ho := hN (2 * n + 1) (by omega)
    rw [dist_zero_right] at he ho
    change ‖x (2 * n)‖ < ε / 2 at he
    change ‖x (2 * n + 1)‖ < ε / 2 at ho
    linarith⟩

private theorem weaveC0_apply (x : C0) (n : ℕ) :
    weaveC0 x n = (parityIndex n).elim (fun j => (x j).re) (fun j => (x j).im) := rfl

private theorem unweaveC0_apply (x : RealC0) (n : ℕ) :
    unweaveC0 x n =
      (x (parityIndex.symm (Sum.inl n)) : ℂ) +
        Complex.I * (x (parityIndex.symm (Sum.inr n)) : ℂ) := rfl

private theorem c0_norm_le {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (x : ZeroAtInftyContinuousMap ℕ 𝕜) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖x n‖ ≤ C) :
    ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

private theorem c0_apply_le {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (x : ZeroAtInftyContinuousMap ℕ 𝕜) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm x.toBCF n

/-- Complex and real null sequences are isomorphic as real Banach spaces. -/
def realC0Equiv : C0 ≃L[ℝ] RealC0 :=
  (show C0 ≃ₗ[ℝ] RealC0 from
    { toFun := weaveC0
      invFun := unweaveC0
      left_inv x := ZeroAtInftyContinuousMap.ext fun n => by
        simp only [unweaveC0_apply, weaveC0_apply, parityIndex.apply_symm_apply,
          Sum.elim_inl, Sum.elim_inr]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      right_inv x := ZeroAtInftyContinuousMap.ext fun n => by
        rw [weaveC0_apply]
        cases h : parityIndex n with
        | inl j =>
          have hj : parityIndex.symm (Sum.inl j) = n := by rw [← h, parityIndex.symm_apply_apply]
          simp [unweaveC0_apply, hj, Complex.mul_re]
        | inr j =>
          have hj : parityIndex.symm (Sum.inr j) = n := by rw [← h, parityIndex.symm_apply_apply]
          simp [unweaveC0_apply, hj, Complex.mul_im]
      map_add' x y := ZeroAtInftyContinuousMap.ext fun n => by
        change weaveC0 (x + y) n = weaveC0 x n + weaveC0 y n
        simp only [weaveC0_apply]
        cases parityIndex n <;> simp [Complex.add_re, Complex.add_im]
      map_smul' c x := ZeroAtInftyContinuousMap.ext fun n => by
        change weaveC0 (c • x) n = c * weaveC0 x n
        simp only [weaveC0_apply]
        cases parityIndex n <;> simp }).toContinuousLinearEquivOfBounds
    1 2
    (fun x => c0_norm_le _ (by positivity) fun n => by
      change ‖weaveC0 x n‖ ≤ 1 * ‖x‖
      rw [weaveC0_apply, one_mul]
      cases parityIndex n with
      | inl j => exact (Complex.abs_re_le_norm _).trans (c0_apply_le x j)
      | inr j => exact (Complex.abs_im_le_norm _).trans (c0_apply_le x j))
    (fun x => c0_norm_le _ (by positivity) fun n => by
      change ‖unweaveC0 x n‖ ≤ 2 * ‖x‖
      rw [unweaveC0_apply, two_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      exact add_le_add (c0_apply_le x _) (c0_apply_le x _))

/-- Every nonzero vector in real `c₀` has a norm-dense real polynomial orbit. -/
theorem exists_real_c0 :
    ∃ T : RealC0 →L[ℝ] RealC0, ‖T‖ ≤ 1 ∧ spectralRadius ℝ T = 0 ∧
      gelfandRadius T = 0 ∧
      ∀ x : RealC0, x ≠ 0 → Dense (Set.range fun q : ℝ[X] => aeval T q x) :=
  exists_real_dense_polynomial_of_exponential realC0Equiv hasHypercyclicExponential_c0

/-- Lin's complex null-sequence operator, normalized to a contraction. -/
theorem exists_complex_c0 :
    ∃ T : C0 →L[ℂ] C0, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      ∀ x : C0, x ≠ 0 → Dense (Set.range fun q : ℂ[X] => aeval T q x) := by
  obtain ⟨Q, hσ, hcyc, -, -⟩ := hasHypercyclicExponential_c0
  let c : ℝ := (1 + ‖Q‖)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let T : C0 →L[ℂ] C0 := (c : ℂ) • Q
  have hn : ‖T‖ ≤ 1 := by
    change ‖(c : ℂ) • Q‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    calc
      _ ≤ c * (1 + ‖Q‖) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = _ := inv_mul_cancel₀ (by positivity)
  have hzero : spectralRadius ℂ Q = 0 := by
    rw [spectralRadius_eq_of_unital (𝕜 := ℂ) Q, hσ]
    simp
  refine ⟨T, hn, ?_, fun x hx => (hcyc.dense_aeval hx).mono ?_⟩
  · change spectralRadius ℂ ((c : ℂ) • Q) = 0
    rw [spectralRadius_smul, hzero, mul_zero]
  · rintro _ ⟨q, rfl⟩
    have hs : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    refine ⟨q.comp ((c : ℂ)⁻¹ • (X : ℂ[X])), ?_⟩
    have he : aeval T ((c : ℂ)⁻¹ • (X : ℂ[X])) = Q := by
      rw [map_smul, aeval_X]
      change (c : ℂ)⁻¹ • ((c : ℂ) • Q) = Q
      rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    change aeval T (q.comp ((c : ℂ)⁻¹ • X)) x = aeval Q q x
    rw [aeval_comp, he]

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_real_c0
#print axioms KomorebiAtomic.exists_complex_c0
