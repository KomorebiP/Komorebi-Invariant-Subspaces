import KomorebiAtomicRealification

/-! Interleave the real and imaginary coordinates of complex counting-measure
sequence spaces. -/

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators

/-- The even and odd positions in an interleaved sequence. -/
def parityIndex : ℕ ≃ ℕ ⊕ ℕ where
  toFun n := if n % 2 = 0 then .inl (n / 2) else .inr (n / 2)
  invFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
  left_inv n := by
    change Sum.elim (fun j => 2 * j) (fun j => 2 * j + 1)
      (if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)) = n
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
  right_inv i := by
    cases i with
    | inl n =>
      change (if (2 * n) % 2 = 0 then Sum.inl (2 * n / 2) else Sum.inr (2 * n / 2)) = _
      simp
    | inr n =>
      change (if (2 * n + 1) % 2 = 0 then Sum.inl ((2 * n + 1) / 2) else Sum.inr ((2 * n + 1) / 2)) = _
      rw [ite_eq_right (by omega)]
      congr 1
      omega

abbrev RealSeqLp (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem parity_hasSum (hp : 0 < p.toReal) (a b : RealSeqLp p) :
    HasSum (fun n => ‖Sum.elim a b (parityIndex n)‖ ^ p.toReal)
      (‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal) := by
  apply (parityIndex.hasSum_iff (f := fun i => ‖Sum.elim a b i‖ ^ p.toReal)).mpr
  apply HasSum.sum
  · exact lp.hasSum_norm hp a
  · exact lp.hasSum_norm hp b

private def parityJoin (a b : RealSeqLp p) : RealSeqLp p :=
  ⟨fun n => Sum.elim a b (parityIndex n), by
    by_cases hp : p = ⊤
    · subst p
      apply memℓp_infty_iff.mpr
      refine ⟨max ‖a‖ ‖b‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      change ‖Sum.elim a b (parityIndex n)‖ ≤ max ‖a‖ ‖b‖
      cases h : parityIndex n with
      | inl j => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero a j).trans (le_max_left _ _)
      | inr j => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero b j).trans (le_max_right _ _)
    · exact memℓp_gen (parity_hasSum (p.toReal_pos_iff_ne_top.mpr hp) a b).summable⟩

private def pull {E : Type*} [NormedAddCommGroup E] (j : ℕ ↪ ℕ) (x : lp (fun _ : ℕ => E) p) :
    lp (fun _ : ℕ => E) p :=
  ⟨fun n => x (j n), by
    by_cases hp : p = ⊤
    · subst p
      apply memℓp_infty_iff.mpr
      exact ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (j n)⟩
    · have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
      refine memℓp_gen' (C := ‖x‖ ^ p.toReal) (fun s => ?_)
      change ∑ n ∈ s, ‖x (j n)‖ ^ p.toReal ≤ _
      simpa only [Finset.sum_map] using lp.sum_rpow_le_norm_rpow hr x (s.map j)⟩

private theorem norm_pull_le {E : Type*} [NormedAddCommGroup E] (j : ℕ ↪ ℕ)
    (x : lp (fun _ : ℕ => E) p) : ‖pull j x‖ ≤ ‖x‖ := by
  by_cases hp : p = ⊤
  · subst p
    exact lp.norm_le_of_forall_le (norm_nonneg _) (fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x (j n))
  · have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
    apply lp.norm_le_of_forall_sum_le hr (norm_nonneg _)
    intro s
    change ∑ n ∈ s, ‖x (j n)‖ ^ p.toReal ≤ _
    simpa only [Finset.sum_map] using lp.sum_rpow_le_norm_rpow hr x (s.map j)

private def evenIndex : ℕ ↪ ℕ := ⟨parityIndex.symm ∘ Sum.inl, parityIndex.symm.injective.comp Sum.inl_injective⟩
private def oddIndex : ℕ ↪ ℕ := ⟨parityIndex.symm ∘ Sum.inr, parityIndex.symm.injective.comp Sum.inr_injective⟩

private def realPart (x : SeqLp p) : RealSeqLp p :=
  ⟨fun n => (x n).re, (lp.memℓp x).mono' (fun n => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (x n))⟩

private def imagPart (x : SeqLp p) : RealSeqLp p :=
  ⟨fun n => (x n).im, (lp.memℓp x).mono' (fun n => by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (x n))⟩

private def ofRealSequence (a : RealSeqLp p) : SeqLp p :=
  ⟨fun n => (a n : ℂ), (lp.memℓp a).mono' (fun n => by simp)⟩

private def weave (x : SeqLp p) : RealSeqLp p := parityJoin (realPart x) (imagPart x)

private def unweave (x : RealSeqLp p) : SeqLp p :=
  ofRealSequence (pull evenIndex x) + Complex.I • ofRealSequence (pull oddIndex x)

@[simp] private theorem weave_apply (x : SeqLp p) (n : ℕ) :
    weave x n = Sum.elim (fun j => (x j).re) (fun j => (x j).im) (parityIndex n) := rfl

@[simp] private theorem unweave_apply (x : RealSeqLp p) (n : ℕ) :
    unweave x n = (x (parityIndex.symm (Sum.inl n)) : ℂ) +
        Complex.I * (x (parityIndex.symm (Sum.inr n)) : ℂ) := rfl

private theorem weave_bound (x : SeqLp p) : ‖weave x‖ ≤ 2 * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hre : ‖realPart x‖ ≤ ‖x‖ := lp.norm_mono hp0
    (fun n => by simpa [realPart, Real.norm_eq_abs] using Complex.abs_re_le_norm (x n))
  have him : ‖imagPart x‖ ≤ ‖x‖ := lp.norm_mono hp0
    (fun n => by simpa [imagPart, Real.norm_eq_abs] using Complex.abs_im_le_norm (x n))
  by_cases hp : p = ⊤
  · subst p
    refine lp.norm_le_of_forall_le (by positivity) (fun n => ?_)
    rw [weave_apply]
    have h (j : ℕ) : ‖x j‖ ≤ 2 * ‖x‖ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x j).trans (by linarith [norm_nonneg x])
    cases parityIndex n with
    | inl j => simpa only [Sum.elim_inl, Real.norm_eq_abs] using (Complex.abs_re_le_norm (x j)).trans (h j)
    | inr j => simpa only [Sum.elim_inr, Real.norm_eq_abs] using (Complex.abs_im_le_norm (x j)).trans (h j)
  · have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
    have h1 : 1 ≤ p.toReal := by
      exact_mod_cast ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    apply lp.norm_le_of_tsum_le hr (by positivity)
    change (∑' n, ‖Sum.elim (realPart x) (imagPart x) (parityIndex n)‖ ^ p.toReal) ≤ _
    rw [(parity_hasSum hr (realPart x) (imagPart x)).tsum_eq]
    calc
      _ ≤ ‖x‖ ^ p.toReal + ‖x‖ ^ p.toReal := by gcongr
      _ = (2 : ℝ) * ‖x‖ ^ p.toReal := by ring
      _ ≤ (2 * ‖x‖) ^ p.toReal := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1

private theorem unweave_bound (x : RealSeqLp p) : ‖unweave x‖ ≤ 2 * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h (a : RealSeqLp p) : ‖ofRealSequence a‖ ≤ ‖a‖ := lp.norm_mono hp0 (fun n => by
    change ‖(a n : ℂ)‖ ≤ _
    simp)
  change ‖ofRealSequence (pull evenIndex x) + Complex.I • ofRealSequence (pull oddIndex x)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, two_mul]
  exact add_le_add ((h _).trans (norm_pull_le _ _)) ((h _).trans (norm_pull_le _ _))

/-- Interleaving is a bounded real-linear equivalence for every sequence norm
in the Banach range. -/
def realSeqLpEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] : SeqLp p ≃L[ℝ] RealSeqLp p :=
  (show SeqLp p ≃ₗ[ℝ] RealSeqLp p from
    { toFun := weave
      invFun := unweave
      left_inv := by
        intro x
        apply Subtype.ext
        funext n
        change unweave (weave x) n = x n
        simp only [unweave_apply, weave_apply, parityIndex.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      right_inv := by
        intro x
        apply Subtype.ext
        funext n
        change weave (unweave x) n = x n
        rw [weave_apply]
        cases h : parityIndex n with
        | inl j =>
          have hj : parityIndex.symm (Sum.inl j) = n := by rw [← h, parityIndex.symm_apply_apply]
          simp [unweave_apply, hj, Complex.mul_re]
        | inr j =>
          have hj : parityIndex.symm (Sum.inr j) = n := by rw [← h, parityIndex.symm_apply_apply]
          simp [unweave_apply, hj, Complex.mul_im]
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        change weave (x + y) n = weave x n + weave y n
        simp only [weave_apply]
        cases parityIndex n <;> simp [Complex.add_re, Complex.add_im]
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        change weave (c • x) n = c * weave x n
        simp only [weave_apply]
        cases parityIndex n <;> simp [lp.coeFn_smul] }).toContinuousLinearEquivOfBounds
    2 2 weave_bound unweave_bound

section EllThree

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The real ℓ³ theorem obtained by interleaving the realification of Lin's
complex dense-power operator. -/
theorem exists_real_ellThree :
    ∃ T : RealSeqLp 3 →L[ℝ] RealSeqLp 3, ‖T‖ ≤ 1 ∧ spectralRadius ℝ T = 0 ∧
      gelfandRadius T = 0 ∧
      ∀ x : RealSeqLp 3, x ≠ 0 → Dense (Set.range fun q : ℝ[X] => Polynomial.aeval T q x) :=
  exists_real_dense_polynomial_of_exponential (realSeqLpEquiv 3)
    (hasHypercyclicExponential_seqLp 3 (by norm_num))

end EllThree

/-- The real theorem for every finite exponent in the Banach range. -/
theorem exists_real_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ T : RealSeqLp p →L[ℝ] RealSeqLp p, ‖T‖ ≤ 1 ∧ spectralRadius ℝ T = 0 ∧
      gelfandRadius T = 0 ∧
      ∀ x : RealSeqLp p, x ≠ 0 → Dense (Set.range fun q : ℝ[X] => Polynomial.aeval T q x) :=
  exists_real_dense_polynomial_of_exponential (realSeqLpEquiv p)
    (hasHypercyclicExponential_seqLp p hp)

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_real_ellThree
#print axioms KomorebiAtomic.exists_real_seqLp
