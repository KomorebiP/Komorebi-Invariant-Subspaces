import KomorebiLp.PositiveAffineNorm
import KomorebiLp.PositiveMatrixTower
import KomorebiLp.PositiveLimit
import KomorebiLp.PositiveCone
import KomorebiLp.PositiveSchedule

/-! Realize the common nilpotent stages on the Lebesgue spaces, with summable
movement and the power estimates needed for the norm limit. -/

namespace KomorebiLp.PositiveLebesgueTower

open MeasureTheory Set Filter PositiveCompanion WeightedSuccessor PositiveMatrixTower
open scoped ENNReal Topology ComplexOrder

noncomputable abbrev μ : Measure ℝ := volume.restrict (Icc 0 1)
noncomputable abbrev Space (p : ℝ≥0∞) := Lp ℂ p μ

theorem cell_in_unit (n : ℕ) (i : Fin (dim n)) :
    Ico (cell n i).left (cell n i).right ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx => ⟨((cells_spec n).1 i).1.trans hx.1,
    hx.2.le.trans ((cells_spec n).1 i).2.2⟩

noncomputable def realize {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) : Space p →L[ℂ] Space p :=
  PositiveAffineNorm.cellOperator (cell n) (cell_length_pos n) (cell_real_disjoint n)
    A hA (cell_in_unit n)

theorem realize_coe {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (f : Space p) :
    realize n A hA f =ᵐ[μ] cellAction (cell n) (Matrix.of (entry A)) f :=
  PositiveAffineNorm.cellOperator_coe (cell n) (cell_length_pos n) (cell_real_disjoint n)
    A hA (cell_in_unit n) f

theorem realize_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) : ‖realize (p := p) n A hA‖ ≤ 1 :=
  PositiveAffineNorm.norm_cellOperator_le (cell n) (cell_length_pos n) (cell_real_disjoint n)
    A hA (cell_in_unit n)

theorem matrix_mul_eq {d : ℕ} (A B : MatrixOp d) :
    Matrix.of (entry (A * B)) = Matrix.of (entry A) * Matrix.of (entry B) := by
  ext i j
  change A (B (basisVector j)) i = ∑ k, entry A i k * entry B k j
  rw [apply_eq_sum_entry]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem realize_pow_succ_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (f : Space p) (k : ℕ) :
    ((realize n A hA ^ (k + 1)) f : ℝ → ℂ) =ᵐ[μ]
      cellAction (cell n) (Matrix.of (entry (A ^ (k + 1)))) f := by
  induction k with
  | zero => simpa only [Nat.zero_add, pow_one] using realize_coe n A hA f
  | succ k ih =>
    rw [pow_succ' (realize n A hA), mul_apply_eq_comp]
    refine (realize_coe n A hA _).trans ?_
    refine (cellAction_congr_ae (cell n) (cell_length_pos n) (cell_real_disjoint n)
      _ (cell_in_unit n) ih).trans ?_
    have he : Matrix.of (entry (A ^ (k + 1 + 1))) =
        Matrix.of (entry A) * Matrix.of (entry (A ^ (k + 1))) := by
      rw [pow_succ' A (k + 1), matrix_mul_eq]
    rw [he, cellAction_mul (cell n) (cell_length_pos n)
      (cell_real_disjoint n)]

theorem realize_nilpotent {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (s : Stage n) :
    realize (p := p) n s.op s.bound_one ^ dim n = 0 := by
  have hn : 0 < dim n := (Nat.succ_pos n).trans_le (dim_ge n)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp := realize_pow_succ_ae n s.op s.bound_one f k
  have hk' : dim n = k + 1 := hk
  rw [← hk', s.nilpotent] at hp
  refine hp.trans ?_
  filter_upwards [Lp.coeFn_zero ℂ p μ] with x hx
  change cellAction (cell n) (Matrix.of (entry (0 : MatrixOp (dim n)))) f x = (0 : Space p) x
  rw [show (0 : Space p) x = 0 from hx]
  simp [cellAction, entry]

private theorem realize_sub_le_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A B : MatrixOp (dim n)) (hB : Bound (weights n) B 1) (R : Space p →L[ℂ] Space p)
    (hR : ∀ f : Space p, R f =ᵐ[μ] cellAction (cell n) (Matrix.of (entry A)) f)
    {δ : ℝ} (hδ : 0 < δ) (h : Bound (weights n) (B - A) δ) :
    ‖realize n B hB - R‖ ≤ δ := by
  let C : MatrixOp (dim n) := (↑δ⁻¹ : ℂ) • (B - A)
  have hC : Bound (weights n) C 1 := by
    have hs := h.smul (↑δ⁻¹ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
      inv_mul_cancel₀ hδ.ne'] at hs
    exact hs
  let D := realize (p := p) n C hC
  have hD : ‖D‖ ≤ 1 := realize_norm _ _ _
  have hEq : realize n B hB - R =
      (δ : ℂ) • D := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have hdiff := (realize_coe n B hB f).sub (hR f)
    have hmatrix : Matrix.of (entry C) = (↑δ⁻¹ : ℂ) •
        (Matrix.of (entry B) - Matrix.of (entry A)) := by
      ext i j
      exact (entry_smul _ _ _ _).trans (congrArg (_ * ·) (entry_sub _ _ _ _))
    have hDvalue := realize_coe n C hC f
    rw [hmatrix, cellAction_smul_matrix, cellAction_sub_matrix] at hDvalue
    rw [sub_apply, smul_apply]
    filter_upwards [Lp.coeFn_sub (realize n B hB f) (R f), hdiff,
      Lp.coeFn_smul (δ : ℂ) (D f), hDvalue]
      with x hx hfx hsx hdx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx hfx hsx hdx ⊢
    rw [hx, hsx]
    rw [hdx, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ.ne',
      Complex.ofReal_one, one_mul]
    exact hfx
  rw [hEq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  simpa using mul_le_mul_of_nonneg_left hD hδ.le

theorem realize_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A B : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (hB : Bound (weights n) B 1)
    {δ : ℝ} (hδ : 0 < δ) (h : Bound (weights n) (B - A) δ) :
    ‖realize (p := p) n B hB - realize n A hA‖ ≤ δ :=
  realize_sub_le_aux n A B hB _ (realize_coe n A hA) hδ h

theorem realize_matrixStep_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (B : MatrixOp (dim (n + 1)))
    (hA : Bound (weights n) A 1) (hB : Bound (weights (n + 1)) B 1)
    {δ : ℝ} (hδ : 0 < δ)
    (h : Bound (weights (n + 1))
      (B - (show MatrixOp (dim (n + 1)) from (standardCopies (dim n)).alpha A)) δ) :
    ‖realize (p := p) (n + 1) B hB - realize n A hA‖ ≤ δ := by
  apply realize_sub_le_aux (n + 1) _ B hB _ _ hδ h
  intro f
  rw [cellAction_repeat]
  exact realize_coe n A hA f

theorem realize_step_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (s : Stage n) (t : Stage (n + 1)) {δ : ℝ} (hδ : 0 < δ)
    (h : Bound (weights (n + 1)) (t.op - repeated s) δ) :
    ‖realize (p := p) (n + 1) t.op t.bound_one - realize n s.op s.bound_one‖ ≤ δ :=
  realize_matrixStep_le n s.op t.op s.bound_one t.bound_one hδ h

/-- The common matrix sequence meets both the power budget and the cyclicity budgets. -/
noncomputable def normStages (n : ℕ) : Stage n :=
  PositiveSchedule.stage n

noncomputable def normLimitData (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PositiveLimit.Stages ℂ (Space p) where
  op n := realize n (normStages n).op (normStages n).bound_one
  delta := PositiveSchedule.delta
  size := dim
  root := PositiveSchedule.rate
  contract n := realize_norm n _ _
  step n := realize_step_le n (normStages n) (normStages (n + 1))
    (PositiveSchedule.states n).delta_pos (PositiveSchedule.movement n)
  halve := PositiveSchedule.delta_halve
  nilpotent n := realize_nilpotent n (normStages n)
  size_pos := PositiveSchedule.dim_pos
  root_nonneg _ := by unfold PositiveSchedule.rate; positivity
  root_zero := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  power_budget := PositiveSchedule.power_budget

theorem normLimit_delta_pos (n : ℕ) : 0 < (normLimitData ∞).delta n :=
  (PositiveSchedule.states n).delta_pos

theorem normLimit_matrixStep (n : ℕ) :
    Bound (weights (n + 1)) ((normStages (n + 1)).op - repeated (normStages n))
      ((normLimitData ∞).delta n) :=
  PositiveSchedule.movement n

theorem space_nontrivial (p : ℝ≥0∞) [Fact (1 ≤ p)] : Nontrivial (Space p) := by
  have hμ : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
  have hf : μ Set.univ ≠ ∞ := by simp [hμ]
  let f : Space p := indicatorConstLp p MeasurableSet.univ hf (1 : ℂ)
  have hn : ‖f‖ = 1 := by
    have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
    have hpos : μ Set.univ ≠ 0 := by simp [hμ]
    change ‖indicatorConstLp p MeasurableSet.univ hf (1 : ℂ)‖ = 1
    rw [norm_indicatorConstLp' hp hpos]
    simp [measureReal_def, hμ]
  exact ⟨⟨f, 0, fun he => by simp [he] at hn⟩⟩

/-- The concrete affine stages have one compatible quasinilpotent norm limit
on all of the Lebesgue spaces, including \(L^\infty\). -/
theorem exists_common_norm_limit :
    ∃ T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Space p →L[ℂ] Space p,
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], Tendsto (normLimitData p).op atTop (𝓝 (T p)) ∧
        ‖T p‖ ≤ 1 ∧ spectralRadius ℂ (T p) = 0) ∧
      ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : Space p) (y : Space q),
        x =ᵐ[μ] y → T p x =ᵐ[μ] T q y := by
  apply PositiveLimit.compatible_of_stages normLimitData space_nontrivial
  intro p q _ _ n x y hxy
  exact PositiveAffineNorm.cellOperator_agrees (cell n) (cell_length_pos n)
    (cell_real_disjoint n) (normStages n).op (normStages n).bound_one (cell_in_unit n)
    x y hxy

theorem norm_limit_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (f : Space p)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) : ∀ᵐ x ∂μ, 0 ≤ T f x := by
  have hlim := (ContinuousLinearMap.apply ℂ (Space p) f).continuous.tendsto T |>.comp hT
  apply PositiveCone.isClosed_nonnegative.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  let s := normStages n
  have h := PositiveCone.cellAction_nonneg (cell n) (cell_length_pos n) (cell_real_disjoint n)
    (Matrix.of (entry s.op)) s.triangular.nonnegative (cell_in_unit n) hf
  filter_upwards [realize_coe n s.op s.bound_one f, h] with x he hx
  exact he.symm ▸ hx

/-- The concrete stages give a common positive quasinilpotent contraction.
This norm-limit result concerns positivity, spectrum and compatibility. -/
theorem exists_common_positive_norm_limit :
    ∃ T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Space p →L[ℂ] Space p,
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖T p‖ ≤ 1 ∧ spectralRadius ℂ (T p) = 0 ∧
        ∀ f : Space p, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T p f x) ∧
      ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : Space p) (y : Space q),
        x =ᵐ[μ] y → T p x =ᵐ[μ] T q y := by
  obtain ⟨T, hT, hagree⟩ := exists_common_norm_limit
  refine ⟨T, ?_, hagree⟩
  intro p _
  exact ⟨(hT p).2.1, (hT p).2.2, fun f hf => norm_limit_nonneg p (T p) (hT p).1 f hf⟩

end KomorebiLp.PositiveLebesgueTower
