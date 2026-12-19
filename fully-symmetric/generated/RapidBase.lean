import Mathlib.Analysis.SpecialFunctions.Exp
import KomorebiLp.PositiveReach
import KomorebiLp.PositivePathSplit
import KomorebiLp.CoefficientBudget
import KomorebiLp.PositiveAffineNorm
import KomorebiLp.PositiveMatrixTower
import KomorebiLp.PositiveLimit
import KomorebiLp.PositiveCone
import KomorebiLp.PositivePathPairing
import KomorebiLp.StepSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.UniformIntegrable
import KomorebiLp.PositiveAffinePairing
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/- Module PositiveSchedule -/

/-! Choose each positive successor after bounding the loss that its perturbation may cause. -/

namespace KomorebiLp.PositiveSchedule

open PositiveCompanion PositiveMatrixTower PositiveReach PositivePathSplit WeightedSuccessor
open Polynomial

noncomputable def margin : (n : ℕ) → Stage n → ℝ
  | 0, _ => 1
  | n + 1, s => (exists_margin n s).choose

theorem margin_pos (n : ℕ) (s : Stage n) : 0 < margin n s := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact (exists_margin n s).choose_spec.1

theorem margin_spec (n : ℕ) (s : Stage (n + 1)) (x y : K (dim (n + 1)))
    (hx : mass (weights (n + 1)) x ≤ 2) (hy : mass (weights (n + 1)) y ≤ 2)
    (hmx : 1 / 4 ≤ endpointMass n false x) (hmy : 1 / 4 ≤ endpointMass n true y) :
    ∃ A ∈ squareIdeal s.op, Bound (weights (n + 1)) A 1 ∧
      margin (n + 1) s ≤ (pair (weights (n + 1)) (A x) y).re :=
  (exists_margin n s).choose_spec.2 x y hx hy hmx hmy

private theorem exists_coeff_budget {n : ℕ} (s : Stage n) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A ∈ squareIdeal s.op, Bound (weights n) A 1 →
      ∃ q : ℂ[X], aeval s.op (X ^ 2 * q) = A ∧ Assembler.coeffCost (X ^ 2 * q) ≤ 2 * L := by
  obtain ⟨L, hL, h⟩ := CoefficientBudget.exists_coefficient_budget_of_bound s.op (dim n) (by positivity)
  refine ⟨L, hL, fun A hi hb => ?_⟩
  have hnorm : ‖A‖ ≤ dim n := by simpa using hb.opNorm_le
  obtain ⟨q, hq, hcost⟩ := h A hi hnorm
  exact ⟨q, hq, (CoefficientBudget.square_cost q).trans (by linarith)⟩

noncomputable def coeffBudget {n : ℕ} (s : Stage n) : ℝ := (exists_coeff_budget s).choose

theorem coeffBudget_ge_one {n : ℕ} (s : Stage n) : 1 ≤ coeffBudget s :=
  (exists_coeff_budget s).choose_spec.1

theorem coeffBudget_spec {n : ℕ} (s : Stage n) (A : MatrixOp (dim n))
    (hi : A ∈ squareIdeal s.op) (hb : Bound (weights n) A 1) :
    ∃ q : ℂ[X], aeval s.op (X ^ 2 * q) = A ∧
      Assembler.coeffCost (X ^ 2 * q) ≤ 2 * coeffBudget s :=
  (exists_coeff_budget s).choose_spec.2 A hi hb

noncomputable def rate (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

noncomputable def powerCap (n : ℕ) : ℝ :=
  min (rate n ^ dim n / (2 * dim n))
      (Real.exp (-((dim (n+1) : ℝ)^3)) / (2 * dim n))

theorem dim_pos (n : ℕ) : 0 < dim n := (Nat.succ_pos n).trans_le (dim_ge n)

private theorem powerCap_pos (n : ℕ) : 0 < powerCap n := by
  have hd : (0 : ℝ) < dim n := by exact_mod_cast dim_pos n
  unfold powerCap rate
  exact lt_min (by positivity) (by positivity)

/-- The tolerances carried forward with a stage are for its outgoing successor. -/
structure Budgeted (n : ℕ) where
  stage : Stage n
  delta : ℝ
  gamma : ℝ
  delta_pos : 0 < delta
  gamma_pos : 0 < gamma
  delta_power : delta ≤ powerCap n
  delta_coeff : delta ≤ gamma / (4 * coeffBudget stage)
  gamma_margin : gamma ≤ rate n / 8 * margin n stage

private noncomputable def budgeted {n : ℕ} (s : Stage n) (δ γ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) :
    Budgeted n := by
  let g := min (γ / 2) (rate n / 8 * margin n s)
  let d := min (δ / 2) (min (powerCap n) (g / (4 * coeffBudget s)))
  have hg : 0 < g := by
    dsimp [g]
    have := margin_pos n s
    have hr : 0 < rate n := by unfold rate; positivity
    exact lt_min (by positivity) (by positivity)
  have hL : 0 < coeffBudget s := zero_lt_one.trans_le (coeffBudget_ge_one s)
  exact ⟨s, d, g, lt_min (by positivity) (lt_min (powerCap_pos n) (by positivity)),
    hg, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), min_le_right _ _⟩

noncomputable def states : (n : ℕ) → Budgeted n
  | 0 => budgeted initial 1 1 zero_lt_one zero_lt_one
  | n + 1 =>
    let s := states n
    budgeted (exists_next s.stage s.delta_pos s.gamma_pos).choose s.delta s.gamma s.delta_pos s.gamma_pos

noncomputable abbrev stage (n : ℕ) : Stage n := (states n).stage
noncomputable abbrev delta (n : ℕ) : ℝ := (states n).delta
noncomputable abbrev gamma (n : ℕ) : ℝ := (states n).gamma

theorem movement (n : ℕ) :
    Bound (weights (n + 1)) ((stage (n + 1)).op - repeated (stage n)) (delta n) :=
  (exists_next (stage n) (states n).delta_pos (states n).gamma_pos).choose_spec.1

theorem splits (n : ℕ) : Splits (stage n) (stage (n + 1)) (gamma n) :=
  (exists_next (stage n) (states n).delta_pos (states n).gamma_pos).choose_spec.2

theorem delta_halve (n : ℕ) : delta (n + 1) ≤ delta n / 2 := min_le_left _ _

theorem gamma_halve (n : ℕ) : gamma (n + 1) ≤ gamma n / 2 := min_le_left _ _

theorem power_budget (n : ℕ) : (dim n : ℝ) * (2 * delta n) ≤ rate n ^ dim n := by
  have h := (le_min_iff.mp (states n).delta_power).1
  have hd : (0 : ℝ) < dim n := by exact_mod_cast dim_pos n
  have h' := (le_div_iff₀ (show 0 < 2 * (dim n : ℝ) by positivity)).mp h
  linarith only [h', show (dim n : ℝ) * (2 * delta n) = delta n * (2 * dim n) by ring]

theorem rapid_budget (n : ℕ) :
    (dim n : ℝ) * (2 * delta n) ≤ Real.exp (-((dim (n+1) : ℝ)^3)) := by
  have h := (le_min_iff.mp (states n).delta_power).2
  have hd : (0 : ℝ) < dim n := by exact_mod_cast dim_pos n
  have h' := (le_div_iff₀ (show 0 < 2 * (dim n : ℝ) by positivity)).mp h
  linarith only [h', show (dim n : ℝ) * (2 * delta n) = delta n * (2 * dim n) by ring]

theorem polynomial_budget (n : ℕ) : (2 * coeffBudget (stage n)) * (2 * delta n) ≤ gamma n := by
  have hL := zero_lt_one.trans_le (coeffBudget_ge_one (stage n))
  have h := (le_div_iff₀ (show 0 < 4 * coeffBudget (stage n) by positivity)).mp (states n).delta_coeff
  exact h.trans_eq' (by ring)

/-- A finite-depth split and the final polynomial perturbation together cost at most one
geometric budget, measured against the margin at the original stage. -/
theorem split_and_limit_budget (n k : ℕ) :
    splitError gamma n k + gamma (n + k) ≤ rate n / 4 * margin n (stage n) := by
  have h (k : ℕ) : splitError gamma n k + 2 * gamma (n + k) ≤ 2 * gamma n := by
    induction k with
    | zero => simp [splitError]
    | succ k ih =>
      have hh := gamma_halve (n + k)
      change splitError gamma n k + gamma (n + k) + 2 * gamma (n + k + 1) ≤ _
      linarith
  have hp := (states (n + k)).gamma_pos
  have hm := (states n).gamma_margin
  change 0 < gamma (n + k) at hp
  change gamma n ≤ rate n / 8 * margin n (stage n) at hm
  linarith [h k]

end KomorebiLp.PositiveSchedule

/- Module PositiveLebesgueTower -/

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

/- Module PositiveSeparation -/

/-! The same finite pairing lower bound for all primal and dual exponents. -/

namespace KomorebiLp.PositiveSeparation

open PositiveCompanion PositiveMatrixTower PositiveReach PositivePathPairing PositivePathSplit
  WeightedSuccessor
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] PositiveCompanion.dim

noncomputable def extend (n : ℕ) (x : K (dim n)) : K (dim (n + 1)) :=
  WithLp.toLp 2 fun i => ((slotIndex (dim n)).symm i).elim (fun j => x j.1) (fun _ => 0)

@[simp] theorem extend_copy (n : ℕ) (x : K (dim n)) (i : Fin (dim n)) (b : Bool) :
    extend n x (slotIndex (dim n) (.inl (i, b))) = x i := by
  change (Sum.elim _ _ ((slotIndex (dim n)).symm (slotIndex (dim n) (.inl (i, b))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem extend_fresh (n : ℕ) (x : K (dim n)) (i : FreshSlot (dim n)) :
    extend n x (slotIndex (dim n) (.inr i)) = 0 := by
  change (Sum.elim _ _ ((slotIndex (dim n)).symm (slotIndex (dim n) (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem pull_extend (n : ℕ) (b : Bool) (x : K (dim n)) :
    pull n b (extend n x) = x := by
  ext i
  simp only [pull_apply, extend_copy]

noncomputable def extendPath (n : ℕ) (x : K (dim n)) : (k : ℕ) → K (dim (n + k))
  | 0 => x
  | k + 1 => extend (n + k) (extendPath n x k)

@[simp] theorem pull_extendPath (n : ℕ) (x : K (dim n)) (k : ℕ) (s : Path k) :
    pullPath n k s (extendPath n x k) = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (pullPath n k (Fin.tail s)) (pull_extend _ _ _)).trans (ih _)

@[simp] theorem pull_sub (n : ℕ) (b : Bool) (x y : K (dim (n + 1))) :
    pull n b (x - y) = pull n b x - pull n b y := by
  ext i
  simp only [pull_apply, PiLp.sub_apply]

@[simp] theorem pullPath_sub (n k : ℕ) (s : Path k) (x y : K (dim (n + k))) :
    pullPath n k s (x - y) = pullPath n k s x - pullPath n k s y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (pullPath n k (Fin.tail s)) (pull_sub (n + k) (s 0) x y)).trans (ih _ _ _)

@[simp] theorem mass_extend (n : ℕ) (x : K (dim n)) :
    mass (weights (n + 1)) (extend n x) = mass (weights n) x := by
  have hw (i : Fin (dim n)) (b : Bool) :
      weights (n + 1) (slotIndex (dim n) (.inl (i, b))) = weights n i / 2 :=
    cell_copy_length n i b
  unfold mass
  rw [← (slotIndex (dim n)).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [extend_copy, extend_fresh, norm_zero, mul_zero, Finset.sum_const_zero, add_zero,
    hw, Fintype.sum_bool]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem mass_error {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (x a : K d) :
    mass w x ≤ mass w a + mass w (x - a) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, PiLp.sub_apply]
  exact mul_le_mul_of_nonneg_left (norm_le_insert' (x i) (a i)) (hw i)

private theorem endpoint_error (n : ℕ) (b : Bool) (x a : K (dim (n + 1))) :
    endpointMass n b a ≤ endpointMass n b x + mass (weights (n + 1)) (x - a) := by
  have hem := mass_error (weights n) (fun i => (cell_length_pos n i).le) (pull n b a) (pull n b x)
  have hs (i : Fin (dim n)) : ‖(pull n b a - pull n b x) i‖ = ‖(pull n b (x - a)) i‖ := by
    simp only [PiLp.sub_apply, pull_apply]
    exact norm_sub_rev _ _
  have he : mass (weights n) (pull n b a - pull n b x) = mass (weights n) (pull n b (x - a)) := by
    simp only [mass, hs]
  rw [he] at hem
  have he' : mass (weights n) (pull n b (x - a)) / 2 ≤ mass (weights (n + 1)) (x - a) := by
    have hm := mean_pull_mass_le n (x - a)
    have hpos (c : Bool) : 0 ≤ mass (weights n) (pull n c (x - a)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (cell_length_pos n i).le (norm_nonneg _)
    cases b <;> linarith only [hm, hpos false, hpos true]
  rw [endpointMass_eq, endpointMass_eq]
  linarith only [hem, he']

/-- Compact reach on good paths and a Markov bound on the discarded paths. -/
theorem exists_large_pair (n k : ℕ) (a b : K (dim n))
    (ha : mass (weights n) a ≤ 1) (hb : mass (weights n) b ≤ 1)
    (hal : 3 / 4 ≤ mass (weights n) a) (hbl : 3 / 4 ≤ mass (weights n) b)
    (x y : K (dim (n + 1 + k)))
    (hx : mass (weights (n + 1 + k)) (x - extendPath (n + 1) (extend n a) k) ≤ 1 / 64)
    (hy : mass (weights (n + 1 + k)) (y - extendPath (n + 1) (extend n b) k) ≤ 1 / 64) :
    ∃ leaf : Path k → MatrixOp (dim (n + 1)),
      (∀ s, leaf s ∈ squareIdeal (PositiveSchedule.stage (n + 1)).op ∧
        Bound (weights (n + 1)) (leaf s) 1) ∧
      PositiveSchedule.margin (n + 1) (PositiveSchedule.stage (n + 1)) / 2 ≤
        (pair (weights (n + 1 + k)) (assemble (n + 1) k leaf x) y).re := by
  classical
  let m := PositiveSchedule.margin (n + 1) (PositiveSchedule.stage (n + 1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..
  let v s := pullPath (n + 1) k s x
  let w s := pullPath (n + 1) k s y
  let ex s := mass (weights (n + 1)) (v s - extend n a)
  let ey s := mass (weights (n + 1)) (w s - extend n b)
  let Good s := ex s ≤ 1 / 8 ∧ ey s ≤ 1 / 8
  have hmx : mean k ex ≤ 1 / 64 := by
    simpa only [ex, v, pullPath_sub, pull_extendPath] using
      (mean_path_mass_le (n + 1) k (x - extendPath (n + 1) (extend n a) k)).trans hx
  have hmy : mean k ey ≤ 1 / 64 := by
    simpa only [ey, w, pullPath_sub, pull_extendPath] using
      (mean_path_mass_le (n + 1) k (y - extendPath (n + 1) (extend n b) k)).trans hy
  let bad s : ℝ := if Good s then 0 else 1
  have hbad (s : Path k) : bad s ≤ 8 * (ex s + ey s) := by
    have hn (u : K (dim (n + 1))) : 0 ≤ mass (weights (n + 1)) u :=
      Finset.sum_nonneg fun i _ => mul_nonneg (cell_length_pos (n + 1) i).le (norm_nonneg _)
    have he : 0 ≤ ex s := hn _
    have hf : 0 ≤ ey s := hn _
    by_cases hs : Good s
    · simp only [bad, ite_eq_left hs]
      linarith
    · simp only [bad, ite_eq_right hs]
      by_cases hx' : ex s ≤ 1 / 8
      · have hy' : ¬ ey s ≤ 1 / 8 := fun hy' => hs ⟨hx', hy'⟩
        linarith [lt_of_not_ge hy']
      · linarith [lt_of_not_ge hx']
  have hmb : mean k bad ≤ 1 / 4 := by
    have h := mean_mono k hbad
    rw [mean_mul, mean_add] at h
    linarith
  have hleaf (s : Path k) : ∃ A ∈ squareIdeal (PositiveSchedule.stage (n + 1)).op,
      Bound (weights (n + 1)) A 1 ∧ m + (-m) * bad s ≤ (pair (weights (n + 1)) (A (v s)) (w s)).re := by
    by_cases hs : Good s
    · have hv := mass_error (weights (n + 1)) (fun i => (cell_length_pos (n + 1) i).le) (v s) (extend n a)
      have hw := mass_error (weights (n + 1)) (fun i => (cell_length_pos (n + 1) i).le) (w s) (extend n b)
      have hva := endpoint_error n false (v s) (extend n a)
      have hwb := endpoint_error n true (w s) (extend n b)
      rw [endpointMass_eq n false (extend n a), pull_extend] at hva
      rw [endpointMass_eq n true (extend n b), pull_extend] at hwb
      change _ ≤ _ + ex s at hva
      change _ ≤ _ + ey s at hwb
      rw [mass_extend] at hv hw
      change _ ≤ _ + ex s at hv
      change _ ≤ _ + ey s at hw
      obtain ⟨A, hA, hB, hpair⟩ := PositiveSchedule.margin_spec n _ (v s) (w s)
        (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.1]) (by linarith [hs.2])
      exact ⟨A, hA, hB, by simpa [bad, hs, m] using hpair⟩
    · refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
      · exact (bound_zero _).mono (fun i => (cell_length_pos (n + 1) i).le) zero_le_one
      · simp [bad, hs, pair]
  choose leaf hI hB hpair using hleaf
  refine ⟨leaf, fun s => ⟨hI s, hB s⟩, ?_⟩
  rw [pair_assemble_re]
  have h := mean_mono k hpair
  rw [mean_add, mean_const, mean_mul] at h
  have hl := mul_le_mul_of_nonpos_left hmb (neg_nonpos.mpr hm.le)
  linarith

end KomorebiLp.PositiveSeparation

/- Module PositiveStepFunctions -/

/-! Cell averages on the actual affine partitions, independent of the exponent. -/

namespace KomorebiLp.PositiveStepFunctions

open MeasureTheory Set Filter PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
open scoped ENNReal BigOperators

instance : IsFiniteMeasure μ := ⟨by simp [μ]⟩

def region (n : ℕ) (i : Fin (dim n)) : Set ℝ :=
  Ico (cell n i).left (cell n i).right

theorem region_measurable (n : ℕ) (i : Fin (dim n)) : MeasurableSet (region n i) :=
  measurableSet_Ico

theorem measure_region (n : ℕ) (i : Fin (dim n)) : μ (region n i) = ENNReal.ofReal (weights n i) := by
  rw [show μ = volume.restrict (Icc 0 1) from rfl, Measure.restrict_apply (region_measurable n i),
    inter_eq_left.mpr (show region n i ⊆ Icc 0 1 from cell_in_unit n i)]
  exact Real.volume_Ico

theorem real_measure_region (n : ℕ) (i : Fin (dim n)) : μ.real (region n i) = weights n i := by
  rw [measureReal_def, measure_region,
    ENNReal.toReal_ofReal (show 0 ≤ weights n i from (cell_length_pos n i).le)]

theorem region_ne_zero (n : ℕ) (i : Fin (dim n)) : μ (region n i) ≠ 0 := by
  rw [measure_region]
  exact (ENNReal.ofReal_pos.mpr (cell_length_pos n i)).ne'

noncomputable def render {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) : Space p :=
  StepSpace.step (region n) (region_measurable n) (fun i => measure_ne_top μ (region n i)) (fun i => x i)

theorem render_coe {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) :
    render (p := p) n x =ᵐ[μ] fun t => ∑ i, (region n i).indicator (fun _ => x i) t :=
  StepSpace.coe_step _ _ _ _

theorem render_on {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) (i : Fin (dim n)) :
    ∀ᵐ t ∂μ.restrict (region n i), render (p := p) n x t = x i := by
  filter_upwards [ae_restrict_of_ae (render_coe (p := p) n x),
    ae_restrict_mem (region_measurable n i)] with t ht hti
  rw [ht, Finset.sum_eq_single i]
  · exact indicator_of_mem hti _
  · intro j _ hj
    exact indicator_of_notMem (fun htj => (cell_real_disjoint n hj).le_bot ⟨htj, hti⟩) _
  · simp

noncomputable def values (n : ℕ) (f : ℝ → ℂ) : K (dim n) :=
  WithLp.toLp 2 fun i => (∫ t in region n i, f t ∂μ) / (weights n i : ℂ)

@[simp] theorem values_apply (n : ℕ) (f : ℝ → ℂ) (i : Fin (dim n)) :
    values n f i = (∫ t in region n i, f t ∂μ) / (weights n i : ℂ) := rfl

theorem values_congr (n : ℕ) {f g : ℝ → ℂ} (hfg : f =ᵐ[μ] g) : values n f = values n g := by
  apply PiLp.ext
  intro i
  simp only [values_apply, integral_congr_ae (ae_restrict_of_ae hfg)]

theorem values_render {p : ℝ≥0∞} (n : ℕ) (x : K (dim n)) : values n (render (p := p) n x) = x := by
  apply PiLp.ext
  intro i
  have hw : (weights n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cell_length_pos n i).ne'
  simp only [values_apply, integral_congr_ae (render_on (p := p) n x i), integral_const,
    measureReal_restrict_apply_univ, real_measure_region, Complex.real_smul]
  field_simp

noncomputable def average {p : ℝ≥0∞} (n : ℕ) (f : Space p) : Space p := render n (values n f)

private theorem values_condExp_bot (n : ℕ) (f : ℝ → ℂ) (i : Fin (dim n)) :
    (μ.restrict (region n i))[f | ⊥] =ᵐ[μ.restrict (region n i)] fun _ => values n f i := by
  refine (condExp_bot_ae_eq f).trans (Eventually.of_forall fun _ => ?_)
  simp only [values_apply, measureReal_restrict_apply_univ, real_measure_region,
    Complex.real_smul, Complex.ofReal_inv]
  rw [div_eq_mul_inv, mul_comm]

/-- Jensen on one cell bounds the constant average in the restricted norm. -/
theorem eLpNorm_const_values_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f : Space p)
    (i : Fin (dim n)) : eLpNorm (fun _ => values n f i) p (μ.restrict (region n i)) ≤
      eLpNorm f p (μ.restrict (region n i)) := by
  have hmem := (Lp.memLp f).restrict (s := region n i)
  have hce := hmem.condExp (m := ⊥) Fact.out
  calc
    _ = eLpNorm ((μ.restrict (region n i))[f | ⊥]) p (μ.restrict (region n i)) :=
      eLpNorm_congr_ae (values_condExp_bot n f i).symm
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hce.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      apply ENNReal.ofReal_le_ofReal
      simpa only [toReal_eLpNorm] using hmem.lpNorm_condExp_le_lpNorm (m := ⊥) Fact.out

/-- The zero-extended cell average is a contraction on the entire scale. -/
theorem average_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (f : Space p) :
    ‖average n f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
  by_cases hp : p = ∞
  · subst p
    have hval (i : Fin (dim n)) : ‖values n f i‖ₑ ≤ eLpNorm f ∞ μ := by
      have hν : μ.restrict (region n i) ≠ 0 := by
        intro he
        have hm := congrArg (fun m : Measure ℝ => m univ) he
        exact region_ne_zero n i (by simpa [Measure.restrict_apply_univ] using hm)
      have h := (eLpNorm_const_values_le n f i).trans
        (eLpNorm_mono_measure f Measure.restrict_le_self)
      simpa [eLpNorm_const _ ENNReal.top_ne_zero hν] using h
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [render_coe (p := ∞) n (values n f)] with t ht
    rw [show average n f t = _ from ht]
    by_cases ht' : ∃ i, t ∈ region n i
    · obtain ⟨i, hi⟩ := ht'
      rw [Finset.sum_eq_single i]
      · simpa only [indicator_of_mem hi] using hval i
      · intro j _ hj
        exact indicator_of_notMem (fun h => (cell_real_disjoint n hj).le_bot ⟨h, hi⟩) _
      · simp
    · push Not at ht'
      simp [ht']
  · have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (Lp.aestronglyMeasurable f)]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    change ∫⁻ t, ‖render (p := p) n (values n f) t‖ₑ ^ p.toReal ∂μ ≤ _
    calc
      _ = ∑ i, ‖values n f i‖ₑ ^ p.toReal * μ (region n i) :=
        StepSpace.lintegral_rpow_enorm_step (p := p) (region n) (region_measurable n)
          (fun i => measure_ne_top μ (region n i)) (cell_real_disjoint n) _ hr
      _ ≤ ∑ i, ∫⁻ t in region n i, ‖f t‖ₑ ^ p.toReal ∂μ := by
        apply Finset.sum_le_sum
        intro i _
        have h := eLpNorm_const_values_le n f i
        have hf : MemLp (⇑f) p (μ.restrict (region n i)) := (Lp.memLp f).restrict (s := region n i)
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp aestronglyMeasurable_const,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf.aestronglyMeasurable] at h
        have h' := ENNReal.rpow_le_rpow h hr.le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
          lintegral_const, Measure.restrict_apply_univ] using h'
      _ = ∫⁻ t in ⋃ i, region n i, ‖f t‖ₑ ^ p.toReal ∂μ := by
        rw [lintegral_iUnion (region_measurable n) (cell_real_disjoint n), tsum_fintype]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end KomorebiLp.PositiveStepFunctions

/- Module PositiveProjection -/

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

/- Module PositiveWeakLimit -/

/-! The concrete stage preadjoints, and weak-* continuity of the bounded endpoint. -/

namespace KomorebiLp.PositiveWeakLimit

open MeasureTheory Set Filter PositiveCompanion WeightedSuccessor PositiveMatrixTower
  PositiveLebesgueTower PositivePreadjoint
open scoped ENNReal Topology ComplexOrder

noncomputable def preStage (n : ℕ) : Space 1 →L[ℂ] Space 1 :=
  realize n (transpose (weights n) (normStages n).op)
    (bound_transpose (cell_length_pos n) (normStages n).bound_one)

noncomputable abbrev B : Space ∞ →L[ℂ] Space 1 →L[ℂ] ℂ :=
  WeakEndpoint.integralPairing μ ∞ 1

private theorem integral_eq_on_cells (n : ℕ) (F : ℝ → ℂ)
    (hzero : ∀ x ∉ (⋃ i, Ico (cell n i).left (cell n i).right), F x = 0) :
    (∫ x, F x ∂μ) = ∫ x in ⋃ i, Ico (cell n i).left (cell n i).right, F x := by
  let V := ⋃ i, Ico (cell n i).left (cell n i).right
  have hm : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hsub : V ⊆ Icc (0 : ℝ) 1 := iUnion_subset (cell_in_unit n)
  have hF : V.indicator F = F := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hzero x hx]
  change (∫ x, F x ∂μ) = ∫ x in V, F x
  conv_lhs => rw [← hF, integral_indicator hm, Measure.restrict_restrict_of_subset hsub]

theorem matrix_pair {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (n : ℕ) (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (f : Space p) (g : Space q) :
    WeakEndpoint.integralPairing μ p q (realize n A hA f) g =
      WeakEndpoint.integralPairing μ p q f
        (realize n (transpose (weights n) A) (bound_transpose (cell_length_pos n) hA) g) := by
  let A' := transpose (weights n) A
  have hA' := bound_transpose (cell_length_pos n) hA
  let F : ℝ → ℂ := fun x => cellAction (cell n) (Matrix.of (entry A)) f x * g x
  let G : ℝ → ℂ := fun x => f x * cellAction (cell n) (Matrix.of (entry A')) g x
  have hF := (realize_coe n A hA f).mul (Filter.EventuallyEq.rfl (f := (g : ℝ → ℂ)))
  have hG := (Filter.EventuallyEq.rfl (f := (f : ℝ → ℂ))).mul (realize_coe n A' hA' g)
  have hFI : Integrable F μ :=
    (memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp (realize n A hA f)) (Lp.memLp g))).congr hF
  have hGI : Integrable G μ :=
    (memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp f) (Lp.memLp (realize n A' hA' g)))).congr hG
  have hFzero (x : ℝ) (hx : x ∉ ⋃ i, Ico (cell n i).left (cell n i).right) : F x = 0 := by
    dsimp only [F]
    rw [cellAction_off_cells _ _ _ (fun i hi => hx (mem_iUnion_of_mem i hi)), zero_mul]
  have hGzero (x : ℝ) (hx : x ∉ ⋃ i, Ico (cell n i).left (cell n i).right) : G x = 0 := by
    dsimp only [G]
    rw [cellAction_off_cells _ _ _ (fun i hi => hx (mem_iUnion_of_mem i hi)), mul_zero]
  rw [WeakEndpoint.integralPairing_apply, WeakEndpoint.integralPairing_apply]
  calc
    _ = ∫ x, F x ∂μ := integral_congr_ae hF
    _ = ∫ x in ⋃ i, Ico (cell n i).left (cell n i).right, F x :=
      integral_eq_on_cells n F hFzero
    _ = ∫ x in ⋃ i, Ico (cell n i).left (cell n i).right, G x := by
      apply PositiveAffinePairing.integral_cellAction_adjoint _ (cell_length_pos n)
        (cell_real_disjoint n) A f g
      · intro i
        have h := hFI.integrableOn (s := Ico (cell n i).left (cell n i).right)
        rwa [IntegrableOn, Measure.restrict_restrict_of_subset (cell_in_unit n i)] at h
      · intro i
        have h := hGI.integrableOn (s := Ico (cell n i).left (cell n i).right)
        rwa [IntegrableOn, Measure.restrict_restrict_of_subset (cell_in_unit n i)] at h
    _ = ∫ x, G x ∂μ := (integral_eq_on_cells n G hGzero).symm
    _ = _ := (integral_congr_ae hG).symm

theorem stage_pair (n : ℕ) (f : Space ∞) (g : Space 1) :
    B ((normLimitData ∞).op n f) g = B f (preStage n g) :=
  matrix_pair n _ _ f g

theorem preStage_step (n : ℕ) :
    ‖preStage (n + 1) - preStage n‖ ≤ (normLimitData ∞).delta n := by
  apply realize_matrixStep_le (p := 1) n _ _ _ _ (normLimit_delta_pos n)
  have h := bound_transpose (w := weights (n + 1)) (cell_length_pos (n + 1))
    (normLimit_matrixStep n)
  have he : transpose (weights (n + 1)) (repeated (normStages n)) =
      (show MatrixOp (dim (n + 1)) from
        (standardCopies (dim n)).alpha (transpose (weights n) (normStages n).op)) :=
    transpose_repeat n (normStages n).op
  rw [transpose_sub, he] at h
  exact h

/-- The common norm limit at infinity is weak-* continuous for the concrete integral pairing. -/
theorem endpoint_continuous (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) :
    Continuous (WeakEndpoint.weakAction B T) := by
  let := space_nontrivial ∞
  obtain ⟨T', _, hT', _, _, _, hcont⟩ := (normLimitData ∞).exists_weak_endpoint B
    preStage preStage_step stage_pair
  exact tendsto_nhds_unique hT' hT ▸ hcont

/-- The positive norm-limit family with its actual weak-* continuous endpoint. -/
theorem exists_common_weakly_continuous_limit :
    ∃ T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Space p →L[ℂ] Space p,
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖T p‖ ≤ 1 ∧ spectralRadius ℂ (T p) = 0 ∧
        ∀ f : Space p, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T p f x) ∧
      (∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : Space p) (y : Space q),
        x =ᵐ[μ] y → T p x =ᵐ[μ] T q y) ∧
      Continuous (WeakEndpoint.weakAction B (T ∞)) := by
  obtain ⟨T, hT, hagree⟩ := exists_common_norm_limit
  refine ⟨T, ?_, hagree, endpoint_continuous (T ∞) (hT ∞).1⟩
  intro p _
  exact ⟨(hT p).2.1, (hT p).2.2, fun f hf => norm_limit_nonneg p (T p) (hT p).1 f hf⟩

end KomorebiLp.PositiveWeakLimit

/- Module PositiveStepPairing -/

/-! Exact pairing identities on step functions and their images by affine matrices. -/

namespace KomorebiLp.PositiveStepPairing

open MeasureTheory Set PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
  PositiveStepFunctions PositiveReach WeightedSuccessor PositivePreadjoint
open scoped ENNReal BigOperators

theorem norm_render_one (n : ℕ) (x : K (dim n)) : ‖render (p := 1) n x‖ = mass (weights n) x := by
  have he : ∫⁻ t, ‖render (p := 1) n x t‖ₑ ^ (1 : ℝ) ∂μ = ∑ i, ‖x i‖ₑ ^ (1 : ℝ) * μ (region n i) :=
    StepSpace.lintegral_rpow_enorm_step (p := 1) (region n) (region_measurable n)
      (fun i => measure_ne_top μ (region n i)) (cell_real_disjoint n) _ zero_lt_one
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.rpow_one] at he
  rw [he, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (enorm_ne_top) (measure_ne_top μ _))]
  simp only [mass, ENNReal.toReal_mul, toReal_enorm, ← measureReal_def, real_measure_region]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem realize_render {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (x : K (dim n)) :
    realize (p := p) n A hA (render n x) = render n (A x) := by
  let h : ℝ → ℂ := fun t => ∑ i, (region n i).indicator (fun _ => x i) t
  have hcell (i : Fin (dim n)) {t : ℝ} (ht : t ∈ region n i) : h t = x i := by
    unfold h
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem ht _
    · intro j _ hj
      exact indicator_of_notMem (fun h => (cell_real_disjoint n hj).le_bot ⟨h, ht⟩) _
    · simp
  apply Lp.ext
  refine (realize_coe n A hA _).trans ((cellAction_congr_ae _ (cell_length_pos n)
    (cell_real_disjoint n) _ (cell_in_unit n) (render_coe n x)).trans ?_)
  filter_upwards [render_coe (p := p) n (A x)] with t ht
  rw [ht]
  by_cases hm : ∃ i, t ∈ region n i
  · obtain ⟨i, hi⟩ := hm
    have hy : (∑ j, (region n j).indicator (fun _ => (A x) j) t) = (A x) i := by
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hj
        exact indicator_of_notMem (fun h => (cell_real_disjoint n hj).le_bot ⟨h, hi⟩) _
      · simp
    rw [cellAction_on_cell (cell n) (cell_real_disjoint n) _ _ hi, hy, apply_eq_sum_entry]
    apply Finset.sum_congr rfl
    intro j _
    change Matrix.of (entry A) i j * h ((cell n i).transport (cell n j) t) = _
    rw [hcell j ((cell n i).transport_mem (cell n j) (cell_length_pos n i)
      (cell_length_pos n j) hi)]
    exact mul_comm _ _
  · push Not at hm
    rw [cellAction_off_cells _ _ _ hm]
    simp [hm]

theorem integral_render_mul {p : ℝ≥0∞} (n : ℕ) (x : K (dim n))
    {g : ℝ → ℂ} (hg : Integrable g μ) :
    (∫ t, render (p := p) n x t * g t ∂μ) = pair (weights n) x (values n g) := by
  have he : (fun t => render (p := p) n x t * g t) =ᵐ[μ]
      fun t => ∑ i, (region n i).indicator (fun u => x i * g u) t := by
    filter_upwards [render_coe (p := p) n x] with t ht
    rw [ht, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ∈ region n i <;> simp [indicator, h]
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => (hg.const_mul _).indicator (region_measurable n i))]
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (region_measurable n i), integral_const_mul, values_apply]
  have hw : (weights n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cell_length_pos n i).ne'
  field_simp

theorem pair_project_right {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (n : ℕ) (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (f : Space p) (g : Space q) :
    WeakEndpoint.integralPairing μ p q (realize n A hA f) (average n g) =
      pair (weights n) (A (values n f)) (values n g) := by
  rw [PositiveWeakLimit.matrix_pair n A hA, average, realize_render, WeakEndpoint.integralPairing_apply]
  simp_rw [mul_comm (f _)]
  rw [integral_render_mul n _ ((Lp.memLp f).integrable Fact.out)]
  unfold pair
  calc
    _ = ∑ i, (weights n i : ℂ) * values n f i * (transpose (weights n) A (values n g)) i :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := (weighted_pair_transpose (weights n) (cell_length_pos n) A (values n f) (values n g)).symm

end KomorebiLp.PositiveStepPairing

/- Module PositivePolynomialLimit -/

/-! Passing a square-ideal polynomial on a finite matrix through the affine norm limit. -/

namespace KomorebiLp.PositivePolynomialLimit

open PositiveCompanion PositiveMatrixTower PositiveLebesgueTower WeightedSuccessor
  Polynomial Filter MeasureTheory
open scoped ENNReal Topology

private theorem cellAction_add_matrix {d : ℕ} (c : Fin d → Cell) (A B : Matrix (Fin d) (Fin d) ℂ)
    (f : ℝ → ℂ) : cellAction c (A + B) f = fun x => cellAction c A f x + cellAction c B f x := by
  funext x
  simp only [cellAction, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Set.indicator_add]

theorem realize_square_polynomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (q : ℂ[X]) (f : Space p) :
    (aeval (realize n A hA) (X ^ 2 * q) f : ℝ → ℂ) =ᵐ[μ]
      cellAction (cell n) (Matrix.of (entry (aeval A (X ^ 2 * q)))) f := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [mul_add, map_add]
    let Q : ℂ[X] := X ^ 2 * q
    let R : ℂ[X] := X ^ 2 * r
    have he : Matrix.of (entry (aeval A Q + aeval A R)) =
        Matrix.of (entry (aeval A Q)) + Matrix.of (entry (aeval A R)) := by
      ext i j
      exact entry_add _ _ _ _
    rw [he, cellAction_add_matrix, add_apply]
    exact (Lp.coeFn_add _ _).trans (hq.add hr)
  | monomial k c =>
    simp only [X_pow_mul_monomial, aeval_monomial, ← Algebra.smul_def]
    have he : Matrix.of (entry (c • (A ^ (k + 2)))) = c • Matrix.of (entry (A ^ (k + 2))) := by
      ext i j
      exact entry_smul _ _ _ _
    rw [he, cellAction_smul_matrix, smul_apply]
    refine (Lp.coeFn_smul c _).trans ?_
    filter_upwards [realize_pow_succ_ae n A hA f (k + 1)] with x hx
    exact congrArg (c * ·) hx

theorem realize_polynomial_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (s : Stage n)
    (G : MatrixOp (dim n)) (hG : Bound (weights n) G 1) (q : ℂ[X])
    (hq : aeval s.op (X ^ 2 * q) = G) :
    aeval (realize (p := p) n s.op s.bound_one) (X ^ 2 * q) = realize n G hG := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have h := realize_square_polynomial n s.op s.bound_one q f
  rw [hq] at h
  exact h.trans (realize_coe n G hG f).symm

/-- All exponents share the same coefficient budget and perturbation estimate. -/
theorem exists_polynomial_close {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (n : ℕ) (G : MatrixOp (dim n)) (hG : Bound (weights n) G 1)
    (hi : G ∈ squareIdeal (normStages n).op) :
    ∃ q : ℂ[X], ‖aeval T (X ^ 2 * q) - realize n G hG‖ ≤ PositiveSchedule.gamma n := by
  let := space_nontrivial p
  let D := normLimitData p
  obtain ⟨U, hU, _, _, htail⟩ := D.exists_limit
  have he : U = T := tendsto_nhds_unique hU hT
  subst U
  obtain ⟨q, hq, hc⟩ := PositiveSchedule.coeffBudget_spec (normStages n) G hi hG
  refine ⟨q, ?_⟩
  rw [← realize_polynomial_eq n (normStages n) G hG q hq]
  have h := Limit.norm_aeval_sub_le T (D.op n) hn (D.contract n) (X ^ 2 * q)
  apply h.trans
  change Assembler.coeffCost (X ^ 2 * q) * ‖T - D.op n‖ ≤ _
  exact (mul_le_mul hc (htail n) (norm_nonneg _) (by
    have := PositiveSchedule.coeffBudget_ge_one (normStages n)
    linarith)).trans (PositiveSchedule.polynomial_budget n)

end KomorebiLp.PositivePolynomialLimit

/- Module PositiveRealLimit -/

/-! Restrict the concrete complex positive stages and their limit to the real spaces. -/

namespace KomorebiLp.PositiveRealLimit

open MeasureTheory Filter Polynomial PositiveCompanion PositiveLebesgueTower
open scoped ENNReal Topology ComplexOrder

noncomputable abbrev RealSpace (p : ℝ≥0∞) := Lp ℝ p μ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def embed : RealSpace p →L[ℝ] Space p := Complex.ofRealCLM.compLpL p μ

noncomputable def realPart : Space p →L[ℝ] RealSpace p := Complex.reCLM.compLpL p μ

theorem embed_ae (x : RealSpace p) : embed x =ᵐ[μ] fun t => (x t : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL x

theorem realPart_ae (x : Space p) : realPart x =ᵐ[μ] fun t => (x t).re :=
  Complex.reCLM.coeFn_compLpL x

@[simp] theorem realPart_embed (x : RealSpace p) : realPart (embed x) = x := by
  apply Lp.ext
  filter_upwards [realPart_ae (embed x), embed_ae x] with t h₁ h₂
  rw [h₁, h₂, Complex.ofReal_re]

theorem norm_embed_le : ‖embed (p := p)‖ ≤ 1 := by
  exact (Complex.ofRealCLM.norm_compLpL_le (p := p) (μ := μ)).trans_eq Complex.ofRealCLM_norm

theorem norm_realPart_le : ‖realPart (p := p)‖ ≤ 1 := by
  exact (Complex.reCLM.norm_compLpL_le (p := p) (μ := μ)).trans_eq Complex.reCLM_norm

noncomputable def restrict (T : Space p →L[ℂ] Space p) : RealSpace p →L[ℝ] RealSpace p :=
  realPart.comp ((T.restrictScalars ℝ).comp embed)

theorem restrict_apply (T : Space p →L[ℂ] Space p) (x : RealSpace p) :
    restrict T x = realPart (T (embed x)) := rfl

theorem norm_restrict_le (T : Space p →L[ℂ] Space p) : ‖restrict T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  rw [restrict_apply]
  have h₁ := realPart.le_opNorm (T (embed x))
  have h₂ := T.le_opNorm (embed x)
  have h₃ := embed.le_opNorm x
  calc
    _ ≤ ‖T (embed x)‖ := h₁.trans (by
      simpa using mul_le_mul_of_nonneg_right (norm_realPart_le (p := p)) (norm_nonneg (T (embed x))))
    _ ≤ ‖T‖ * ‖embed x‖ := h₂
    _ ≤ ‖T‖ * ‖x‖ := mul_le_mul_of_nonneg_left (h₃.trans (by
      simpa using mul_le_mul_of_nonneg_right (norm_embed_le (p := p)) (norm_nonneg x))) (norm_nonneg T)

theorem embed_realPart_of_real {x : Space p} (hx : ∀ᵐ t ∂μ, (x t).im = 0) :
    embed (realPart x) = x := by
  apply Lp.ext
  filter_upwards [embed_ae (realPart x), realPart_ae x, hx] with t h₁ h₂ h₃
  rw [h₁, h₂]
  exact Complex.ext rfl (by simpa using h₃.symm)

theorem real_stage (n : ℕ) (x : RealSpace p) :
    embed (restrict ((normLimitData p).op n) x) = (normLimitData p).op n (embed x) := by
  apply embed_realPart_of_real
  let s := normStages n
  have h := realize_coe (p := p) n s.op s.bound_one (embed x)
  have hreal := cellAction_congr_ae (cell n) (cell_length_pos n) (cell_real_disjoint n)
    (Matrix.of (entry s.op)) (cell_in_unit n) (embed_ae x)
  filter_upwards [h.trans hreal] with t ht
  change (realize (p := p) n s.op s.bound_one (embed x) t).im = 0
  rw [ht]
  unfold cellAction
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : t ∈ Set.Ico (cell n i).left (cell n i).right
  · rw [Set.indicator_of_mem hi, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hij := (Complex.nonneg_iff.mp (s.triangular.nonnegative i j)).2.symm
    simp [Complex.mul_im, hij]
  · rw [Set.indicator_of_notMem hi, Complex.zero_im]

theorem real_limit (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (x : RealSpace p) :
    embed (restrict T x) = T (embed x) := by
  have h := (ContinuousLinearMap.apply ℂ (Space p) (embed x)).continuous.continuousAt.tendsto.comp hT
  have h' := (embed.continuous.comp realPart.continuous).continuousAt.tendsto.comp h
  exact tendsto_nhds_unique (h'.congr (real_stage (p := p) · x)) h

theorem pow_intertwine (T : Space p →L[ℂ] Space p)
    (h : ∀ x, embed (restrict T x) = T (embed x)) (k : ℕ) (x : RealSpace p) :
    embed ((restrict T ^ k) x) = (T ^ k) (embed x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

theorem restrict_pow (T : Space p →L[ℂ] Space p)
    (h : ∀ x, embed (restrict T x) = T (embed x)) (k : ℕ) :
    restrict (T ^ k) = restrict T ^ k := by
  ext x
  rw [restrict_apply, ← pow_intertwine T h, realPart_embed]

theorem restrict_nonneg (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (x : RealSpace p)
    (hx : ∀ᵐ t ∂μ, 0 ≤ x t) : ∀ᵐ t ∂μ, 0 ≤ restrict T x t := by
  have hx' : ∀ᵐ t ∂μ, 0 ≤ embed x t := by
    filter_upwards [embed_ae x, hx] with t ht hpos
    rw [ht]
    simpa using hpos
  filter_upwards [realPart_ae (T (embed x)), norm_limit_nonneg p T hT (embed x) hx'] with t h₁ h₂
  change 0 ≤ realPart (T (embed x)) t
  rw [h₁]
  exact (Complex.nonneg_iff.mp h₂).1

theorem restrict_spectralRadius (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) : spectralRadius ℝ (restrict T) = 0 := by
  let := space_nontrivial p
  let : Nontrivial (RealSpace p) := by
    have hμ : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
    have hf : μ Set.univ ≠ ∞ := by simp [hμ]
    let f : RealSpace p := indicatorConstLp p MeasurableSet.univ hf (1 : ℝ)
    have hn : ‖f‖ = 1 := by
      have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
      have hpos : μ Set.univ ≠ 0 := by simp [hμ]
      change ‖indicatorConstLp p MeasurableSet.univ hf (1 : ℝ)‖ = 1
      rw [norm_indicatorConstLp' hp hpos]
      simp [measureReal_def, hμ]
    exact ⟨⟨f, 0, fun he => by simp [he] at hn⟩⟩
  obtain ⟨U, hU, hn, _, htail⟩ := (normLimitData p).exists_limit
  have h := tendsto_nhds_unique hU hT
  subst U
  let D := normLimitData p
  have hf := Decay.fastDecay_of_stages T D.op D.size D.root hn D.contract D.size_pos
    D.root_nonneg D.nilpotent
    (fun n => (mul_le_mul_of_nonneg_left (htail n) (by positivity)).trans (D.power_budget n)) D.root_zero
  apply Decay.spectralRadius_eq_zero
  intro r hr
  obtain ⟨k, hk, hpow⟩ := hf r hr
  refine ⟨k, hk, ?_⟩
  rw [← restrict_pow T (real_limit T hT)]
  exact (norm_restrict_le _).trans hpow

private theorem realPart_smul_embed (c : ℂ) (x : RealSpace p) :
    realPart (c • embed x) = c.re • x := by
  apply Lp.ext
  filter_upwards [realPart_ae (c • embed x), Lp.coeFn_smul c (embed x), embed_ae x,
    Lp.coeFn_smul c.re x] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄]
  simp [h₃, Complex.mul_re]

theorem polynomial_shadow (T : Space p →L[ℂ] Space p)
    (h : ∀ x, embed (restrict T x) = T (embed x)) (q : ℂ[X]) (x : RealSpace p) :
    ∃ r : ℝ[X], aeval (restrict T) r x = realPart (aeval T q (embed x)) := by
  induction q using Polynomial.induction_on' with
  | add q u hq hu =>
    obtain ⟨r, hr⟩ := hq
    obtain ⟨s, hs⟩ := hu
    exact ⟨r + s, by simp only [map_add, add_apply, hr, hs]⟩
  | monomial k c =>
    refine ⟨monomial k c.re, ?_⟩
    simp only [aeval_monomial, ← Algebra.smul_def, smul_apply]
    rw [← pow_intertwine T h, realPart_smul_embed]

end KomorebiLp.PositiveRealLimit

/- Module PositiveOrbit -/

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

/- Module FiniteLpFunctional -/

/-! A finite-(p) functional has an integrable density on the bounded step functions.
The norm estimates on the functional can be retained without identifying the entire dual space. -/

namespace KomorebiLp.FiniteLpFunctional

open MeasureTheory Set Filter PositiveLebesgueTower PositiveStepFunctions
open scoped ENNReal Topology Function symmDiff

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def ind (s : Set ℝ) (hs : MeasurableSet s) : Space p :=
  indicatorConstLp p hs (measure_ne_top μ s) 1

omit [Fact (1 ≤ p)] in
private theorem ind_finset_union (f : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    ind (p := p) (⋃ i ∈ s, f i) (s.measurableSet_biUnion fun i _ => hm i) =
      ∑ i ∈ s, ind (p := p) (f i) (hm i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | insert i s hi ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hij : Disjoint (f i) (⋃ j ∈ s, f j) := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
      exact hd fun h => hi (h ▸ hj)
    rw [← ih]
    exact indicatorConstLp_disjoint_union (hm i) (s.measurableSet_biUnion fun j _ => hm j)
      _ _ hij 1

private theorem hasSum_ind (hp : p ≠ ∞) (f : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i => ind (p := p) (f i) (hm i)) (ind (⋃ i, f i) (MeasurableSet.iUnion hm)) := by
  let U (s : Finset ℕ) := ⋃ i ∈ s, f i
  let V := ⋃ i, f i
  have hU (s : Finset ℕ) : MeasurableSet (U s) := s.measurableSet_biUnion fun i _ => hm i
  have hUV (s : Finset ℕ) : U s ⊆ V := iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion f i
  have hmono : Monotone U := fun _ _ hs => iUnion_mono fun _ => iUnion_mono' fun h => ⟨hs h, le_rfl⟩
  have hV : (⋃ s, U s) = V := by
    refine (iUnion_subset hUV).antisymm ?_
    apply iUnion_subset
    intro i x hx
    exact mem_iUnion_of_mem {i} (mem_iUnion_of_mem i (mem_iUnion_of_mem (Finset.mem_singleton_self i) hx))
  have ht : Tendsto (fun s => μ (U s)) atTop (𝓝 (μ V)) := by
    change Tendsto ((⇑μ) ∘ U) atTop (𝓝 (μ V))
    rw [← hV]
    exact tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hdiff : Tendsto (fun s => μ (U s ∆ V)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s => μ V - μ (U s)) atTop (𝓝 0) :=
      (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top μ V) (fun s => measure_mono (hUV s))).mpr ht
    apply hsub.congr
    intro s
    rw [symmDiff_of_le (hUV s), measure_sdiff (hUV s) (hU s).nullMeasurableSet (measure_ne_top μ _)]
  have hv := tendsto_indicatorConstLp_set (p := p) (hs := MeasurableSet.iUnion hm)
    (hμs := measure_ne_top μ V) (ht := hU) (hμt := fun s => measure_ne_top μ (U s))
    (c := (1 : ℂ)) hp hdiff
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ind (p := p) (f i) (hm i)) atTop _
  exact hv.congr (fun s => ind_finset_union f hm hd s)

private noncomputable def dualMeasure (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ) : ComplexMeasure ℝ := by
  classical
  refine ⟨fun s => if hs : MeasurableSet s then φ (ind s hs) else 0, ?_, ?_, ?_⟩
  · simp [ind, MeasurableSet.empty]
  · intro s hs
    simp [hs]
  · intro f hm hd
    simpa only [dite_eq_left (hm _), dite_eq_left (MeasurableSet.iUnion hm)] using
      φ.hasSum (hasSum_ind hp f hm hd)

private theorem dualMeasure_measurable (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ)
    (s : Set ℝ) (hs : MeasurableSet s) : dualMeasure hp φ s = φ (ind s hs) := by
  classical
  simp [dualMeasure, hs]

private theorem dualMeasure_ac (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ) :
    dualMeasure hp φ ≪ᵥ μ.toENNRealVectorMeasure := by
  intro s hs
  by_cases hms : MeasurableSet s
  · have hnull : μ s = 0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable hms] using hs
    have hz : ind (p := p) s hms = 0 := by
      apply Lp.ext
      have h := ae_iff.mpr (show μ {x | ¬ x ∉ s} = 0 by simpa using hnull)
      filter_upwards [indicatorConstLp_coeFn (p := p) (c := (1 : ℂ)) (hs := hms)
        (hμs := measure_ne_top μ s), Lp.coeFn_zero ℂ p μ, h] with x hx hy hx'
      rw [ind, hx, hy, indicator_of_notMem hx']
      rfl
    rw [dualMeasure_measurable hp φ s hms, hz, map_zero]
  · exact (dualMeasure hp φ).not_measurable hms

/-- On every finite cell, a continuous functional is the integral against an (L^1) density. -/
theorem exists_density_on_indicators (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ) :
    ∃ g : Space 1, ∀ s (hs : MeasurableSet s), φ (ind s hs) = ∫ t in s, g t ∂μ := by
  let ν := dualMeasure hp φ
  let g := ν.rnDeriv μ
  have hg := ν.integrable_rnDeriv μ
  have hac := (ComplexMeasure.absolutelyContinuous_ennreal_iff ν μ.toENNRealVectorMeasure).mp
    (dualMeasure_ac hp φ)
  let x := (memLp_one_iff_integrable.mpr hg).toLp g
  refine ⟨x, fun s hs => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg))),
    ← dualMeasure_measurable hp φ s hs]
  change ν s = ∫ t in s, g t ∂μ
  apply Complex.ext
  · have h := congrArg (fun v : SignedMeasure ℝ => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq ν.re μ hac.1)
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
    rw [← RCLike.re_eq_complex_re, ← integral_re hg.integrableOn]
    exact h.symm
  · have h := congrArg (fun v : SignedMeasure ℝ => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq ν.im μ hac.2)
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
    rw [← RCLike.im_eq_complex_im, ← integral_im hg.integrableOn]
    exact h.symm

open PositiveCompanion PositiveMatrixTower PositiveReach in
theorem density_on_render (φ : Space p →L[ℂ] ℂ) (g : Space 1)
    (hg : ∀ s (hs : MeasurableSet s), φ (ind s hs) = ∫ t in s, g t ∂μ)
    (n : ℕ) (x : K (dim n)) : φ (render n x) = pair (weights n) x (values n g) := by
  unfold render StepSpace.step pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : indicatorConstLp p (region_measurable n i) (measure_ne_top μ (region n i)) (x i) =
      x i • ind (p := p) (region n i) (region_measurable n i) := by
    simpa only [ind, mul_one] using
      (StepSpace.smul_indicatorConstLp (p := p) (region_measurable n i)
        (measure_ne_top μ (region n i)) (x i) 1).symm
  rw [he, map_smul]
  change x i * φ (ind (region n i) (region_measurable n i)) = _
  rw [hg, values_apply]
  have hw : (weights n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cell_length_pos n i).ne'
  field_simp

end KomorebiLp.FiniteLpFunctional

/- Module PositiveFiniteOrbit -/

/-! Norm-dense polynomial orbits for the positive family at finite exponents. -/

namespace KomorebiLp.PositiveFiniteOrbit

open MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower PositiveLebesgueTower
  PositiveStepFunctions PositiveProjection PositiveStepPairing PositiveReach PositiveOrbit
  FiniteLpFunctional
open scoped ENNReal Topology

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem separates_normalized (hp : p ≠ ∞) (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space p) (φ : Space p →L[ℂ] ℂ) (g : Space 1)
    (hf : ‖oneView f‖ = 1) (hg : ‖g‖ = 1)
    (hφg : ∀ n (x : K (dim n)), φ (render n x) = pair (weights n) x (values n g)) :
    ∃ r : ℂ[X], 0 < (φ (aeval T r f)).re := by
  let H := 2 * (1 + ‖φ‖ * ‖f‖)
  have hH : 0 < H := by dsimp [H]; positivity
  have hrate : Tendsto (fun n => H * PositiveSchedule.rate (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := H)).mul
      (rate_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlarge : ∀ᶠ n in atTop, ‖oneView f - average n (oneView f)‖ < 1 / 64 ∧
      ‖g - average n g‖ < 1 / 64 ∧ H * PositiveSchedule.rate (n + 1) < 1 := by
    exact ((eventually_small_error (oneView f)).eventually_lt_const (by norm_num)).and
      (((eventually_small_error g).eventually_lt_const (by norm_num)).and
        (hrate.eventually_lt_const (by norm_num)))
  obtain ⟨n, hfn, hgn, hr⟩ := hlarge.exists
  let m := PositiveSchedule.margin (n + 1) (normStages (n + 1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..
  have hclose (k : ℕ) : ∃ (A : Space p →L[ℂ] Space p) (r : ℂ[X]), ‖A‖ ≤ 1 ∧
      m / 2 ≤ (φ (A (average (n + 1 + k) f))).re ∧ ‖aeval T r - A‖ ≤ m / 2 / H := by
    obtain ⟨C, hC, hsep, hsplit⟩ := exists_stage_separator n k (oneView f) g hf hg hfn.le hgn.le
    obtain ⟨r, hr'⟩ := eventually_approximating_polynomial T hT hn n k C hC hsplit
    refine ⟨realize (n + 1 + k) C hC, r, realize_norm _ _ _, ?_, ?_⟩
    · rw [average, realize_render, hφg, ← values_congr (n + 1 + k) (oneView_ae f)]
      exact hsep
    · have he : PositiveSchedule.rate (n + 1) / 2 * m ≤ m / 2 / H := by
        apply (le_div_iff₀ hH).2
        have hh := mul_le_mul_of_nonneg_right hr.le hm.le
        linarith only [hh, show PositiveSchedule.rate (n + 1) / 2 * m * H =
          H * PositiveSchedule.rate (n + 1) * m / 2 by ring]
      exact hr'.trans he
  choose A r hA hpairs herr using hclose
  have havg : Tendsto (fun k => average (n + 1 + k) f) atTop (𝓝 f) := by
    have h := (average_tendsto hp f).comp (tendsto_add_atTop_nat (n + 1))
    change Tendsto (fun k => average (k + (n + 1)) f) atTop (𝓝 f) at h
    simpa only [Nat.add_comm (n + 1)] using h
  let W : Limit.Witness T f φ :=
    ⟨fun k => average (n + 1 + k) f, A, r, m / 2, by positivity, havg, hA, hpairs, herr⟩
  exact W.exists_positive

theorem finite_separates (hp : p ≠ ∞) (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (f : Space p) (φ : Space p →L[ℂ] ℂ) (hf : f ≠ 0) (hφ : φ ≠ 0) :
    ∃ r : ℂ[X], 0 < (φ (aeval T r f)).re := by
  obtain ⟨g, hg⟩ := exists_density_on_indicators hp φ
  have hg₀ : g ≠ 0 := by
    intro hz
    apply hφ
    ext y
    change φ y = 0
    have hc : IsClosed {z | φ z = 0} := isClosed_eq φ.continuous continuous_const
    have hs : (⋃ n, Set.range (render (p := p) n)) ⊆ {z | φ z = 0} := by
      intro z hz'
      obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.mp hz'
      change φ (render n x) = 0
      rw [density_on_render φ g hg, hz]
      have he : values n (⇑(0 : Space 1)) = 0 := by
        apply PiLp.ext
        intro i
        rw [values_apply, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℂ 1 μ))]
        simp
      rw [he]
      simp [pair]
    exact closure_minimal hs hc (render_dense hp y)
  let a := ‖oneView f‖⁻¹
  let b := ‖g‖⁻¹
  have hf₀ := norm_pos_iff.mpr (oneView_ne_zero hf)
  have hg₁ := norm_pos_iff.mpr hg₀
  have ha : 0 < a := inv_pos.mpr hf₀
  have hb : 0 < b := inv_pos.mpr hg₁
  have hfn : ‖oneView ((a : ℂ) • f)‖ = 1 := by
    rw [oneView_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact inv_mul_cancel₀ hf₀.ne'
  have hgn : ‖(b : ℂ) • g‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact inv_mul_cancel₀ hg₁.ne'
  have hnormPair : ∀ s (hs : MeasurableSet s), ((b : ℂ) • φ) (ind s hs) =
      ∫ t in s, ((b : ℂ) • g) t ∂μ := by
    intro s hs
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul (b : ℂ) g)), smul_apply, hg]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  obtain ⟨r, hr⟩ := separates_normalized hp T hT hn ((a : ℂ) • f) ((b : ℂ) • φ)
    ((b : ℂ) • g) hfn hgn (density_on_render _ _ hnormPair)
  refine ⟨r, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hr ha.le) hb.le

theorem noInvariant (hp : p ≠ ∞) (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1) : Limit.NoInvariant T :=
  Limit.noInvariant_of_separates T (finite_separates hp T hT hn)

end KomorebiLp.PositiveFiniteOrbit

/- Module PositiveTheorem -/

/-! The simultaneous positive theorem, with both scalar fields and both notions of cyclicity. -/

namespace KomorebiLp.PositiveTheorem

open MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveRealLimit PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder

noncomputable abbrev BR : RealSpace ∞ →L[ℝ] RealSpace 1 →L[ℝ] ℝ :=
  WeakEndpoint.integralPairing μ ∞ 1

private theorem embed_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : RealSpace p} (hx : x ≠ 0) : embed x ≠ 0 := by
  intro h
  apply hx
  have he := congrArg (PositiveRealLimit.realPart (p := p)) h
  simpa only [realPart_embed, map_zero] using he

private theorem pair_re_left (x : Space ∞) (g : RealSpace 1) :
    BR (realPart x) g = (B x (embed g)).re := by
  have hf : Integrable (fun t => x t * embed g t) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp x) (Lp.memLp (embed g)))
  unfold BR B
  rw [WeakEndpoint.integralPairing_apply, WeakEndpoint.integralPairing_apply,
    ← RCLike.re_eq_complex_re, ← integral_re hf]
  apply integral_congr_ae
  filter_upwards [realPart_ae x, embed_ae g] with t hx hg
  rw [hx, hg]
  simp

private theorem pair_re_right (x : RealSpace ∞) (g : Space 1) :
    BR x (realPart g) = (B (embed x) g).re := by
  have hf : Integrable (fun t => embed x t * g t) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp (embed x)) (Lp.memLp g))
  unfold BR B
  rw [WeakEndpoint.integralPairing_apply, WeakEndpoint.integralPairing_apply,
    ← RCLike.re_eq_complex_re, ← integral_re hf]
  apply integral_congr_ae
  filter_upwards [embed_ae x, realPart_ae g] with t hx hg
  rw [hx, hg]
  simp

private theorem real_endpoint (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) :
    Continuous (WeakEndpoint.weakAction BR (restrict T)) := by
  let := space_nontrivial ∞
  obtain ⟨U, S, hU, _, _, hpair, _⟩ := (normLimitData ∞).exists_weak_endpoint B preStage preStage_step stage_pair
  have he := tendsto_nhds_unique hU hT
  subst U
  apply WeakEndpoint.continuous_of_preadjoint BR (restrict T) (restrict S)
  intro x g
  rw [restrict_apply T, pair_re_left, hpair, restrict_apply S, pair_re_right]

private theorem real_endpoint_dense (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (x : RealSpace ∞) (hx : x ≠ 0) :
    Dense (Set.range (WeakEndpoint.weakOrbit BR (restrict T) x)) := by
  apply WeakEndpoint.dense_orbit_of_separates BR (restrict T) x
  intro g hg
  obtain ⟨q, hq⟩ := PositiveOrbit.endpoint_polynomial_positive T hT hn (embed x) (embed_ne_zero hx)
    (embed g) (embed_ne_zero hg)
  obtain ⟨r, hr⟩ := polynomial_shadow T (real_limit T hT) q x
  refine ⟨r, ?_⟩
  change 0 < BR (aeval (restrict T) r x) g
  rwa [hr, pair_re_left]

private theorem real_finite_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : Space p →L[ℂ] Space p) (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (x : RealSpace p) (hx : x ≠ 0) : DenseRange (Limit.orbitMap (restrict T) x) := by
  have hd := Limit.dense_orbit_of_noInvariant T (PositiveFiniteOrbit.noInvariant hp T hT hn)
    (embed x) (embed_ne_zero hx)
  have hs : Function.Surjective (realPart (p := p)) := fun y => ⟨embed y, realPart_embed y⟩
  apply (hs.denseRange.comp hd realPart.continuous).mono
  rintro _ ⟨q, rfl⟩
  exact polynomial_shadow T (real_limit T hT) q x

/-- A single real positive contraction and its complexification, consistently realized on
all the Lebesgue spaces. Cyclicity is for the norm at finite exponents and for the integral
weak-* pairing at the bounded endpoint. -/
structure Conclusion where
  complex : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Space p →L[ℂ] Space p
  real : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → RealSpace p →L[ℝ] RealSpace p
  complex_norm : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖complex p‖ ≤ 1
  real_norm : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖real p‖ ≤ 1
  complex_spectrum : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], spectralRadius ℂ (complex p) = 0
  real_spectrum : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], spectralRadius ℝ (real p) = 0
  complex_nonneg : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Space p),
    (∀ᵐ t ∂μ, 0 ≤ x t) → ∀ᵐ t ∂μ, 0 ≤ complex p x t
  real_nonneg : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : RealSpace p),
    (∀ᵐ t ∂μ, 0 ≤ x t) → ∀ᵐ t ∂μ, 0 ≤ real p x t
  complex_agrees : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : Space p) (y : Space q),
    x =ᵐ[μ] y → complex p x =ᵐ[μ] complex q y
  real_agrees : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : RealSpace p) (y : RealSpace q),
    x =ᵐ[μ] y → real p x =ᵐ[μ] real q y
  restricts_real : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : RealSpace p), embed (real p x) = complex p (embed x)
  complex_finite : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ (x : Space p),
    x ≠ 0 → DenseRange (Limit.orbitMap (complex p) x)
  real_finite : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ (x : RealSpace p),
    x ≠ 0 → DenseRange (Limit.orbitMap (real p) x)
  complex_weak_continuous : Continuous (WeakEndpoint.weakAction B (complex ∞))
  real_weak_continuous : Continuous (WeakEndpoint.weakAction BR (real ∞))
  complex_weak_dense : ∀ (x : Space ∞), x ≠ 0 → Dense (Set.range (WeakEndpoint.weakOrbit B (complex ∞) x))
  real_weak_dense : ∀ (x : RealSpace ∞), x ≠ 0 → Dense (Set.range (WeakEndpoint.weakOrbit BR (real ∞) x))

theorem positive_simultaneous_lp : Nonempty Conclusion := by
  obtain ⟨T, hT, hC⟩ := exists_common_norm_limit
  refine ⟨{
    complex := T
    real := fun p _ => restrict (T p)
    complex_norm := fun p _ => (hT p).2.1
    real_norm := fun p _ => (norm_restrict_le (T p)).trans (hT p).2.1
    complex_spectrum := fun p _ => (hT p).2.2
    real_spectrum := fun p _ => restrict_spectralRadius (T p) (hT p).1
    complex_nonneg := fun p _ => norm_limit_nonneg p (T p) (hT p).1
    real_nonneg := fun p _ => restrict_nonneg (T p) (hT p).1
    complex_agrees := hC
    real_agrees := ?_
    restricts_real := fun p _ => real_limit (T p) (hT p).1
    complex_finite := fun p _ hp => Limit.dense_orbit_of_noInvariant (T p)
      (PositiveFiniteOrbit.noInvariant hp (T p) (hT p).1 (hT p).2.1)
    real_finite := fun p _ hp => real_finite_dense hp (T p) (hT p).1 (hT p).2.1
    complex_weak_continuous := endpoint_continuous (T ∞) (hT ∞).1
    real_weak_continuous := real_endpoint (T ∞) (hT ∞).1
    complex_weak_dense := PositiveOrbit.endpoint_dense_orbit (T ∞) (hT ∞).1 (hT ∞).2.1
    real_weak_dense := real_endpoint_dense (T ∞) (hT ∞).1 (hT ∞).2.1 }⟩
  intro p q _ _ x y hxy
  have he := (embed_ae x).trans ((hxy.fun_comp fun a : ℝ => (a : ℂ)).trans (embed_ae y).symm)
  have h := hC p q (embed x) (embed y) he
  exact (realPart_ae (T p (embed x))).trans ((h.fun_comp Complex.re).trans (realPart_ae (T q (embed y))).symm)

end KomorebiLp.PositiveTheorem

#print axioms KomorebiLp.PositiveSchedule.rapid_budget
#print axioms KomorebiLp.PositiveTheorem.positive_simultaneous_lp
