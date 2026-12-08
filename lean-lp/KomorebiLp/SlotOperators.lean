import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite ℓᵖ block diagonal operators and repeated copies. -/

namespace KomorebiLp.SlotOperators

open scoped ENNReal BigOperators

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Slots (p : ℝ≥0∞) (ι E : Type*) := PiLp p (fun _ : ι => E)

noncomputable def diag (B : ι → E →L[𝕜] E) : Slots p ι E →L[𝕜] Slots p ι E :=
  (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (B i).comp (PiLp.proj p (fun _ : ι => E) i))

omit [Fintype ι] [Fact (1 ≤ p)] in
@[simp] theorem diag_apply (B : ι → E →L[𝕜] E) (x : Slots p ι E) (i : ι) :
    diag B x i = B i (x i) := rfl

/-- A block shift has no accumulation in its rows if different rows use distinct source slots.
Rows with no source can be included by bounding their zero output in any unused slot. -/
theorem norm_le_of_permuted_rows (hp : p ≠ ⊤) (A : Slots p ι E →L[𝕜] Slots p ι E)
    (σ : Equiv.Perm ι) (C : ℝ) (hC : 0 ≤ C) (hA : ∀ x i, ‖A x i‖ ≤ C * ‖x (σ i)‖) :
    ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  rw [PiLp.norm_eq_sum hr, PiLp.norm_eq_sum hr]
  have hsum : ∑ i, ‖A x i‖ ^ p.toReal ≤ ∑ i, (C * ‖x i‖) ^ p.toReal := by
    have hperm : ∑ i, (C * ‖x (σ i)‖) ^ p.toReal = ∑ i, (C * ‖x i‖) ^ p.toReal :=
      Equiv.sum_comp σ (fun i => (C * ‖x i‖) ^ p.toReal)
    rw [← hperm]
    apply Finset.sum_le_sum
    intro i _
    exact Real.rpow_le_rpow (norm_nonneg _) (hA x i) hr.le
  have hsum₀ : 0 ≤ ∑ i, ‖A x i‖ ^ p.toReal := by positivity
  apply (Real.rpow_le_rpow hsum₀ hsum (by positivity : 0 ≤ 1 / p.toReal)).trans
  simp_rw [Real.mul_rpow hC (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (by positivity), one_div,
    Real.rpow_rpow_inv hC hr.ne']

theorem norm_diag_le (hp : p ≠ ⊤) (B : ι → E →L[𝕜] E)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ i, ‖B i‖ ≤ C) :
    ‖(diag B : Slots p ι E →L[𝕜] Slots p ι E)‖ ≤ C := by
  apply norm_le_of_permuted_rows hp _ (Equiv.refl ι) C hC
  intro x i
  exact (ContinuousLinearMap.le_opNorm _ (x i)).trans
    (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))

/-- Interior diagonal, lower shift, and partial upper shift costs add. -/
theorem norm_gap_three_shifts (hp : p ≠ ⊤)
    (Y Z : Slots p ι E →L[𝕜] Slots p ι E)
    (B : Fin 3 → Slots p ι E →L[𝕜] Slots p ι E) (σ : Fin 3 → Equiv.Perm ι)
    {τ : ℝ} (hτ : 0 ≤ τ) (hY : Y - Z = ∑ j, B j)
    (hB : ∀ j x i, ‖B j x i‖ ≤ τ * ‖x (σ j i)‖) : ‖Y - Z‖ ≤ 3 * τ := by
  rw [hY]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    norm_le_of_permuted_rows hp (B j) (σ j) τ hτ (hB j)).trans ?_)
  simp

/-- Repeating a map on all slots realizes a unital algebra map. -/
noncomputable def replicate : (E →L[𝕜] E) →ₐ[𝕜] (Slots p ι E →L[𝕜] Slots p ι E) where
  toFun A := diag (fun _ : ι => A)
  map_one' := by ext x i; simp [one_apply_eq_self]
  map_zero' := by ext x i; simp
  map_add' A B := by ext x i; simp
  map_mul' A B := by ext x i; simp [mul_apply_eq_comp]
  commutes' c := by ext x i; simp [Algebra.algebraMap_eq_smul_one, one_apply_eq_self]

@[simp] theorem replicate_apply (A : E →L[𝕜] E) (x : Slots p ι E) (i : ι) :
    replicate A x i = A (x i) := rfl

theorem norm_replicate_le (hp : p ≠ ⊤) (A : E →L[𝕜] E) :
    ‖(replicate A : Slots p ι E →L[𝕜] Slots p ι E)‖ ≤ ‖A‖ :=
  norm_diag_le hp (fun _ => A) _ (norm_nonneg _) (fun _ => le_rfl)

theorem norm_replicate_eq [Nonempty ι] (hp : p ≠ ⊤) (A : E →L[𝕜] E) :
    ‖(replicate A : Slots p ι E →L[𝕜] Slots p ι E)‖ = ‖A‖ := by
  classical
  let i : ι := Classical.arbitrary ι
  refine (norm_replicate_le hp A).antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  have hsingle : (replicate A : Slots p ι E →L[𝕜] Slots p ι E) (PiLp.single p i x) =
      PiLp.single p i (A x) := by
    ext j
    by_cases h : j = i <;> simp [h]
  have h := ContinuousLinearMap.le_opNorm (replicate A : Slots p ι E →L[𝕜] Slots p ι E)
    (PiLp.single p i x)
  rwa [hsingle, PiLp.norm_single, PiLp.norm_single] at h

end KomorebiLp.SlotOperators
