import KomorebiLp.DyadicWiring
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Algebraic matrices act on the same coordinates for every exponent. -/

namespace KomorebiLp.CommonMatrix

open Module
open scoped ENNReal BigOperators Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (ι : Type*) :=
  PiLp p (fun _ : ι => 𝕜)

private noncomputable def endEquiv :
    ((ι → 𝕜) →L[𝕜] (ι → 𝕜)) ≃+* ((ι → 𝕜) →ₗ[𝕜] (ι → 𝕜)) where
  toFun := ContinuousLinearMap.toLinearMap
  invFun := LinearMap.toContinuousLinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def action :
    Matrix ι ι 𝕜 ≃+* (Space 𝕜 p ι →L[𝕜] Space 𝕜 p ι) :=
  (Matrix.toLinAlgEquiv').toRingEquiv.trans
    (endEquiv.symm.trans
      (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι => 𝕜)).symm.conjContinuousAlgEquiv.toAlgEquiv.toRingEquiv)

theorem action_apply (A : Matrix ι ι 𝕜) (x : Space 𝕜 p ι) (i : ι) :
    action A x i = ∑ j, A i j * x j := by
  change (Matrix.toLinAlgEquiv' A (WithLp.ofLp x)) i = _
  rw [Matrix.toLinAlgEquiv'_apply]
  rfl

theorem action_single (A : Matrix ι ι 𝕜) (i j : ι) :
    action (p := p) A (PiLp.single p j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

noncomputable def realAction : Matrix ι ι ℝ →+* (Space 𝕜 p ι →L[𝕜] Space 𝕜 p ι) :=
  (action (𝕜 := 𝕜) (p := p)).toRingHom.comp (algebraMap ℝ 𝕜).mapMatrix

theorem realAction_apply (A : Matrix ι ι ℝ) (x : Space 𝕜 p ι) (i : ι) :
    realAction A x i = ∑ j, (A i j : 𝕜) * x j := by
  exact action_apply _ _ _

theorem realAction_eq_action (A : Matrix ι ι ℝ) :
    realAction (𝕜 := ℝ) (p := p) A = action A := by
  change action (p := p) (A.map (algebraMap ℝ ℝ)) = _
  rfl

theorem realAction_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    realAction (𝕜 := 𝕜) (p := p) (c • A) = (c : 𝕜) • realAction A := by
  ext x i
  rw [smul_apply, PiLp.smul_apply, realAction_apply, realAction_apply]
  rw [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((c * A i j : ℝ) : 𝕜) * x j = (c : 𝕜) * ((A i j : 𝕜) * x j)
  push_cast
  ring

theorem norm_entry_le (A : Matrix ι ι 𝕜) (i j : ι) :
    ‖A i j‖ ≤ ‖action (p := p) A‖ := by
  rw [← action_single (p := p) A i j]
  apply (PiLp.norm_apply_le _ _).trans
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    (action (p := p) A).le_opNorm (PiLp.single p j 1)

theorem raw_norm_le_sum (x : Space 𝕜 p ι) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have he : x = ∑ i, PiLp.single p i (x i) := by
    let e := PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι => 𝕜)
    apply e.injective
    rw [map_sum]
    change WithLp.ofLp x = ∑ i, Pi.single i (x i)
    funext i
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  nth_rw 1 [he]
  simpa only [PiLp.norm_single] using norm_sum_le Finset.univ (fun i => PiLp.single p i (x i))

theorem norm_action_le (A : Matrix ι ι 𝕜) :
    ‖action (p := p) A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := action (p := p) A x
  change ‖y‖ ≤ _
  calc
    _ ≤ ∑ i, ‖y i‖ := raw_norm_le_sum y
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [show y i = ∑ j, A i j * x j from action_apply A x i]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = _ := by simp [Finset.sum_mul]

theorem norm_action_compare {q : ℝ≥0∞} [Fact (1 ≤ q)] (A : Matrix ι ι 𝕜) :
    ‖action (p := p) A‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖action (p := q) A‖ := by
  apply (norm_action_le A).trans
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖action (p := q) A‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_entry_le (p := q) A i j
    _ = _ := by simp [pow_two, mul_assoc]

/-- Changing the exponent changes the norm but leaves every coordinate unchanged. -/
noncomputable def recode (q : ℝ≥0∞) [Fact (1 ≤ q)] : Space 𝕜 p ι ≃L[𝕜] Space 𝕜 q ι :=
  (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι => 𝕜)).trans
    (PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι => 𝕜)).symm

omit [Fact (1 ≤ p)] [Fintype ι] [DecidableEq ι] in
@[simp] theorem recode_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : Space 𝕜 p ι) (i : ι) :
    recode q x i = x i := rfl

theorem norm_recode_apply_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : Space 𝕜 p ι) :
    ‖recode q x‖ ≤ (Fintype.card ι : ℝ) * ‖x‖ := by
  apply (raw_norm_le_sum _).trans
  simp only [recode_apply]
  exact (Finset.sum_le_sum fun i _ => PiLp.norm_apply_le x i).trans_eq (by simp)

theorem conjugate_action (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι 𝕜) :
    (recode (p := p) q).conjContinuousAlgEquiv.toAlgEquiv (action (p := p) A) =
      action (p := q) A := by
  ext x i
  change action (p := p) A ((recode (p := p) q).symm x) i = action (p := q) A x i
  rw [action_apply, action_apply]
  rfl

theorem conjugate_realAction (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) :
    (recode (𝕜 := 𝕜) (ι := ι) (p := p) q).conjContinuousAlgEquiv.toAlgEquiv
        (realAction (𝕜 := 𝕜) (p := p) A) = realAction (𝕜 := 𝕜) (p := q) A :=
  conjugate_action q (A.map (algebraMap ℝ 𝕜))

theorem norm_recode_symm_apply_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : Space 𝕜 q ι) :
    ‖(recode (p := p) q).symm x‖ ≤ (Fintype.card ι : ℝ) * ‖x‖ :=
  norm_recode_apply_le p x

theorem norm_realAction_le (A : Matrix ι ι ℝ) :
    ‖realAction (𝕜 := 𝕜) (p := p) A‖ ≤ ∑ i, ∑ j, |A i j| := by
  change ‖action (p := p) (A.map (algebraMap ℝ 𝕜))‖ ≤ _
  simpa only [Matrix.map_apply, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal] using
    (norm_action_le (p := p) (A.map (algebraMap ℝ 𝕜)))

theorem norm_realAction_compare {q : ℝ≥0∞} [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) :
    ‖realAction (𝕜 := 𝕜) (p := p) A‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖realAction (𝕜 := ℝ) (p := q) A‖ := by
  apply (norm_realAction_le A).trans
  have h (i j : ι) : |A i j| ≤ ‖realAction (𝕜 := ℝ) (p := q) A‖ := by
    change _ ≤ ‖action (p := q) (A.map (algebraMap ℝ ℝ))‖
    simpa only [Matrix.map_apply, Algebra.algebraMap_self_apply, Real.norm_eq_abs] using
      (norm_entry_le (p := q) (A.map (algebraMap ℝ ℝ)) i j)
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖realAction (𝕜 := ℝ) (p := q) A‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [pow_two, mul_assoc]

end KomorebiLp.CommonMatrix
