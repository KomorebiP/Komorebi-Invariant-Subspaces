import KomorebiLp.Split
import KomorebiLp.Assembler
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Submodule

/-! A bounded polynomial representative on each finite square ideal. -/

namespace KomorebiLp.CoefficientBudget

open Module Polynomial
open scoped BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable def squareEval (T : E →L[𝕜] E) : 𝕜[X] →ₗ[𝕜] (E →L[𝕜] E) where
  toFun q := T ^ 2 * aeval T q
  map_add' a b := by simp [mul_add]
  map_smul' c a := by simp

theorem squareEval_apply (T : E →L[𝕜] E) (q : 𝕜[X]) :
    squareEval T q = aeval T (X ^ 2 * q) := by
  simp [squareEval]

theorem exists_coefficient_budget_of_bound [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A ∈ LinearMap.range (squareEval T), ‖A‖ ≤ C →
      ∃ q : 𝕜[X], aeval T (X ^ 2 * q) = A ∧ Split.weightedCost q ≤ L := by
  classical
  let H := LinearMap.range (squareEval T)
  let : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup ↥(LinearMap.range (squareEval T)))
  let : NormedSpace 𝕜 H := inferInstanceAs (NormedSpace 𝕜 ↥(LinearMap.range (squareEval T)))
  let b := Module.finBasis 𝕜 H
  choose q hq using fun i => (b i).property
  let lift : H →ₗ[𝕜] 𝕜[X] := b.constr 𝕜 q
  have hlay (a : H) : squareEval T (lift a) = a.val := by
    have he : (squareEval T).comp lift = H.subtype := by
      apply b.ext
      intro i
      simpa [lift] using hq i
    exact LinearMap.congr_fun he a
  let M : ℕ := Finset.univ.sup (fun i => (q i).natDegree)
  have hdegree (a : H) : (lift a).natDegree ≤ M := by
    have hl : lift a = ∑ i, b.repr a i • q i := by
      nth_rw 1 [← b.sum_repr a]
      simp [lift]
    rw [hl]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_smul_le ..).trans (Finset.le_sup (f := fun i => (q i).natDegree) hi)
  let coord (j : ℕ) : H →L[𝕜] 𝕜 := ((lcoeff 𝕜 j).comp lift).toContinuousLinearMap
  let L := 1 + ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1) * (‖coord j‖ * C)
  have hL : 1 ≤ L := by
    unfold L
    apply le_add_of_nonneg_right
    positivity
  refine ⟨L, hL, fun A hA hAnorm => ?_⟩
  let a : H := ⟨A, hA⟩
  refine ⟨lift a, (squareEval_apply T _).symm.trans (hlay a), ?_⟩
  have hc (j : ℕ) : ‖(lift a).coeff j‖ ≤ ‖coord j‖ * C := by
    change ‖coord j a‖ ≤ ‖coord j‖ * C
    exact ((coord j).le_opNorm a).trans (mul_le_mul_of_nonneg_left hAnorm (norm_nonneg _))
  calc
    Split.weightedCost (lift a) ≤ ∑ j ∈ Finset.range ((lift a).natDegree + 1), ((j : ℝ) + 1) * (‖coord j‖ * C) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1) * (‖coord j‖ * C) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (hdegree a)))
        (fun j _ _ => by positivity)
    _ ≤ L := by dsimp [L]; linarith

theorem exists_coefficient_budget [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A ∈ LinearMap.range (squareEval T), ‖A‖ ≤ 1 →
      ∃ q : 𝕜[X], aeval T (X ^ 2 * q) = A ∧ Split.weightedCost q ≤ L :=
  exists_coefficient_budget_of_bound T 1 zero_le_one

/-- The finite splitting budget controls the weighted cost used by the limit theorem. -/
theorem square_cost (q : 𝕜[X]) : Assembler.coeffCost (X ^ 2 * q) ≤ 2 * Split.weightedCost q := by
  by_cases hq : q = 0
  · simp [hq, Assembler.coeffCost, Split.weightedCost]
  rw [Assembler.coeffCost, Split.weightedCost, natDegree_X_pow_mul 2 hq,
    show q.natDegree + 2 + 1 = 2 + (q.natDegree + 1) by omega, Finset.sum_range_add]
  have hs : (∑ j ∈ Finset.range 2, (j : ℝ) * ‖(X ^ 2 * q).coeff j‖) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), norm_zero, mul_zero]
  rw [hs, zero_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Nat.add_comm 2 j, coeff_X_pow_mul, Nat.cast_add, Nat.cast_ofNat]
  nlinarith [mul_nonneg (Nat.cast_nonneg j) (norm_nonneg (q.coeff j))]

end KomorebiLp.CoefficientBudget
