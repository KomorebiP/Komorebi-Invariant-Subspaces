import TransitiveOperators.SeqSpace.HypTargets
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! Transfer dense powers over the complex field to dense polynomial orbits
over the real field. This uses Lin's dense-power input. -/

noncomputable section

open Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators

section Transfer

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def realConjugation (J : X ≃L[ℝ] Y) : (X →L[ℂ] X) →+* (Y →L[ℝ] Y) where
  toFun T := J.toContinuousLinearMap.comp ((T.restrictScalars ℝ).comp J.symm.toContinuousLinearMap)
  map_one' := by ext x; exact J.apply_symm_apply x
  map_zero' := by ext x; simp
  map_mul' T S := by
    ext x
    change J (T (S (J.symm x))) = J (T (J.symm (J (S (J.symm x)))))
    rw [J.symm_apply_apply]
  map_add' T S := by ext x; exact J.map_add _ _

private theorem realConjugation_scalar (J : X ≃L[ℝ] Y) (r : ℝ) :
    realConjugation J (algebraMap ℂ (X →L[ℂ] X) (r : ℂ)) =
      algebraMap ℝ (Y →L[ℝ] Y) r := by
  ext x
  change J (((algebraMap ℂ (X →L[ℂ] X) (r : ℂ)) : X →L[ℂ] X) (J.symm x)) = _
  simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  change J ((algebraMap ℝ ℂ r) • J.symm x) = r • x
  rw [algebraMap_smul ℂ, map_smul, J.apply_symm_apply]

private theorem spectralRadius_realConjugation_zero (J : X ≃L[ℝ] Y) (T : X →L[ℂ] X)
    (hT : spectrum ℂ T ⊆ {0}) : spectralRadius ℝ (realConjugation J T) = 0 := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm _ bot_le
  apply iSup₂_le
  intro r hr
  have hm : (r : ℂ) ∈ spectrum ℂ T := by
    by_contra h
    have hu := spectrum.notMem_iff.mp h
    have hmap := hu.map (realConjugation J)
    rw [map_sub, realConjugation_scalar] at hmap
    exact (spectrum.mem_iff.mp hr) hmap
  have hz : (r : ℂ) = 0 := hT hm
  have hr0 : r = 0 := by exact_mod_cast hz
  simp [hr0]

private theorem gelfandRadius_realConjugation_le (J : X ≃L[ℝ] Y) (T : X →L[ℂ] X) :
    gelfandRadius (realConjugation J T) ≤ gelfandRadius T := by
  apply gelfandRadius_le_of_norm_pow_le (‖J.toContinuousLinearMap‖ * ‖J.symm.toContinuousLinearMap‖)
  intro n
  rw [← map_pow]
  change ‖J.toContinuousLinearMap.comp (((T ^ n).restrictScalars ℝ).comp
    J.symm.toContinuousLinearMap)‖ ≤ _
  calc
    _ ≤ ‖J.toContinuousLinearMap‖ * (‖(T ^ n).restrictScalars ℝ‖ * ‖J.symm.toContinuousLinearMap‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = _ := by rw [ContinuousLinearMap.norm_restrictScalars]; ring

/-- Subtract the identity from a dense-power operator of singleton spectrum.
Its realification has dense real polynomial orbits after rescaling. -/
theorem exists_real_dense_polynomial_of_dense_powers (J : X ≃L[ℝ] Y)
    [CompleteSpace X] (U : X →L[ℂ] X) (hU : spectrum ℂ U = {1})
    (hpow : ∀ x : X, x ≠ 0 → Dense (Set.range fun n : ℕ => (U ^ n) x)) :
    ∃ T : Y →L[ℝ] Y, ‖T‖ ≤ 1 ∧ spectralRadius ℝ T = 0 ∧ gelfandRadius T = 0 ∧
      ∀ y : Y, y ≠ 0 → Dense (Set.range fun q : ℝ[X] => aeval T q y) := by
  let V := realConjugation J (U - 1)
  have hspec : spectrum ℂ (U - 1) ⊆ {0} := by
    rw [← map_one (algebraMap ℂ (X →L[ℂ] X)), ← spectrum.sub_singleton_eq U (1 : ℂ), hU]
    simp
  have hV : spectralRadius ℝ V = 0 := spectralRadius_realConjugation_zero J _ hspec
  have hcomplex : spectralRadius ℂ (U - 1) = 0 := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun r hr => ?_) bot_le
    have hz : r = 0 := hspec hr
    simp [hz]
  have hG : gelfandRadius V = 0 := by
    have hu : gelfandRadius (U - 1) = 0 := by
      rw [spectrum.spectralRadius_eq_gelfandRadius,
        ENNReal.ofReal_eq_zero] at hcomplex
      exact le_antisymm hcomplex (gelfandRadius_nonneg _)
    exact le_antisymm ((gelfandRadius_realConjugation_le J _).trans_eq hu) (gelfandRadius_nonneg _)
  let c : ℝ := (1 + ‖V‖)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let T := c • V
  have hn : ‖T‖ ≤ 1 := by
    change ‖c • V‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      _ ≤ c * (1 + ‖V‖) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = _ := inv_mul_cancel₀ (by positivity)
  refine ⟨T, hn, ?_, ?_, ?_⟩
  · change spectralRadius ℝ (c • V) = 0
    rw [spectralRadius_smul, hV, mul_zero]
  · change gelfandRadius (c • V) = 0
    rw [gelfandRadius_smul, hG, mul_zero]
  · intro y hy
    have hx : J.symm y ≠ 0 := by
      intro h
      exact hy (by simpa using congrArg J h)
    have hD : DenseRange (fun n : ℕ => J ((U ^ n) (J.symm y))) :=
      J.surjective.denseRange.comp (hpow _ hx) J.continuous
    apply hD.mono
    rintro _ ⟨n, rfl⟩
    refine ⟨(c⁻¹ • (Polynomial.X : ℝ[X]) + 1) ^ n, ?_⟩
    change aeval T ((c⁻¹ • (Polynomial.X : ℝ[X]) + 1) ^ n) y = J ((U ^ n) (J.symm y))
    rw [map_pow, map_add, map_smul, aeval_X, map_one]
    have ht : c⁻¹ • T + 1 = realConjugation J U := by
      change c⁻¹ • (c • V) + 1 = _
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      simp [V]
    rw [ht, ← map_pow]
    rfl

theorem exists_real_dense_polynomial_of_exponential (J : X ≃L[ℝ] Y)
    [CompleteSpace X] (h : HasHypercyclicExponential X) :
    ∃ T : Y →L[ℝ] Y, ‖T‖ ≤ 1 ∧ spectralRadius ℝ T = 0 ∧ gelfandRadius T = 0 ∧
      ∀ y : Y, y ≠ 0 → Dense (Set.range fun q : ℝ[X] => aeval T q y) := by
  obtain ⟨Q, -, -, hσ, hpow⟩ := h
  exact exists_real_dense_polynomial_of_dense_powers J _ hσ hpow

end Transfer

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_real_dense_polynomial_of_exponential
