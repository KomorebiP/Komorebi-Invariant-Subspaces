import Mathlib

/-! Identify the norm dual of scalar ℓ¹ with bounded sequences by the
bilinear coordinate pairing. -/

noncomputable section

open ContinuousLinearMap
open scoped ENNReal NNReal

namespace KomorebiAtomic

variable (𝕜 : Type*) [RCLike 𝕜]

abbrev AtomicEllOne := lp (fun _ : ℕ => 𝕜) 1
abbrev AtomicEllInfinity := lp (fun _ : ℕ => 𝕜) ⊤

private def pairing : AtomicEllInfinity 𝕜 →L[𝕜] StrongDual 𝕜 (AtomicEllOne 𝕜) :=
  lp.dualPairing ⊤ 1 (fun _ : ℕ => ContinuousLinearMap.mul 𝕜 𝕜)
    (K := 1) (fun _ => by simp)

private theorem norm_pairing_le : ‖pairing 𝕜‖ ≤ 1 := by
  simpa [pairing] using
    (lp.norm_dualPairing (p := ⊤) (q := 1) (fun _ : ℕ => ContinuousLinearMap.mul 𝕜 𝕜)
      (K := 1) (fun _ => by simp))

theorem pairing_apply (x : AtomicEllInfinity 𝕜) (y : AtomicEllOne 𝕜) :
    pairing 𝕜 x y = ∑' n, x n * y n := rfl

private theorem pairing_single (x : AtomicEllInfinity 𝕜) (i : ℕ) (a : 𝕜) :
    pairing 𝕜 x (lp.single 1 i a) = x i * a := by
  rw [pairing_apply, tsum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, mul_zero]

private def dualCoordinates (f : StrongDual 𝕜 (AtomicEllOne 𝕜)) : AtomicEllInfinity 𝕜 :=
  ⟨fun i => f (lp.single 1 i (1 : 𝕜)), by
    refine memℓp_infty ⟨‖f‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa only [lp.norm_single zero_lt_one, norm_one, mul_one] using
      f.le_opNorm (lp.single 1 i (1 : 𝕜))⟩

private theorem dualCoordinates_apply (f : StrongDual 𝕜 (AtomicEllOne 𝕜)) (i : ℕ) :
    dualCoordinates 𝕜 f i = f (lp.single 1 i (1 : 𝕜)) := rfl

private theorem norm_dualCoordinates_le (f : StrongDual 𝕜 (AtomicEllOne 𝕜)) :
    ‖dualCoordinates 𝕜 f‖ ≤ ‖f‖ := by
  rw [lp.norm_eq_ciSup]
  refine ciSup_le fun i => ?_
  rw [dualCoordinates_apply]
  simpa only [lp.norm_single zero_lt_one, norm_one, mul_one] using
    f.le_opNorm (lp.single 1 i (1 : 𝕜))

private theorem dualCoordinates_pairing (x : AtomicEllInfinity 𝕜) :
    dualCoordinates 𝕜 (pairing 𝕜 x) = x := by
  apply Subtype.ext
  funext i
  change dualCoordinates 𝕜 (pairing 𝕜 x) i = x i
  rw [dualCoordinates_apply, pairing_single, mul_one]

private theorem pairing_dualCoordinates (f : StrongDual 𝕜 (AtomicEllOne 𝕜)) :
    pairing 𝕜 (dualCoordinates 𝕜 f) = f := by
  apply lp.ext_continuousLinearMap ENNReal.one_ne_top
  intro i
  apply ContinuousLinearMap.ext
  intro a
  change pairing 𝕜 (dualCoordinates 𝕜 f) (lp.single 1 i a) = f (lp.single 1 i a)
  rw [pairing_single, dualCoordinates_apply]
  have he : lp.single (E := fun _ : ℕ => 𝕜) 1 i a = a • lp.single 1 i (1 : 𝕜) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, mul_comm]

/-- The coordinate pairing is a surjective linear isometry onto the norm dual
of ℓ¹. This works over either real or complex scalars. -/
def ellInfinityDualEquiv : AtomicEllInfinity 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 (AtomicEllOne 𝕜) where
  toLinearEquiv :=
    { (pairing 𝕜).toLinearMap with
      invFun := dualCoordinates 𝕜
      left_inv := dualCoordinates_pairing 𝕜
      right_inv := pairing_dualCoordinates 𝕜 }
  norm_map' x := by
    change ‖pairing 𝕜 x‖ = ‖x‖
    refine le_antisymm ((pairing 𝕜).le_opNorm x |>.trans ?_) ?_
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_pairing_le 𝕜) (norm_nonneg x)
    · have h := norm_dualCoordinates_le 𝕜 (pairing 𝕜 x)
      rwa [dualCoordinates_pairing] at h

theorem ellInfinityDualEquiv_apply (x : AtomicEllInfinity 𝕜) (y : AtomicEllOne 𝕜) :
    ellInfinityDualEquiv 𝕜 x y = ∑' n, x n * y n := rfl

end KomorebiAtomic

#print axioms KomorebiAtomic.ellInfinityDualEquiv
