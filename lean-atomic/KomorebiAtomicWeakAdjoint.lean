import Mathlib

/-! The Banach transpose of a norm-cyclic operator is weak-* cyclic at every
nonzero functional. The topology is the one induced by the given predual. -/

noncomputable section

open Polynomial Topology ContinuousLinearMap
open scoped ENNReal

namespace KomorebiAtomic

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Banach transpose, acting on the norm dual. -/
def banachTranspose (T : E →L[𝕜] E) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E :=
  (compL 𝕜 E E 𝕜).flip T

@[simp] theorem banachTranspose_apply (T : E →L[𝕜] E) (f : StrongDual 𝕜 E) (x : E) :
    banachTranspose T f x = f (T x) := rfl

theorem norm_banachTranspose_le (T : E →L[𝕜] E) : ‖banachTranspose T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (opNorm_comp_le f T).trans_eq (mul_comm _ _)

private def transposeOpposite :
    (E →L[𝕜] E) →+* (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)ᵐᵒᵖ where
  toFun T := MulOpposite.op (banachTranspose T)
  map_one' := by apply MulOpposite.unop_injective; ext f x; rfl
  map_zero' := by apply MulOpposite.unop_injective; ext f x; simp
  map_add' T S := by apply MulOpposite.unop_injective; ext f x; simp
  map_mul' T S := by apply MulOpposite.unop_injective; ext f x; rfl

private theorem transpose_scalar (r : 𝕜) :
    banachTranspose (E := E) (r • (1 : E →L[𝕜] E)) =
      r • (1 : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  ext f x
  simp only [banachTranspose_apply, smul_apply, one_apply_eq_self, map_smul]

theorem spectralRadius_banachTranspose_le (T : E →L[𝕜] E) :
    spectralRadius 𝕜 (banachTranspose T) ≤ spectralRadius 𝕜 T := by
  rw [spectralRadius_eq_of_unital (𝕜 := 𝕜) (banachTranspose T),
    spectralRadius_eq_of_unital (𝕜 := 𝕜) T]
  refine iSup₂_le fun r hr => le_iSup₂_of_le r ?_ le_rfl
  · apply spectrum.mem_iff.mpr
    intro h
    have hm := h.map (transposeOpposite (𝕜 := 𝕜) (E := E))
    rw [map_sub] at hm
    have ht : IsUnit (banachTranspose (algebraMap 𝕜 (E →L[𝕜] E) r) - banachTranspose T) :=
      hm.unop
    rw [Algebra.algebraMap_eq_smul_one, transpose_scalar] at ht
    apply spectrum.mem_iff.mp hr
    rw [Algebra.algebraMap_eq_smul_one]
    exact ht

private theorem transpose_pow_apply (T : E →L[𝕜] E) (n : ℕ)
    (f : StrongDual 𝕜 E) (x : E) : (banachTranspose T ^ n) f x = f ((T ^ n) x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ']
    change (banachTranspose T ^ n) (banachTranspose T f) x = f (T ((T ^ n) x))
    rw [ih, banachTranspose_apply]

theorem gelfandRadius_banachTranspose_le (T : E →L[𝕜] E) :
    gelfandRadius (banachTranspose T) ≤ gelfandRadius T := by
  apply gelfandRadius_le_of_norm_pow_le 1
  intro n
  have h : banachTranspose T ^ n = banachTranspose (T ^ n) := by
    ext f x
    rw [transpose_pow_apply, banachTranspose_apply]
  rw [h, one_mul]
  exact norm_banachTranspose_le _

theorem transpose_aeval_apply (T : E →L[𝕜] E) (q : 𝕜[X])
    (f : StrongDual 𝕜 E) (x : E) :
    aeval (banachTranspose T) q f x = f (aeval T q x) := by
  simp only [aeval_eq_sum_range, sum_apply, smul_apply, map_sum, map_smul, transpose_pow_apply]

theorem continuous_weak_transpose (T : E →L[𝕜] E) :
    Continuous (fun f : WeakDual 𝕜 E => StrongDual.toWeakDual (banachTranspose T
      (WeakDual.toStrongDual f))) := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  exact WeakDual.continuous_eval continuous_id (T x)

/-- Norm-dense polynomial orbits on the predual imply weak-* dense polynomial
orbits on the dual. -/
theorem dense_weak_transpose_orbits (T : E →L[𝕜] E)
    (hT : ∀ x : E, x ≠ 0 → Dense (Set.range fun q : 𝕜[X] => aeval T q x))
    {f : StrongDual 𝕜 E} (hf : f ≠ 0) :
    Dense (Set.range fun q : 𝕜[X] => StrongDual.toWeakDual (aeval (banachTranspose T) q f)) := by
  let orbit : 𝕜[X] →ₗ[𝕜] WeakDual 𝕜 E :=
    { toFun := fun q => StrongDual.toWeakDual (aeval (banachTranspose T) q f)
      map_add' := by intro p q; simp
      map_smul' := by intro c q; simp }
  let M := orbit.range.topologicalClosure
  intro w
  change w ∈ M
  by_contra hw
  let : LocallyConvexSpace ℝ (WeakDual 𝕜 E) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing 𝕜 E)
  obtain ⟨φ, u, hbound, hw'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    ((M.restrictScalars ℝ).convex) orbit.range.isClosed_topologicalClosure hw
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing 𝕜 E) φ
  have hφ (g : WeakDual 𝕜 E) : φ g = g x :=
    (DFunLike.congr_fun hx g).symm
  have hu : 0 < u := by simpa using hbound 0 M.zero_mem
  have hx0 : x ≠ 0 := by
    intro h
    rw [hφ, h, map_zero, map_zero] at hw'
    linarith
  have hle (y : E) : RCLike.re (f y) ≤ u := by
    apply closure_minimal _ (isClosed_le (RCLike.continuous_re.comp f.continuous) continuous_const)
      (hT x hx0 y)
    rintro _ ⟨q, rfl⟩
    have hm : orbit q ∈ M := Submodule.le_topologicalClosure _ ⟨q, rfl⟩
    have hq := (hbound _ hm).le
    rwa [hφ, show orbit q x = f (aeval T q x) from transpose_aeval_apply T q f x] at hq
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext fun y => h y)
  have hh := hle ((((u + 1 : ℝ) : 𝕜) / f y) • y)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy, RCLike.ofReal_re] at hh
  linarith

end KomorebiAtomic

#print axioms KomorebiAtomic.dense_weak_transpose_orbits
#print axioms KomorebiAtomic.spectralRadius_banachTranspose_le
#print axioms KomorebiAtomic.gelfandRadius_banachTranspose_le
