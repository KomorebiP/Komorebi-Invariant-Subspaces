import KomorebiAtomicEllOneDual
import KomorebiAtomicWeakAdjoint
import KomorebiAtomicRealSeqLp
import KomorebiAtomicSignedCertificate

/-! The `ℓ∞` endpoint with the topology `σ(ℓ∞, ℓ¹)`, over both scalar fields. -/

noncomputable section

open Polynomial Topology ContinuousLinearMap
open scoped ENNReal

namespace KomorebiAtomic

variable (𝕜 : Type*) [RCLike 𝕜]

private def weakCoordinates : AtomicEllInfinity 𝕜 → WeakDual 𝕜 (AtomicEllOne 𝕜) :=
  fun x => StrongDual.toWeakDual (ellInfinityDualEquiv 𝕜 x)

/-- The weak-* topology from the scalar ℓ¹ predual. The Banach norm of ℓ∞
is kept separately by stating explicitly which topology is used. -/
@[instance_reducible] def ellInfinityWeakStarTopology : TopologicalSpace (AtomicEllInfinity 𝕜) :=
  TopologicalSpace.induced (weakCoordinates 𝕜) inferInstance

theorem continuous_ellInfinity_weakStar_pairing (y : AtomicEllOne 𝕜) :
    @Continuous (AtomicEllInfinity 𝕜) 𝕜 (ellInfinityWeakStarTopology 𝕜) _
      (fun x => ∑' n, x n * y n) := by
  let : TopologicalSpace (AtomicEllInfinity 𝕜) := ellInfinityWeakStarTopology 𝕜
  change Continuous ((fun f : WeakDual 𝕜 (AtomicEllOne 𝕜) => f y) ∘ weakCoordinates 𝕜)
  exact (WeakDual.continuous_eval continuous_id y).comp continuous_induced_dom

/-- An ℓ∞-valued map is weak-* continuous exactly when each ℓ¹ pairing is
continuous. -/
theorem continuous_ellInfinity_weakStar_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → AtomicEllInfinity 𝕜} :
    @Continuous Z _ _ (ellInfinityWeakStarTopology 𝕜) f ↔
      ∀ y : AtomicEllOne 𝕜, Continuous (fun z => ∑' n, f z n * y n) := by
  let : TopologicalSpace (AtomicEllInfinity 𝕜) := ellInfinityWeakStarTopology 𝕜
  constructor
  · intro hf y
    exact (continuous_ellInfinity_weakStar_pairing 𝕜 y).comp hf
  · intro h
    apply continuous_induced_rng.mpr
    apply WeakDual.continuous_of_continuous_eval
    intro y
    exact h y

/-- Conjugate the Banach transpose by the ℓ¹–ℓ∞ duality isometry. -/
theorem exists_weakStar_ellInfinity_of_ellOne
    (T : AtomicEllOne 𝕜 →L[𝕜] AtomicEllOne 𝕜) (hT : ‖T‖ ≤ 1)
    (hσ : spectralRadius 𝕜 T = 0) (hG : gelfandRadius T = 0)
    (hcyc : ∀ y : AtomicEllOne 𝕜, y ≠ 0 →
      Dense (Set.range fun q : 𝕜[X] => aeval T q y)) :
    ∃ S : AtomicEllInfinity 𝕜 →L[𝕜] AtomicEllInfinity 𝕜,
      ‖S‖ ≤ 1 ∧ spectralRadius 𝕜 S = 0 ∧ gelfandRadius S = 0 ∧
      @Continuous _ _ (ellInfinityWeakStarTopology 𝕜) (ellInfinityWeakStarTopology 𝕜) S ∧
      ∀ x : AtomicEllInfinity 𝕜, x ≠ 0 →
        @Dense _ (ellInfinityWeakStarTopology 𝕜) (Set.range fun q : 𝕜[X] => aeval S q x) := by
  let J := ellInfinityDualEquiv 𝕜
  let A := banachTranspose T
  let C := J.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
  let S := C A
  have hconj (R : StrongDual 𝕜 (AtomicEllOne 𝕜) →L[𝕜] StrongDual 𝕜 (AtomicEllOne 𝕜))
      (x : AtomicEllInfinity 𝕜) : J (C R x) = R (J x) := by
    change J (J.symm (R (J x))) = _
    rw [J.apply_symm_apply]
  have hnorm (R : StrongDual 𝕜 (AtomicEllOne 𝕜) →L[𝕜] StrongDual 𝕜 (AtomicEllOne 𝕜)) :
      ‖C R‖ ≤ ‖R‖ := by
    apply opNorm_le_bound (C R) (norm_nonneg R)
    intro x
    calc
      ‖C R x‖ = ‖R (J x)‖ := by rw [← J.norm_map (C R x), hconj]
      _ ≤ ‖R‖ * ‖x‖ := by simpa only [J.norm_map] using R.le_opNorm (J x)
  refine ⟨S, (hnorm A).trans ((norm_banachTranspose_le T).trans hT), ?_, ?_, ?_, ?_⟩
  · have h := le_antisymm ((spectralRadius_banachTranspose_le T).trans_eq hσ) bot_le
    rw [spectralRadius_eq_of_unital (𝕜 := 𝕜) S, AlgEquiv.spectrum_eq C A,
      ← spectralRadius_eq_of_unital (𝕜 := 𝕜) A]
    exact h
  · have hg : gelfandRadius S ≤ gelfandRadius A := by
      apply gelfandRadius_le_of_norm_pow_le 1
      intro n
      rw [one_mul, show S ^ n = C (A ^ n) from (map_pow C A n).symm]
      exact hnorm (A ^ n)
    exact le_antisymm (hg.trans ((gelfandRadius_banachTranspose_le T).trans_eq hG))
      (gelfandRadius_nonneg _)
  · let : TopologicalSpace (AtomicEllInfinity 𝕜) := ellInfinityWeakStarTopology 𝕜
    apply continuous_induced_rng.mpr
    have he : weakCoordinates 𝕜 ∘ S =
        (fun f : WeakDual 𝕜 (AtomicEllOne 𝕜) =>
          StrongDual.toWeakDual (A (WeakDual.toStrongDual f))) ∘ weakCoordinates 𝕜 := by
      funext x
      exact congrArg StrongDual.toWeakDual (hconj A x)
    rw [he]
    exact (continuous_weak_transpose T).comp continuous_induced_dom
  · intro x hx
    let : TopologicalSpace (AtomicEllInfinity 𝕜) := ellInfinityWeakStarTopology 𝕜
    have hJ : J x ≠ 0 := by
      intro h
      exact hx (J.injective (by simpa using h))
    have hD := dense_weak_transpose_orbits T hcyc hJ
    let e := weakCoordinates 𝕜
    have hi : IsInducing e := ⟨rfl⟩
    refine hi.dense_iff.mpr fun y => ?_
    have he : e '' (Set.range fun q : 𝕜[X] => aeval S q x) =
        Set.range (fun q : 𝕜[X] => StrongDual.toWeakDual (aeval A q (J x))) := by
      rw [← Set.range_comp]
      congr 1
      funext q
      change StrongDual.toWeakDual (J (aeval (C A) q x)) = _
      rw [aeval_algHom_apply C, hconj]
    rw [he]
    exact hD (e y)

/-- A weak-* continuous quasinilpotent contraction on real ℓ∞ with dense
real polynomial orbits in the weak-* topology at every nonzero vector. -/
theorem exists_real_weakStar_ellInfinity :
    ∃ S : AtomicEllInfinity ℝ →L[ℝ] AtomicEllInfinity ℝ,
      ‖S‖ ≤ 1 ∧ spectralRadius ℝ S = 0 ∧ gelfandRadius S = 0 ∧
      @Continuous _ _ (ellInfinityWeakStarTopology ℝ) (ellInfinityWeakStarTopology ℝ) S ∧
      ∀ x : AtomicEllInfinity ℝ, x ≠ 0 →
        @Dense _ (ellInfinityWeakStarTopology ℝ) (Set.range fun q : ℝ[X] => aeval S q x) := by
  obtain ⟨T, hT, hσ, hG, hcyc⟩ := exists_real_seqLp 1 ENNReal.one_ne_top
  exact exists_weakStar_ellInfinity_of_ellOne ℝ T hT hσ hG hcyc

/-- The complex endpoint uses the signed-grid operator on complex ℓ¹. -/
theorem exists_complex_weakStar_ellInfinity :
    ∃ S : AtomicEllInfinity ℂ →L[ℂ] AtomicEllInfinity ℂ,
      ‖S‖ ≤ 1 ∧ spectralRadius ℂ S = 0 ∧ gelfandRadius S = 0 ∧
      @Continuous _ _ (ellInfinityWeakStarTopology ℂ) (ellInfinityWeakStarTopology ℂ) S ∧
      ∀ x : AtomicEllInfinity ℂ, x ≠ 0 →
        @Dense _ (ellInfinityWeakStarTopology ℂ) (Set.range fun q : ℂ[X] => aeval S q x) := by
  obtain ⟨T, hT, hσ, hcyc⟩ := exists_signed_seqLp_dense_polynomial_orbits 1 ENNReal.one_ne_top
  have hG : gelfandRadius T = 0 := by
    have hb : ENNReal.ofReal (gelfandRadius T) = 0 :=
      (spectrum.spectralRadius_eq_gelfandRadius T).symm.trans hσ
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hb) (gelfandRadius_nonneg _)
  exact exists_weakStar_ellInfinity_of_ellOne ℂ T hT hσ hG hcyc

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_weakStar_ellInfinity_of_ellOne
#print axioms KomorebiAtomic.exists_real_weakStar_ellInfinity
#print axioms KomorebiAtomic.exists_complex_weakStar_ellInfinity
