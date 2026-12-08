import Mathlib

/-! A finite cyclic block can be rescaled by an invertible change of its
Jordan basis. The same change can be used on every auxiliary slot. -/

noncomputable section

namespace KomorebiAtomic

open Module

/-- Scale basis vector `A^i e` by `s^i`. The resulting change of basis
intertwines `A` and `s • A`. -/
theorem exists_rescale_cyclic_block {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {d : ℕ} (A : E →L[𝕜] E) (e : E) (b : Basis (Fin d) 𝕜 E)
    (hb : ∀ i, b i = (A ^ i.val) e) (hA : A ^ d = 0) (s : 𝕜) (hs : s ≠ 0) :
    ∃ L : E ≃L[𝕜] E, ∀ x, L (A x) = s • A (L x) := by
  let units (i : Fin d) : 𝕜ˣ := Units.mk0 (s ^ i.val) (pow_ne_zero _ hs)
  let c := b.unitsSMul units
  let L := (b.equiv c (Equiv.refl (Fin d))).toContinuousLinearEquiv
  have hL (i : Fin d) : L (b i) = s ^ i.val • b i := by
    change b.equiv c (Equiv.refl (Fin d)) (b i) = _
    rw [b.equiv_apply, Equiv.refl_apply, Basis.unitsSMul_apply]
    rfl
  have hint : L.toContinuousLinearMap.comp A = s • A.comp L.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change L (A (b i)) = s • A (L (b i))
    by_cases hi : i.val + 1 < d
    · let j : Fin d := ⟨i.val + 1, hi⟩
      have hj : A (b i) = b j := by
        rw [hb i, hb j]
        change (A * A ^ i.val) e = (A ^ (i.val + 1)) e
        rw [pow_succ']
      rw [hj, hL j, hL i, map_smul, hj, smul_smul]
      change s ^ (i.val + 1) • b j = (s * s ^ i.val) • b j
      rw [pow_succ']
    · have hlast : i.val + 1 = d := by omega
      have hz : A (b i) = 0 := by
        rw [hb i]
        change (A * A ^ i.val) e = 0
        rw [← pow_succ', hlast, hA]
        rfl
      rw [hz, map_zero, hL i, map_smul, hz, smul_zero, smul_zero]
  exact ⟨L, fun x => DFunLike.congr_fun hint x⟩

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_rescale_cyclic_block
