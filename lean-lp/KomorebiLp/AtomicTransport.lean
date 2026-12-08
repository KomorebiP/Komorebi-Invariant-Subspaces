import KomorebiLp.SlotOperators
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.SMul

/-! Slotwise rescaling of a cyclic nilpotent and its dimension-free cost. -/

namespace KomorebiLp.AtomicTransport

open Module SlotOperators
open scoped ENNReal

/-- Scale `A^i e` by `s^i` in a cyclic basis. -/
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

section Algebra

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]

private def conjugationHom (J K : A) (hJK : J * K = 1) (hKJ : K * J = 1) :
    A →ₐ[𝕜] A where
  toFun S := J * S * K
  map_one' := by rw [mul_one, hJK]
  map_zero' := by simp
  map_mul' S T := by
    calc
      _ = J * S * (K * J) * T * K := by rw [hKJ, mul_one, mul_assoc J S T]
      _ = _ := by simp only [mul_assoc]
  map_add' S T := by simp [mul_add, add_mul]
  commutes' c := by
    rw [← Algebra.commutes c J, mul_assoc, hJK, mul_one]

/-- Conjugation by an explicitly bounded invertible change of coordinates. -/
def conjugateBy (J K : A) (hJK : J * K = 1) (hKJ : K * J = 1) : A ≃ₐ[𝕜] A :=
  AlgEquiv.ofAlgHom (conjugationHom J K hJK hKJ) (conjugationHom K J hKJ hJK)
    (AlgHom.ext fun S => by
      change J * (K * S * J) * K = S
      calc
        _ = (J * K) * S * (J * K) := by simp only [mul_assoc]
        _ = S := by rw [hJK, one_mul, mul_one])
    (AlgHom.ext fun S => by
      change K * (J * S * K) * J = S
      calc
        _ = (K * J) * S * (K * J) := by simp only [mul_assoc]
        _ = S := by rw [hKJ, one_mul, mul_one])

@[simp] theorem conjugateBy_apply (J K : A) (hJK : J * K = 1) (hKJ : K * J = 1) (S : A) :
    conjugateBy (𝕜 := 𝕜) J K hJK hKJ S = J * S * K := rfl

end Algebra

section Slots

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev SlotEnd (p : ℝ≥0∞) (ι 𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] := Slots p ι E →L[𝕜] Slots p ι E

/-- The unchanged slots retain their coordinates. -/
noncomputable def slotScale (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E) :
    SlotEnd p ι 𝕜 E := diag fun i => if keep i then 1 else L.toContinuousLinearMap

omit [Fintype ι] [Fact (1 ≤ p)] in
@[simp] theorem slotScale_apply (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E)
    (x : Slots p ι E) (i : ι) : slotScale keep L x i = if keep i then x i else L (x i) := by
  by_cases hi : keep i <;> simp [slotScale, hi, one_apply_eq_self]

omit [Fintype ι] [Fact (1 ≤ p)] in
theorem slotScale_inverse (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E) :
    (slotScale keep L : SlotEnd p ι 𝕜 E) * slotScale keep L.symm = 1 := by
  ext x i
  by_cases hi : keep i <;> simp [mul_apply_eq_comp, hi, one_apply_eq_self]

theorem norm_slotScale_le (hp : p ≠ ⊤) (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E) :
    ‖(slotScale keep L : SlotEnd p ι 𝕜 E)‖ ≤ max 1 ‖L.toContinuousLinearMap‖ := by
  apply norm_diag_le hp _ _ (le_trans zero_le_one (le_max_left _ _))
  intro i
  by_cases hi : keep i
  · rw [ite_eq_left hi]
    change ‖ContinuousLinearMap.id 𝕜 E‖ ≤ _
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  · rw [ite_eq_right hi]
    exact le_max_right _ _

/-- Shrink the middle reference by a change of basis whose cost is uniform
in the number of slots. -/
noncomputable def transport (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E) :
    SlotEnd p ι 𝕜 E ≃ₐ[𝕜] SlotEnd p ι 𝕜 E :=
  conjugateBy (slotScale keep L) (slotScale keep L.symm) (slotScale_inverse keep L)
    (by simpa using slotScale_inverse (p := p) keep L.symm)

theorem transport_apply (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E)
    (S : SlotEnd p ι 𝕜 E) (x : Slots p ι E) (i : ι) :
    transport keep L S x i =
      if keep i then S (slotScale keep L.symm x) i else L (S (slotScale keep L.symm x) i) := by
  change ((slotScale keep L * S * slotScale keep L.symm : SlotEnd p ι 𝕜 E) x) i = _
  simp only [mul_apply_eq_comp, slotScale_apply]

theorem norm_transport_le (hp : p ≠ ⊤) (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E)
    (S : SlotEnd p ι 𝕜 E) : ‖transport keep L S‖ ≤
      (max 1 ‖L.toContinuousLinearMap‖ * max 1 ‖L.symm.toContinuousLinearMap‖) * ‖S‖ := by
  change ‖slotScale keep L * S * slotScale keep L.symm‖ ≤ _
  calc
    _ ≤ (‖(slotScale keep L : SlotEnd p ι 𝕜 E)‖ * ‖S‖) * ‖(slotScale keep L.symm : SlotEnd p ι 𝕜 E)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (max 1 ‖L.toContinuousLinearMap‖ * ‖S‖) * max 1 ‖L.symm.toContinuousLinearMap‖ := by
      gcongr
      · exact norm_slotScale_le (p := p) hp keep L
      · exact norm_slotScale_le (p := p) hp keep L.symm
    _ = _ := by ring

theorem transport_replicate (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E)
    (A : E →L[𝕜] E) (s : 𝕜) (hL : ∀ x, L (A x) = s • A (L x)) :
    transport keep L (replicate A : SlotEnd p ι 𝕜 E) =
      diag (fun i => if keep i then A else s • A) := by
  ext x i
  rw [transport_apply, replicate_apply, slotScale_apply, diag_apply]
  by_cases hi : keep i
  · simp [hi]
  · simp [hi, hL]

theorem transport_supported (keep : ι → Prop) [DecidablePred keep] (L : E ≃L[𝕜] E)
    (B : ι → E →L[𝕜] E) (hB : ∀ i, ¬ keep i → B i = 0) :
    transport keep L (diag B : SlotEnd p ι 𝕜 E) = diag B := by
  ext x i
  rw [transport_apply, diag_apply, slotScale_apply, diag_apply]
  by_cases hi : keep i
  · simp [hi]
  · simp [hi, hB i hi]

end Slots
end KomorebiLp.AtomicTransport

#print axioms KomorebiLp.AtomicTransport.exists_rescale_cyclic_block
#print axioms KomorebiLp.AtomicTransport.norm_transport_le
#print axioms KomorebiLp.AtomicTransport.transport_replicate
