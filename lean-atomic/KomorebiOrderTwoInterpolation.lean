import TransitiveOperators.SeqSpace.Interpolation

open Polynomial
open scoped NNReal Topology

namespace KomorebiAtomic

/-- The weighted recurrence uses the ideal `S² ℂ[S]`. Lift the target through
one power of `S` and apply Lin's finite interpolation theorem to that lift. -/
theorem interpolate_orderTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (hS : IsNilpotent S)
    (hcyc : ∃ e : E, Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) = ⊤)
    (k : ℕ) {H : E → E} {LH : ℝ≥0} (hH : LipschitzWith LH H)
    {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → H z = 0)
    (havoid : ∀ z ∈ tsupport H,
      z ∉ LinearMap.range ((S ^ (k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E))
    (hval : ∀ z, H z ∈ LinearMap.range ((S ^ (2 * k + 2) : E →L[ℂ] E) : E →ₗ[ℂ] E))
    {η : ℝ} (hη : 0 < η) :
    ∃ P : E → (E →L[ℂ] E),
      (∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ P z = aeval S f) ∧
      (∃ L : ℝ≥0, LipschitzWith L P) ∧
      (∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → P z = 0) ∧
      (∀ z, ‖P z z - H z‖ ≤ ‖S‖ * η) ∧
      LipschitzWith (‖S‖₊ * Real.toNNReal η) (fun z => P z z - H z) := by
  let t : E →ₗ[ℂ] E := (S ^ (2 * k + 2) : E →L[ℂ] E).toLinearMap
  obtain ⟨inv, hinv⟩ := t.rangeRestrict.exists_rightInverse_of_surjective t.range_rangeRestrict
  let Hsub : E → LinearMap.range t := fun z => ⟨H z, hval z⟩
  let lift : LinearMap.range t →L[ℂ] E := (S ^ (2 * k + 1)).comp inv.toContinuousLinearMap
  let H₀ : E → E := fun z => lift (Hsub z)
  have hHsub : LipschitzWith LH Hsub := fun x y => hH x y
  have hH₀ : LipschitzWith (‖lift‖₊ * LH) H₀ := lift.lipschitzWith.comp hHsub
  have hzero (z : E) (hz : H z = 0) : H₀ z = 0 := by
    have hz' : Hsub z = 0 := Subtype.ext hz
    simp [H₀, hz']
  have hS_H₀ (z : E) : S (H₀ z) = H z := by
    have hretract : t (inv (Hsub z)) = H z :=
      congrArg Subtype.val (LinearMap.congr_fun hinv (Hsub z))
    change (S * S ^ (2 * k + 1)) (inv (Hsub z)) = H z
    rw [← pow_succ']
    exact hretract
  have hsupp : tsupport H₀ ⊆ tsupport H := by
    apply closure_mono
    intro z hz hz'
    exact hz (hzero z hz')
  obtain ⟨Q, hQ, ⟨LQ, hLQ⟩, ⟨RQ, hRQ⟩, herror, hlip⟩ :=
    TransitiveOperators.exists_interpolation hS hcyc k hH₀
      (fun z hz => hzero z (hR z hz)) (fun z hz => havoid z (hsupp hz))
      (fun z => ⟨inv (Hsub z), rfl⟩) hη
  let compS := ContinuousLinearMap.compL ℂ E E E S
  let P : E → (E →L[ℂ] E) := fun z => compS (Q z)
  have hresidual (z : E) : P z z - H z = S (Q z z - H₀ z) := by
    change S (Q z z) - H z = S (Q z z - H₀ z)
    rw [map_sub, hS_H₀]
  refine ⟨P, ?_, ⟨_, compS.lipschitzWith.comp hLQ⟩, ⟨RQ, ?_⟩, ?_, ?_⟩
  · intro z
    obtain ⟨f, hf, heval⟩ := hQ z
    refine ⟨X * f, coeff_X_mul_zero f, ?_, ?_⟩
    · exact (coeff_X_mul f 0).trans hf
    · change S * Q z = aeval S (X * f)
      rw [map_mul, aeval_X, heval]
  · exact fun z hz => by simp [P, hRQ z hz]
  · intro z
    rw [hresidual]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (herror z) (norm_nonneg S))
  · intro x y
    change edist (P x x - H x) (P y y - H y) ≤ _
    rw [hresidual x, hresidual y]
    exact (S.lipschitzWith.comp hlip) x y

end KomorebiAtomic

#print axioms KomorebiAtomic.interpolate_orderTwo
