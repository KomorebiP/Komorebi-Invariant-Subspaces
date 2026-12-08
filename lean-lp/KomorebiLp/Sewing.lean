import KomorebiLp.Seams
import KomorebiLp.Limit
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Construct the small real or complex seam perturbation on a finite grid basis. -/

namespace KomorebiLp.Sewing

open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {d D : ℕ}

noncomputable def grid (b : Basis (Fin d × Fin D) 𝕜 E) (i j : ℕ) : E :=
  if hi : i < d then if hj : j < D then b (⟨i, hi⟩, ⟨j, hj⟩) else 0 else 0

noncomputable def seamMap (b : Basis (Fin d × Fin D) 𝕜 E) : E →L[𝕜] E := by
  letI := b.finiteDimensional_of_finite
  exact LinearMap.toContinuousLinearMap
    (b.constr 𝕜 (fun a => if a.1.val + 1 = d then grid b 0 (a.2.val + 1) else 0))

theorem seamMap_basis (b : Basis (Fin d × Fin D) 𝕜 E) (a : Fin d × Fin D) :
    seamMap b (b a) = if a.1.val + 1 = d then grid b 0 (a.2.val + 1) else 0 := by
  unfold seamMap
  exact b.constr_basis 𝕜 _ _

theorem seamMap_inside (b : Basis (Fin d × Fin D) 𝕜 E) {i j : ℕ} (hi : i + 1 < d) :
    seamMap b (grid b i j) = 0 := by
  have hi' : i < d := by omega
  by_cases hj : j < D
  · rw [grid, dite_eq_left hi', dite_eq_left hj, seamMap_basis]
    exact ite_eq_right (show i + 1 ≠ d by omega)
  · rw [grid, dite_eq_left hi', dite_eq_right hj, map_zero]

theorem seamMap_end (b : Basis (Fin d × Fin D) 𝕜 E) (hd : 0 < d) (j : ℕ) :
    seamMap b (grid b (d - 1) j) = grid b 0 (j + 1) := by
  have hi : d - 1 < d := by omega
  by_cases hj : j < D
  · rw [grid, dite_eq_left hi, dite_eq_left hj, seamMap_basis]
    simp [show d - 1 + 1 = d by omega]
  · rw [grid, dite_eq_left hi, dite_eq_right hj, map_zero]
    have hj' : ¬ j + 1 < D := by omega
    rw [grid, dite_eq_left hd, dite_eq_right hj']

theorem exists_small_cyclic_seam (b : Basis (Fin d × Fin D) 𝕜 E) (hd : 0 < d)
    (X Y : E →L[𝕜] E)
    (hx : ∀ i j, i + 1 < d → X (grid b i j) = grid b (i + 1) j)
    (hxlast : ∀ j, X (grid b (d - 1) j) = 0)
    (hy : ∀ i j, Y (grid b i j) = grid b i (j + 1))
    (hyNil : Y ^ D = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : E →L[𝕜] E) (ε : 𝕜), ε ≠ 0 ∧ ‖S - X‖ ≤ δ ∧ S ^ d = ε • Y ∧
      S ^ (d * D) = 0 ∧
      ∀ M : Submodule 𝕜 E, (∀ a ∈ M, S a ∈ M) → grid b 0 0 ∈ M → M = ⊤ := by
  let R := seamMap b
  let r : ℝ := δ / (1 + ‖R‖)
  let ε : 𝕜 := (r : 𝕜)
  let S := X + ε • R
  have hden : 0 < 1 + ‖R‖ := by positivity
  have hr : 0 < r := div_pos hδ hden
  have hε : ε ≠ 0 := by simpa [ε] using hr.ne'
  have hclose : ‖S - X‖ ≤ δ := by
    rw [show S - X = ε • R by dsimp [S]; abel, norm_smul]
    have he : ‖ε‖ = r := by change ‖(r : 𝕜)‖ = _; rw [RCLike.norm_ofReal, abs_of_pos hr]
    rw [he, show r = δ / (1 + ‖R‖) by rfl, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  have hstep (i j : ℕ) (hi : i + 1 < d) : S (grid b i j) = grid b (i + 1) j := by
    simp [S, R, hx i j hi, seamMap_inside b hi]
  have hseam (j : ℕ) : S (grid b (d - 1) j) = ε • grid b 0 (j + 1) := by
    simp [S, R, hxlast j, seamMap_end b hd j]
  have hap (i j : ℕ) (hi : i < d) : (S ^ d) (grid b i j) = ε • Y (grid b i j) := by
    rw [hy]
    change ((S ^ d).toLinearMap) (grid b i j) = _
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact Seams.advance_crossing (S.toLinearMap) (grid b) d ε hstep hseam i j hi
  have hp : S ^ d = ε • Y := by
    have he : (S ^ d).toLinearMap = (ε • Y).toLinearMap := by
      apply b.ext
      intro a
      change (S ^ d) (b a) = ε • Y (b a)
      simpa only [grid, dite_eq_left a.1.isLt, dite_eq_left a.2.isLt] using hap a.1 a.2 a.1.isLt
    exact DFunLike.ext _ _ fun x => LinearMap.congr_fun he x
  refine ⟨S, ε, hε, hclose, hp, ?_, ?_⟩
  · rw [pow_mul, hp, smul_pow, hyNil, smul_zero]
  intro M hM h0
  have hpw (e : ℕ) (x : E) (hx : x ∈ M) : (S ^ e) x ∈ M := by
    induction e with
    | zero => simpa [one_apply_eq_self] using hx
    | succ e ih => rw [pow_succ', mul_apply_eq_comp]; exact hM _ ih
  have hfirst (j : ℕ) : grid b 0 j ∈ M := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hv := hpw d (grid b 0 j) ih
      rw [hap 0 j hd, hy] at hv
      have he := M.smul_mem ε⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at he
  have hall (i j : ℕ) (hi : i < d) : grid b i j ∈ M := by
    have he := Seams.advance_inside (S.toLinearMap) (grid b) d hstep 0 j i (by simpa using hi)
    simp only [zero_add] at he
    have ht := hpw i (grid b 0 j) (hfirst j)
    change ((S ^ i).toLinearMap) (grid b 0 j) ∈ M at ht
    rwa [ContinuousLinearMap.toLinearMap_pow, he] at ht
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simpa [grid, i.isLt, j.isLt] using hall i j i.isLt

/-- The step relations in the grid follow from commutation and the two nilpotence identities. -/
theorem exists_small_cyclic_seam_of_commuting (b : Basis (Fin d × Fin D) 𝕜 E)
    (hd : 0 < d) (X Y : E →L[𝕜] E) (e : E)
    (hcomm : Commute X Y) (hxNil : X ^ d = 0) (hyNil : Y ^ D = 0)
    (hb : ∀ (i : Fin d) (j : Fin D), b (i, j) = (X ^ i.val) ((Y ^ j.val) e))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : E →L[𝕜] E) (ε : 𝕜), ε ≠ 0 ∧ ‖S - X‖ ≤ δ ∧ S ^ d = ε • Y ∧
      S ^ (d * D) = 0 ∧
      ∀ M : Submodule 𝕜 E, (∀ a ∈ M, S a ∈ M) → e ∈ M → M = ⊤ := by
  have hg (i j : ℕ) : grid b i j = (X ^ i) ((Y ^ j) e) := by
    by_cases hi : i < d
    · by_cases hj : j < D
      · rw [grid, dite_eq_left hi, dite_eq_left hj, hb]
      · have hyzero : Y ^ j = 0 := by
          rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hj), pow_add, hyNil, zero_mul]
        simp [grid, hi, hj, hyzero]
    · have hxzero : X ^ i = 0 := by
        rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hi), pow_add, hxNil, zero_mul]
      simp [grid, hi, hxzero]
  have hx : ∀ i j, i + 1 < d → X (grid b i j) = grid b (i + 1) j := by
    intro i j _
    rw [hg, hg, pow_succ', mul_apply_eq_comp]
  have hxlast : ∀ j, X (grid b (d - 1) j) = 0 := by
    intro j
    rw [hg, ← mul_apply_eq_comp, ← pow_succ', show d - 1 + 1 = d by omega, hxNil]
    rfl
  have hy : ∀ i j, Y (grid b i j) = grid b i (j + 1) := by
    intro i j
    rw [hg, hg, ← mul_apply_eq_comp, (hcomm.symm.pow_right i).eq, mul_apply_eq_comp,
      pow_succ', mul_apply_eq_comp]
  obtain ⟨S, ε, hε, hnear, hpower, hnil, hcyc⟩ :=
    exists_small_cyclic_seam b hd X Y hx hxlast hy hyNil hδ
  exact ⟨S, ε, hε, hnear, hpower, hnil, fun M hM he => hcyc M hM (by simpa [hg])⟩

end KomorebiLp.Sewing
