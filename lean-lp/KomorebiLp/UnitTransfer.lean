import KomorebiLp.HalfLineResult
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The weighted change of variables from the unit interval to the half-line. -/

namespace KomorebiLp.UnitTransfer

open Set MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private noncomputable def f (x : ℝ) : ℝ := x / (1 + x)
private noncomputable def g (y : ℝ) : ℝ := y / (1 - y)
private noncomputable def jac (x : ℝ) : ℝ := ((1 + x) ^ 2)⁻¹

private theorem f_mem {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : f x ∈ Ioo (0 : ℝ) 1 := by
  have hx' : 0 < x := hx
  have ha : 0 < 1 + x := by linarith
  exact ⟨div_pos hx' ha, (div_lt_one ha).mpr (by linarith)⟩

private theorem g_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : g y ∈ Ioi (0 : ℝ) := by
  exact div_pos hy.1 (sub_pos.mpr hy.2)

private theorem g_f {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : g (f x) = x := by
  have hx' : 0 < x := hx
  have ha : 1 + x ≠ 0 := by linarith
  have hb : 1 - f x ≠ 0 := (sub_pos.mpr (f_mem hx).2).ne'
  unfold f at hb
  unfold g f
  field_simp; ring

private theorem f_g {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : f (g y) = y := by
  have ha : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hg : 0 < g y := g_mem hy
  have hb : 1 + g y ≠ 0 := by linarith
  unfold g at hb
  unfold f g
  field_simp; ring

private theorem f_image : f '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact f_mem hx
  · intro hy
    exact ⟨g y, g_mem hy, f_g hy⟩

private theorem jac_nonneg (x : ℝ) : 0 ≤ jac x := inv_nonneg.mpr (sq_nonneg _)

private theorem jac_pos {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : 0 < jac x := by
  have hx' : 0 < x := hx
  exact inv_pos.mpr (sq_pos_of_pos (by linarith))

private theorem f_deriv {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt f (jac x) x := by
  have hx' : 0 < x := hx
  convert (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) (by dsimp; linarith) using 1
  · rfl
  · simp only [jac, id_eq, one_mul, mul_one]
    rw [show 1 + x - x = 1 by ring, one_div]

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)

private noncomputable def weight (p : ℝ≥0∞) (x : ℝ) : ℝ := jac x ^ (1 / p.toReal)

private noncomputable def pull (p : ℝ≥0∞) (u : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  (weight p x : 𝕜) • u (f x)

omit [Fact (1 ≤ p)] in
private theorem pull_meas {u : ℝ → 𝕜} (hu : StronglyMeasurable u) :
    StronglyMeasurable (pull p u) := by
  apply Measurable.stronglyMeasurable
  unfold pull weight jac f
  fun_prop

include hp in
private theorem weight_pow (x : ℝ) :
    ‖(weight p x : 𝕜)‖ₑ ^ p.toReal = ENNReal.ofReal (jac x) := by
  rw [← ofReal_norm, RCLike.norm_ofReal, weight, abs_of_nonneg (Real.rpow_nonneg (jac_nonneg x) _)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (jac_nonneg x) (by positivity), ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (p.toReal_pos_iff_ne_top.mpr hp).ne', ENNReal.rpow_one]

include hp in
private theorem pull_eLpNorm {u : ℝ → 𝕜} (hu : StronglyMeasurable u) :
    eLpNorm (pull p u) p (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hp₀ : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (pull_meas hu).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hu.aestronglyMeasurable]
  congr 1
  have hinj : InjOn f (Ioi (0 : ℝ)) := fun x hx y hy he => by
    simpa only [g_f hx, g_f hy] using congrArg g he
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x hx => (f_deriv hx).hasDerivWithinAt) hinj (fun y => ‖u y‖ₑ ^ p.toReal)
  rw [f_image] at h
  rw [h]
  apply lintegral_congr
  intro x
  rw [pull, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), weight_pow hp, abs_of_nonneg (jac_nonneg x)]

include hp in
private theorem pull_mem {u : ℝ → 𝕜} (hu : StronglyMeasurable u)
    (h : MemLp u p (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (pull p u) p (volume.restrict (Ioi (0 : ℝ))) := by
  change eLpNorm (pull p u) p (volume.restrict (Ioi (0 : ℝ))) < ∞
  rw [pull_eLpNorm hp hu]
  exact h

include hp in
private theorem pull_congr {u v : ℝ → 𝕜} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    pull p u =ᵐ[volume.restrict (Ioi (0 : ℝ))] pull p v := by
  have hp₀ : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hsub := hu.sub hv
  have hu0 : (u - v) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [h] with y hy
    simp [hy]
  have hzero : eLpNorm (pull p (u - v)) p (volume.restrict (Ioi (0 : ℝ))) = 0 := by
    rw [pull_eLpNorm hp hsub]
    exact (eLpNorm_eq_zero_iff hp₀).mpr hu0
  have hzero' := (eLpNorm_eq_zero_iff hp₀).mp hzero
  filter_upwards [hzero'] with x hx
  exact sub_eq_zero.mp (by simpa only [pull, Pi.sub_apply, Pi.zero_apply, smul_sub] using hx)

private noncomputable def pullLp (u : UnitLp 𝕜 p) : HalfLineLp 𝕜 p :=
  (pull_mem hp (Lp.stronglyMeasurable u) (Lp.memLp u)).toLp (pull p u)

private theorem pullLp_ae (u : UnitLp 𝕜 p) :
    pullLp hp u =ᵐ[volume.restrict (Ioi (0 : ℝ))] pull p u :=
  MemLp.coeFn_toLp (pull_mem hp (Lp.stronglyMeasurable u) (Lp.memLp u))

noncomputable def toHalfLine : UnitLp 𝕜 p →ₗᵢ[𝕜] HalfLineLp 𝕜 p where
  toFun := pullLp hp
  map_add' u v := by
    apply Lp.ext
    filter_upwards [pullLp_ae hp (u + v), Lp.coeFn_add (pullLp hp u) (pullLp hp v),
      pullLp_ae hp u, pullLp_ae hp v,
      pull_congr hp (Lp.stronglyMeasurable (u + v)) ((Lp.stronglyMeasurable u).add (Lp.stronglyMeasurable v))
        (Lp.coeFn_add u v)] with x h₁ h₂ h₃ h₄ h₅ using
      calc
        _ = pull p (⇑u + ⇑v) x := h₁.trans h₅
        _ = pull p u x + pull p v x := smul_add _ _ _
        _ = _ := (congrArg₂ (· + ·) h₃.symm h₄.symm).trans h₂.symm
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [pullLp_ae hp (c • u), Lp.coeFn_smul c (pullLp hp u), pullLp_ae hp u,
      pull_congr hp (Lp.stronglyMeasurable (c • u)) ((Lp.stronglyMeasurable u).const_smul c) (Lp.coeFn_smul c u)]
      with x h₁ h₂ h₃ h₄ using
      calc
        _ = pull p (c • ⇑u) x := h₁.trans h₄
        _ = c • pull p u x := smul_comm (weight p x : 𝕜) c (u (f x))
        _ = _ := (congrArg (c • ·) h₃.symm).trans h₂.symm
  norm_map' u := by
    change ‖pullLp hp u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (pullLp_ae hp u), pull_eLpNorm hp (Lp.stronglyMeasurable u)]

theorem toHalfLine_surjective : Function.Surjective (toHalfLine (𝕜 := 𝕜) hp) := by
  intro v
  let u (y : ℝ) : 𝕜 := (weight p (g y) : 𝕜)⁻¹ • v (g y)
  have hu : StronglyMeasurable u := by
    apply Measurable.stronglyMeasurable
    unfold u weight jac g
    fun_prop
  have he : pull p u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hw : (weight p x : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (jac_pos hx) (1 / p.toReal)).ne'
    change (weight p x : 𝕜) • ((weight p (g (f x)) : 𝕜)⁻¹ • v (g (f x))) = v x
    rw [g_f hx, smul_smul, mul_inv_cancel₀ hw, one_smul]
  have hmem : MemLp u p (volume.restrict (Ioo (0 : ℝ) 1)) := by
    change eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1)) < ∞
    rw [← pull_eLpNorm hp hu, eLpNorm_congr_ae he]
    exact Lp.memLp v
  refine ⟨hmem.toLp u, Lp.ext ?_⟩
  exact (pullLp_ae hp (hmem.toLp u)).trans
    ((pull_congr hp (Lp.stronglyMeasurable (hmem.toLp u)) hu (MemLp.coeFn_toLp hmem)).trans he)

noncomputable def equiv : UnitLp 𝕜 p ≃ₗᵢ[𝕜] HalfLineLp 𝕜 p :=
  LinearIsometryEquiv.ofSurjective (toHalfLine hp) (toHalfLine_surjective hp)

theorem noInvariant_conjugate {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E)
    (hA : Limit.NoInvariant A) : Limit.NoInvariant (DyadicWiring.conjugate e A) := by
  intro M hM hInv
  let N := M.comap e.toLinearEquiv.toLinearMap
  have hN : IsClosed (N : Set E) := hM.preimage e.continuous
  have hNInv : ∀ x ∈ N, A x ∈ N := by
    intro x hx
    change e (A x) ∈ M
    have H := hInv (e x) hx
    rwa [DyadicWiring.conjugate_apply, e.symm_apply_apply] at H
  rcases hA N hN hNInv with he | he
  · left
    apply M.eq_bot_iff.mpr
    intro y hy
    have h : e.symm y ∈ N := by change e (e.symm y) ∈ M; simpa only [e.apply_symm_apply] using hy
    rw [he, Submodule.mem_bot] at h
    exact e.symm.map_eq_zero_iff.mp h
  · right
    apply Submodule.eq_top_iff'.mpr
    intro y
    have h : e.symm y ∈ N := by rw [he]; exact Submodule.mem_top
    change e (e.symm y) ∈ M at h
    rwa [e.apply_symm_apply] at h

include hp in
theorem exists_operator : LpConclusion 𝕜 p := by
  obtain ⟨A, hnorm, hradius, hInv⟩ := HalfLineResult.exists_operator (𝕜 := 𝕜) hp
  let e := (equiv (𝕜 := 𝕜) hp).symm
  let T := DyadicWiring.conjugate e A
  have hn : ‖T‖ ≤ 1 := (DyadicWiring.norm_conjugate e A).trans_le hnorm
  have hr : spectralRadius 𝕜 T = 0 := by
    rw [spectralRadius_eq_of_unital,
      show spectrum 𝕜 T = spectrum 𝕜 A from AlgEquiv.spectrum_eq (DyadicWiring.conjugate e) A,
      ← spectralRadius_eq_of_unital]
    exact hradius
  exact ⟨T, hn, hr, noInvariant_conjugate e A hInv⟩

end KomorebiLp.UnitTransfer

namespace KomorebiLp

/-- The individual-space theorem on real and complex Lebesgue spaces. -/
theorem all_finite_lp : AllFiniteLpConclusion := by
  constructor <;> intro p hp hfin
  · let : Fact (1 ≤ p) := ⟨hp⟩
    exact UnitTransfer.exists_operator (𝕜 := ℝ) hfin.ne
  · let : Fact (1 ≤ p) := ⟨hp⟩
    exact UnitTransfer.exists_operator (𝕜 := ℂ) hfin.ne

end KomorebiLp
