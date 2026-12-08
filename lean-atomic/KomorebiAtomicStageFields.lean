import KomorebiAtomicEndpointFields
import TransitiveOperators.SeqSpace.StepLemmas

/-! Order-two cutoff field estimates. The two field constructions adapt
Lin's Apache-2.0 SeqSpace/StepLemmas.lean on the pinned revision.
The old-field tolerance here is fixed before the choice of the next frame. -/

open Polynomial
open scoped ENNReal NNReal Topology

namespace KomorebiAtomic

open TransitiveOperators

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {a w : ℝ}

/-- A bounded-support Lipschitz field of order-two polynomial actions. -/
structure OrderTwoField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : E →L[ℂ] E) (P : E → (E →L[ℂ] E)) : Prop where
  mem : ∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ P z = aeval t f
  lip : ∃ L : ℝ≥0, LipschitzWith L P
  supp : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → P z = 0

theorem OrderTwoField.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : E →L[ℂ] E) : OrderTwoField t fun _ => 0 :=
  ⟨fun _ => ⟨0, by simp, by simp, by simp⟩, ⟨0, LipschitzWith.const 0⟩, ⟨0, fun _ _ => rfl⟩⟩

theorem OrderTwoField.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E →L[ℂ] E} {P Q : E → (E →L[ℂ] E)}
    (hP : OrderTwoField t P) (hQ : OrderTwoField t Q) : OrderTwoField t (fun z => P z + Q z) := by
  obtain ⟨LP, hlP⟩ := hP.lip
  obtain ⟨LQ, hlQ⟩ := hQ.lip
  obtain ⟨RP, hrP⟩ := hP.supp
  obtain ⟨RQ, hrQ⟩ := hQ.supp
  refine ⟨?_, ⟨LP + LQ, hlP.add hlQ⟩, ⟨max RP RQ, ?_⟩⟩
  · intro z
    obtain ⟨f, h0, h1, hf⟩ := hP.mem z
    obtain ⟨g, j0, j1, hg⟩ := hQ.mem z
    exact ⟨f + g, by simp [h0, j0], by simp [h1, j1], by rw [map_add, hf, hg]⟩
  · intro z hz
    simp [hrP z ((le_max_left _ _).trans hz), hrQ z ((le_max_right _ _).trans hz)]

/-- Lift old fields with an error tolerance uniform across all charts
satisfying the prescribed comparison bounds. -/
theorem exists_uniform_oldField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ha0 : 0 < a) (ha1 : a < 1)
    {t : E →L[ℂ] E} {G : E ≃L[ℂ] E} {P : E → (E →L[ℂ] E)} (hP : OrderTwoField t P)
    {Pbd C : ℝ} (hPbd0 : 0 ≤ Pbd) (hPbd : ∀ z y, ‖G (P z y)‖ ≤ Pbd * ‖G y‖)
    (hC : 0 ≤ C) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (G' : F ≃L[ℂ] F)
      (S : SeqStep p a w E M F (fun z => ‖G z‖) (fun z => ‖G' z‖)),
      (∀ x, ‖G' x‖ ≤ C * ‖x‖) → (∀ x, ‖x‖ ≤ C * ‖G' x‖) →
      (∀ x, ‖S.fst x‖ ≤ C * ‖x‖) → (∀ x, ‖S.lst x‖ ≤ C * ‖x‖) →
      (∀ u c v, ‖S.tri u c v‖ ≤ C * (‖u‖ + ‖c‖ + ‖v‖)) →
      ∀ (t' : F →L[ℂ] F) (Λ : (E →L[ℂ] E) × (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] F)),
      (∀ f g : ℂ[X], f.coeff 0 = 0 → f.coeff 1 = 0 → g.coeff 0 = 0 → g.coeff 1 = 0 →
        (∃ h : ℂ[X], h.coeff 0 = 0 ∧ h.coeff 1 = 0 ∧
          Λ (aeval t f, aeval t g) = aeval t' h) ∧
        ‖Λ (aeval t f, aeval t g) - S.diag (aeval t f) 0 (aeval t g)‖ ≤
          η * (‖aeval t f‖ + ‖aeval t g‖)) →
      ∃ Q : F → (F →L[ℂ] F), OrderTwoField t' Q ∧
        (∀ z y, ‖G' (Q z y)‖ ≤ (Pbd + ε) * ‖G' y‖) ∧
        (∀ z, ‖z‖ ≤ ρ → ‖Q z z - S.dmap (fun y => P y y) z‖ ≤ ε) ∧
        ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
          ‖G' (S.dmap (fun y => P y y) z - S.dmap (fun y => P y y) z')‖ + ε * ‖G' (z - z')‖ := by
  /- The constants of `P`: Lipschitz constant, support radius, bound. -/
  obtain ⟨LP, hLP⟩ := hP.lip
  obtain ⟨RP, hRP⟩ := hP.supp
  choose fP hfP0 hfP1 hfP using hP.mem
  have hPlip : ∀ u u', ‖P u - P u'‖ ≤ LP * ‖u - u'‖ := fun u u' => by
    have h := hLP.dist_le_mul u u'
    rwa [dist_eq_norm, dist_eq_norm] at h
  obtain ⟨MP, hMP⟩ : ∃ x : ℝ, x = ‖P 0‖ + LP * |RP| := ⟨_, rfl⟩
  have hPM : ∀ z, ‖P z‖ ≤ MP := fun z =>
    hMP ▸ StepAn.norm_le_of_lipschitzWith_of_supp hLP hRP z
  have hMP0 : 0 ≤ MP := (norm_nonneg _).trans (hPM 0)
  have hPzz : ∀ y, ‖P y y‖ ≤ MP * |RP| := fun y => by
    by_cases hy : RP ≤ ‖y‖
    · rw [hRP y hy, zero_apply, norm_zero]
      positivity
    · exact ((P y).le_opNorm y).trans
        (mul_le_mul (hPM y) ((not_le.1 hy).le.trans (le_abs_self _)) (norm_nonneg _) hMP0)
  let cG := C
  let cGi := C
  let cf := C
  let cl := C
  let CT := C
  have hcG0 : 0 ≤ cG := hC
  have hcGi0 : 0 ≤ cGi := hC
  have hcf0 : 0 ≤ cf := hC
  have hcl0 : 0 ≤ cl := hC
  have hCT0 : 0 ≤ CT := hC
  obtain ⟨MDF, hMDF⟩ : ∃ x : ℝ, x = cG * (CT * (2 * (MP * |RP|))) := ⟨_, rfl⟩
  have hMDF0 : 0 ≤ MDF := hMDF ▸ by positivity
  /- The cutoff: radius `R₁ ≥ ρ`, width `Lψ`, chosen before `η`. -/
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℝ, x = max ρ 0 := ⟨_, rfl⟩
  have hR₁0 : 0 ≤ R₁ := hR₁ ▸ le_max_right _ _
  have hρR₁ : ρ ≤ R₁ := hR₁ ▸ le_max_left _ _
  obtain ⟨Lψ, hLψ⟩ : ∃ x : ℝ, x = 2 * MDF * cGi / ε + 1 := ⟨_, rfl⟩
  have hLψ0 : 0 < Lψ := hLψ ▸ by positivity
  have hA : Lψ⁻¹ * MDF * cGi ≤ ε / 2 := by
    have hε' : ε ≠ 0 := hε.ne'
    rw [mul_assoc, inv_mul_le_iff₀ hLψ0, hLψ]
    have h : (2 * MDF * cGi / ε + 1) * (ε / 2) = MDF * cGi + ε / 2 := by
      field_simp
    rw [h]
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ x : ℝ,
      x = 2 * MP + LP * (cf + cl) * (R₁ + Lψ) + 2 * MP * (R₁ + Lψ) * Lψ⁻¹ := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := hc₀ ▸ by positivity
  obtain ⟨K, hK⟩ : ∃ x : ℝ,
      x = 1 + 2 * (cG * cGi * c₀) + 2 * (MP * cG * cGi) + 2 * (MP * R₁) := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  refine ⟨ε / K, div_pos hε hK0, ?_⟩
  intro M F _ _ _ _ _ _ G' S hGle hGile hfst hlst hCT t' Λ hΛ
  have hDF : ∀ z, ‖G' (S.dmap (fun y => P y y) z)‖ ≤ MDF := fun z => by
    rw [hMDF]
    refine (hGle _).trans (mul_le_mul_of_nonneg_left ?_ hcG0)
    simp only [SeqStep.dmap]
    refine (hCT _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hCT0)
    rw [norm_zero, add_zero]
    linarith [hPzz (S.fst z), hPzz (S.lst z)]
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = ε / K := ⟨_, rfl⟩
  rw [← hη] at hΛ
  have hη0 : 0 < η := hη ▸ div_pos hε hK0
  have hkey : η + 2 * (η * (cG * cGi * c₀)) + 2 * (η * (MP * cG * cGi)) +
      2 * (η * (MP * R₁)) = ε := by
    calc _ = η * (1 + 2 * (cG * cGi * c₀) + 2 * (MP * cG * cGi) + 2 * (MP * R₁)) := by ring
      _ = ε := by rw [← hK, hη, div_mul_cancel₀ ε hK0.ne']
  have hn1 : 0 ≤ η * (cG * cGi * c₀) := by positivity
  have hn2 : 0 ≤ η * (MP * cG * cGi) := by positivity
  have hn3 : 0 ≤ η * (MP * R₁) := by positivity
  /- The error of the lift. -/
  obtain ⟨Er, hEr⟩ : ∃ Er : F → (F →L[ℂ] F),
      Er = fun z => Λ (P (S.fst z), P (S.lst z)) - S.diag (P (S.fst z)) 0 (P (S.lst z)) :=
    ⟨_, rfl⟩
  have hErz : ∀ z, Er z = Λ (P (S.fst z), P (S.lst z)) - S.diag (P (S.fst z)) 0 (P (S.lst z)) :=
    fun z => by rw [hEr]
  have hΛz : ∀ z, Λ (P (S.fst z), P (S.lst z)) = S.diag (P (S.fst z)) 0 (P (S.lst z)) + Er z :=
    fun z => by rw [hErz]; abel
  have hDz : ∀ z, S.diag (P (S.fst z)) 0 (P (S.lst z)) z = S.dmap (fun y => P y y) z :=
    fun z => by rw [S.diag_apply, zero_apply]; rfl
  have hErM : ∀ z, ‖Er z‖ ≤ 2 * η * MP := fun z => by
    have h := (hΛ (fP (S.fst z)) (fP (S.lst z)) (hfP0 _) (hfP1 _) (hfP0 _) (hfP1 _)).2
    simp only [← hfP] at h
    rw [hErz]
    calc _ ≤ η * (‖P (S.fst z)‖ + ‖P (S.lst z)‖) := h
      _ ≤ η * (MP + MP) := by gcongr <;> exact hPM _
      _ = 2 * η * MP := by ring
  have hErD : ∀ z z', ‖Er z - Er z'‖ ≤ η * (LP * (cf + cl)) * ‖z - z'‖ := fun z z' => by
    have h := (hΛ (fP (S.fst z) - fP (S.fst z')) (fP (S.lst z) - fP (S.lst z'))
      (by simp [coeff_sub, hfP0]) (by simp [coeff_sub, hfP1])
      (by simp [coeff_sub, hfP0]) (by simp [coeff_sub, hfP1])).2
    simp only [map_sub, ← hfP] at h
    have hd' : S.diag (P (S.fst z) - P (S.fst z')) 0 (P (S.lst z) - P (S.lst z')) =
        S.diag (P (S.fst z)) 0 (P (S.lst z)) - S.diag (P (S.fst z')) 0 (P (S.lst z')) := by
      rw [S.diag_sub, sub_zero]
    have hl' : Λ (P (S.fst z) - P (S.fst z'), P (S.lst z) - P (S.lst z')) =
        Λ (P (S.fst z), P (S.lst z)) - Λ (P (S.fst z'), P (S.lst z')) := by
      rw [← map_sub, Prod.mk_sub_mk]
    rw [hl', hd'] at h
    rw [hErz, hErz]
    calc _ = ‖(Λ (P (S.fst z), P (S.lst z)) - Λ (P (S.fst z'), P (S.lst z'))) -
          (S.diag (P (S.fst z)) 0 (P (S.lst z)) - S.diag (P (S.fst z')) 0 (P (S.lst z')))‖ := by
          congr 1
          abel
      _ ≤ η * (‖P (S.fst z) - P (S.fst z')‖ + ‖P (S.lst z) - P (S.lst z')‖) := h
      _ ≤ η * (LP * (cf * ‖z - z'‖) + LP * (cl * ‖z - z'‖)) := by
          gcongr
          · exact (hPlip _ _).trans (by rw [← S.fst_sub]; gcongr; exact hfst _)
          · exact (hPlip _ _).trans (by rw [← S.lst_sub]; gcongr; exact hlst _)
      _ = η * (LP * (cf + cl)) * ‖z - z'‖ := by ring
  /- The cutoff `ψ`. -/
  obtain ⟨ψ, hψ⟩ : ∃ ψ : F → ℝ, ψ = StepAn.radCut R₁ Lψ := ⟨_, rfl⟩
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => hψ ▸ StepAn.radCut_nonneg _ _ z
  have hψ1 : ∀ z, ψ z ≤ 1 := fun z => hψ ▸ StepAn.radCut_le_one _ _ z
  have hψd : ∀ z z', |ψ z - ψ z'| ≤ Lψ⁻¹ * ‖z - z'‖ := fun z z' =>
    hψ ▸ StepAn.abs_radCut_sub_le hLψ0 z z'
  have hψR : ∀ z, R₁ + Lψ ≤ ‖z‖ → ψ z = 0 := fun z hz => hψ ▸ StepAn.radCut_eq_zero hLψ0 hz
  have hψ1' : ∀ z, ‖z‖ ≤ R₁ → ψ z = 1 := fun z hz => hψ ▸ StepAn.radCut_eq_one hLψ0 hz
  have hψlip : LipschitzWith (Real.toNNReal Lψ⁻¹) ψ := by
    rw [hψ]
    exact StepAn.lipschitzWith_radCut hLψ0
  /- `ψ Er` is `η c₀`-Lipschitz along the diagonal. -/
  have hΦ1 : ∀ z z', ‖z'‖ ≤ ‖z‖ →
      ‖(ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z'‖ ≤ η * c₀ * ‖z - z'‖ := by
    intro z z' hzz
    by_cases hR : R₁ + Lψ ≤ ‖z'‖
    · rw [hψR z (hR.trans hzz), hψR z' hR, Complex.ofReal_zero, zero_smul, zero_smul, sub_zero,
        norm_zero]
      positivity
    · have hz'R : ‖z'‖ ≤ R₁ + Lψ := (not_le.1 hR).le
      have heq : (ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z' = (ψ z : ℂ) • Er z (z - z') +
          (ψ z : ℂ) • (Er z - Er z') z' + ((ψ z - ψ z' : ℝ) : ℂ) • Er z' z' := by
        rw [map_sub, sub_apply, Complex.ofReal_sub, sub_smul, smul_sub,
          smul_sub]
        abel
      rw [heq]
      calc _ ≤ ‖(ψ z : ℂ) • Er z (z - z')‖ + ‖(ψ z : ℂ) • (Er z - Er z') z'‖ +
            ‖((ψ z - ψ z' : ℝ) : ℂ) • Er z' z'‖ := norm_add₃_le
        _ ≤ 1 * (2 * η * MP * ‖z - z'‖) +
            1 * (η * (LP * (cf + cl)) * ‖z - z'‖ * (R₁ + Lψ)) +
            Lψ⁻¹ * ‖z - z'‖ * (2 * η * MP * (R₁ + Lψ)) := by
          gcongr ?_ + ?_ + ?_
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]
            exact mul_le_mul (hψ1 z) (((Er z).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hErM z) (norm_nonneg _))) (norm_nonneg _) zero_le_one
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]
            exact mul_le_mul (hψ1 z) (((Er z - Er z').le_opNorm _).trans
              (mul_le_mul (hErD z z') hz'R (norm_nonneg _) (by positivity))) (norm_nonneg _)
              zero_le_one
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hψd z z') (((Er z').le_opNorm _).trans
              (mul_le_mul (hErM z') hz'R (norm_nonneg _) (by positivity))) (norm_nonneg _)
              (by positivity)
        _ = η * c₀ * ‖z - z'‖ := by rw [hc₀]; ring
  have hΦ : ∀ z z', ‖(ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z'‖ ≤ η * c₀ * ‖z - z'‖ := by
    intro z z'
    rcases le_total ‖z'‖ ‖z‖ with h | h
    · exact hΦ1 z z' h
    · rw [norm_sub_rev, norm_sub_rev z z']
      exact hΦ1 z' z h
  /- The field `Q z = ψ(z) Λ(P(u), P(v))`. -/
  have hQzz : ∀ z, ((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) z =
      (ψ z : ℂ) • S.dmap (fun y => P y y) z + (ψ z : ℂ) • Er z z := fun z => by
    rw [smul_apply, hΛz, add_apply, hDz, smul_add]
  refine ⟨fun z => (ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z)), ⟨fun z => ?_, ?_, ?_⟩,
    fun z y => ?_, fun z hz => ?_, fun z z' => ?_⟩
  · obtain ⟨h, hh0, hh1, hh⟩ := (hΛ (fP (S.fst z)) (fP (S.lst z)) (hfP0 _) (hfP1 _) (hfP0 _) (hfP1 _)).1
    refine ⟨(ψ z : ℂ) • h, by simp [hh0], by simp [hh1], ?_⟩
    rw [map_smul, ← hh, ← hfP, ← hfP]
  · let Λc := LinearMap.toContinuousLinearMap Λ
    have hFlip : LipschitzWith (‖Λc‖₊ * max (LP * ‖S.fstL‖₊) (LP * ‖S.lstL‖₊))
        fun z => Λ (P (S.fst z), P (S.lst z)) :=
      Λc.lipschitzWith.comp ((hLP.comp S.fstL.lipschitzWith).prodMk
        (hLP.comp S.lstL.lipschitzWith))
    have hFM : ∀ z, ‖Λ (P (S.fst z), P (S.lst z))‖ ≤ ‖Λc‖ * MP := fun z => by
      refine (Λc.le_opNorm (P (S.fst z), P (S.lst z))).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def]
      exact max_le (hPM _) (hPM _)
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul hψlip hFlip
      (fun z => by rw [abs_of_nonneg (hψ0 z)]; exact hψ1 z) hFM⟩
  · refine ⟨R₁ + Lψ, fun z hz => ?_⟩
    show (ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z)) = 0
    rw [hψR z hz, Complex.ofReal_zero]
    exact zero_smul ℂ (Λ (P (S.fst z), P (S.lst z)))
  · have hDy : ‖G' (S.diag (P (S.fst z)) 0 (P (S.lst z)) y)‖ ≤ Pbd * ‖G' y‖ :=
      StepAn.ny_diag_le S ha0.le ha1.le (fun _ => norm_nonneg _) hPbd0 (hPbd _) (hPbd _)
        (by rw [norm_zero]; exact hPbd0) y
    have hEy : ‖G' (Er z y)‖ ≤ 2 * η * MP * cG * cGi * ‖G' y‖ := by
      calc ‖G' (Er z y)‖ ≤ cG * ‖Er z y‖ := hGle _
        _ ≤ cG * (2 * η * MP * (cGi * ‖G' y‖)) := by
            gcongr
            exact ((Er z).le_opNorm y).trans
              (mul_le_mul (hErM z) (hGile y) (norm_nonneg _) (by positivity))
        _ = 2 * η * MP * cG * cGi * ‖G' y‖ := by ring
    show ‖G' (((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) y)‖ ≤ (Pbd + ε) * ‖G' y‖
    rw [smul_apply, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hψ0 z), hΛz, add_apply, map_add]
    have hsum : ‖G' (S.diag (P (S.fst z)) 0 (P (S.lst z)) y) + G' (Er z y)‖ ≤
        (Pbd + 2 * η * MP * cG * cGi) * ‖G' y‖ := by
      refine (norm_add_le _ _).trans ?_
      linarith
    have hnn : 0 ≤ (Pbd + 2 * η * MP * cG * cGi) * ‖G' y‖ := by positivity
    calc ψ z * ‖G' (S.diag (P (S.fst z)) 0 (P (S.lst z)) y) + G' (Er z y)‖
        ≤ 1 * ((Pbd + 2 * η * MP * cG * cGi) * ‖G' y‖) :=
          mul_le_mul (hψ1 z) hsum (norm_nonneg _) zero_le_one
      _ ≤ (Pbd + ε) * ‖G' y‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hz1 : ψ z = 1 := hψ1' z (hz.trans hρR₁)
    show ‖((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) z - S.dmap (fun y => P y y) z‖ ≤ ε
    rw [hQzz, hz1, Complex.ofReal_one, one_smul, one_smul, add_sub_cancel_left]
    calc ‖Er z z‖ ≤ ‖Er z‖ * ‖z‖ := (Er z).le_opNorm z
      _ ≤ 2 * η * MP * R₁ :=
          mul_le_mul (hErM z) (hz.trans hρR₁) (norm_nonneg _) (by positivity)
      _ ≤ ε := by linarith
  · show ‖G' (((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) z -
        ((ψ z' : ℂ) • Λ (P (S.fst z'), P (S.lst z'))) z')‖ ≤ _
    rw [hQzz, hQzz]
    obtain ⟨DF, hDFdef⟩ : ∃ F, F = S.dmap (fun y => P y y) := ⟨_, rfl⟩
    rw [← hDFdef]
    have hDF' : ∀ z, ‖G' (DF z)‖ ≤ MDF := fun z => hDFdef ▸ hDF z
    have hsplit : (ψ z : ℂ) • DF z + (ψ z : ℂ) • Er z z - ((ψ z' : ℂ) • DF z' +
        (ψ z' : ℂ) • Er z' z') = (ψ z : ℂ) • (DF z - DF z') + ((ψ z - ψ z' : ℝ) : ℂ) • DF z' +
        ((ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z') := by
      rw [Complex.ofReal_sub, sub_smul, smul_sub]
      abel
    rw [hsplit, map_add, map_add]
    calc _ ≤ ‖G' ((ψ z : ℂ) • (DF z - DF z'))‖ + ‖G' (((ψ z - ψ z' : ℝ) : ℂ) • DF z')‖ +
          ‖G' ((ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z')‖ := norm_add₃_le
      _ ≤ ‖G' (DF z - DF z')‖ + Lψ⁻¹ * ‖z - z'‖ * MDF + cG * (η * c₀ * ‖z - z'‖) := by
          gcongr ?_ + ?_ + ?_
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]
            exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 z)
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hψd z z') (hDF' z') (norm_nonneg _) (by positivity)
          · exact (hGle _).trans (mul_le_mul_of_nonneg_left (hΦ z z') hcG0)
      _ ≤ ‖G' (DF z - DF z')‖ + ε * ‖G' (z - z')‖ := by
          have hcoef : 0 ≤ Lψ⁻¹ * MDF + cG * (η * c₀) := by positivity
          have h2 : (Lψ⁻¹ * MDF + cG * (η * c₀)) * ‖z - z'‖ ≤
              (Lψ⁻¹ * MDF + cG * (η * c₀)) * (cGi * ‖G' (z - z')‖) :=
            mul_le_mul_of_nonneg_left (hGile _) hcoef
          have h3 : (Lψ⁻¹ * MDF * cGi + cG * cGi * η * c₀) * ‖G' (z - z')‖ ≤
              ε * ‖G' (z - z')‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          nlinarith [h2, h3]


variable {d d' : ℕ} {G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)}
  {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}

/-- Construct the new weighted target field in the order-two ideal. -/
theorem exists_orderTwo_newField
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (S : SeqStep p a w (FinLp p (Fin d)) M (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (j : ℕ)
    {t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')} (ht' : IsNilpotent t')
    (hcyc : ∃ e, Submodule.span ℂ (Set.range fun j : ℕ => (t' ^ j) e) = ⊤)
    (hfirst : ∀ z, S.fst z ≠ 0 →
      z ∉ LinearMap.range ((t' ^ (j + 1) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    (hlast : ∀ v, S.tri 0 0 v ∈
      LinearMap.range ((t' ^ (2 * j + 2) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    {rd : FinLp p (Fin d) → ℝ} {C : ℝ} (hrd : ∀ u u', |rd u - rd u'| ≤ C * ‖G (u - u')‖)
    (hrd0 : rd 0 = 0) (c : ℝ) (v₀ : FinLp p (Fin d)) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), OrderTwoField t' Q ∧
      (∃ Mq : ℝ, ∀ z y, ‖G' (Q z y)‖ ≤ Mq * ‖G' y‖) ∧
      (∀ z, ‖z‖ ≤ ρ → ‖Q z z - ((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀‖ ≤ ε) ∧
      ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
        ‖G' (((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀ -
          ((c * cutoff (rd (S.fst z')) : ℝ) : ℂ) • S.tri 0 0 v₀)‖ + ε * ‖G' (z - z')‖ := by
  /- The norms of `G'` and `G'⁻¹`. -/
  obtain ⟨cG, hcG⟩ : ∃ x : ℝ, x = ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ :=
    ⟨_, rfl⟩
  obtain ⟨cGi, hcGi⟩ : ∃ x : ℝ, x = ‖(G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ :=
    ⟨_, rfl⟩
  have hcG0 : 0 ≤ cG := hcG ▸ norm_nonneg _
  have hcGi0 : 0 ≤ cGi := hcGi ▸ norm_nonneg _
  have hGle : ∀ x, ‖G' x‖ ≤ cG * ‖x‖ := fun x => hcG ▸ StepAn.norm_cle_le G' x
  have hGile : ∀ x, ‖x‖ ≤ cGi * ‖G' x‖ := fun x => hcGi ▸ StepAn.norm_le_cle_symm G' x
  /- The reading of the first slot is Lipschitz. -/
  obtain ⟨Krd, hKrd⟩ : ∃ x : ℝ,
      x = |C| * (‖(G : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))‖ * ‖S.fstL‖) := ⟨_, rfl⟩
  have hrdlip : ∀ z z', |rd (S.fst z) - rd (S.fst z')| ≤ Krd * ‖z - z'‖ := fun z z' => by
    calc |rd (S.fst z) - rd (S.fst z')| ≤ C * ‖G (S.fst z - S.fst z')‖ := hrd _ _
      _ ≤ |C| * ‖G (S.fst z - S.fst z')‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * (‖(G : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))‖ * (‖S.fstL‖ * ‖z - z'‖)) := by
          gcongr
          rw [← S.fst_sub, ← S.fstL_apply]
          exact (StepAn.norm_cle_le G _).trans (by gcongr; exact S.fstL.le_opNorm _)
      _ = Krd * ‖z - z'‖ := by rw [hKrd]; ring
  have hrdcont : Continuous fun z => rd (S.fst z) :=
    (LipschitzWith.of_dist_le' (K := Krd) fun z z' => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hrdlip z z').continuous
  /- The target `H₀ z = c φ(rd(u)) (0, 0, v₀)`. -/
  obtain ⟨g, hg⟩ : ∃ g : FinLp p (Fin d') → ℝ, g = fun z => c * cutoff (rd (S.fst z)) :=
    ⟨_, rfl⟩
  have hgz : ∀ z, g z = c * cutoff (rd (S.fst z)) := fun z => by rw [hg]
  have hgM : ∀ z, |g z| ≤ |c| := fun z => by
    rw [hgz, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg c) (cutoff_le_one _)
  have hglip : LipschitzWith (Real.toNNReal (|c| * (2 * Krd))) g := by
    refine LipschitzWith.of_dist_le' fun z z' => ?_
    rw [Real.dist_eq, dist_eq_norm, hgz, hgz, ← mul_sub, abs_mul]
    calc |c| * |cutoff (rd (S.fst z)) - cutoff (rd (S.fst z'))|
        ≤ |c| * (2 * (Krd * ‖z - z'‖)) := by
          gcongr
          exact (abs_cutoff_sub_le _ _).trans (by gcongr; exact hrdlip z z')
      _ = |c| * (2 * Krd) * ‖z - z'‖ := by ring
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : FinLp p (Fin d') → FinLp p (Fin d'),
      H₀ = fun z => ((g z : ℝ) : ℂ) • S.tri 0 0 v₀ := ⟨_, rfl⟩
  have hH₀g : ∀ z, H₀ z = ((g z : ℝ) : ℂ) • S.tri 0 0 v₀ := fun z => by rw [hH₀]
  have hH₀z : ∀ z, H₀ z = ((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀ := fun z => by
    rw [hH₀g, hgz]
  obtain ⟨LH₀, hH₀lip⟩ : ∃ L, LipschitzWith L H₀ := by
    rw [hH₀]
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul hglip (LipschitzWith.const (S.tri 0 0 v₀)) hgM
      fun _ => le_rfl⟩
  have hH₀M : ∀ z, ‖H₀ z‖ ≤ |c| * ‖S.tri 0 0 v₀‖ := fun z => by
    rw [hH₀g, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgM z) (norm_nonneg _)
  have hGH₀ : ∀ z, ‖G' (H₀ z)‖ ≤ |c| * ‖G' (S.tri 0 0 v₀)‖ := fun z => by
    rw [hH₀g, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgM z) (norm_nonneg _)
  /- The width `Lψ` of the cutoff and the tolerance `η₀` of the interpolation. -/
  obtain ⟨MH, hMH⟩ : ∃ x : ℝ, x = |c| * ‖G' (S.tri 0 0 v₀)‖ := ⟨_, rfl⟩
  have hMH0 : 0 ≤ MH := hMH ▸ by positivity
  obtain ⟨Lψ, hLψ⟩ : ∃ x : ℝ, x = 2 * MH * cGi / ε + 1 := ⟨_, rfl⟩
  have hLψ0 : 0 < Lψ := hLψ ▸ by positivity
  obtain ⟨η₀, hη₀⟩ : ∃ x : ℝ, x = ε / (2 * cG * cGi + 1) := ⟨_, rfl⟩
  have hD : 0 < 2 * cG * cGi + 1 := by positivity
  have hη₀0 : 0 < η₀ := hη₀ ▸ div_pos hε hD
  have hη₀ε : η₀ ≤ ε := hη₀ ▸ div_le_self hε.le (by nlinarith [mul_nonneg hcG0 hcGi0])
  have hA : Lψ⁻¹ * MH * cGi ≤ ε / 2 := by
    have hε' : ε ≠ 0 := hε.ne'
    rw [mul_assoc, inv_mul_le_iff₀ hLψ0, hLψ]
    have h : (2 * MH * cGi / ε + 1) * (ε / 2) = MH * cGi + ε / 2 := by
      field_simp
    rw [h]
    linarith
  have hB : cG * η₀ * cGi ≤ ε / 2 := by
    rw [hη₀, show cG * (ε / (2 * cG * cGi + 1)) * cGi =
      ε * (cG * cGi) / (2 * cG * cGi + 1) by ring, div_le_div_iff₀ hD two_pos]
    nlinarith [mul_nonneg hcG0 hcGi0]
  /- The cut-off target `H = ψ H₀`. -/
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FinLp p (Fin d') → ℝ, ψ = StepAn.radCut (max ρ 0) Lψ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : FinLp p (Fin d') → FinLp p (Fin d'),
      H = fun z => (ψ z : ℂ) • H₀ z := ⟨_, rfl⟩
  have hHz : ∀ z, H z = (ψ z : ℂ) • H₀ z := fun z => by rw [hH]
  obtain ⟨LH, hHlip⟩ : ∃ L, LipschitzWith L H := by
    rw [hH, hψ]
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul (StepAn.lipschitzWith_radCut hLψ0) hH₀lip
      (StepAn.abs_radCut_le_one _ _) hH₀M⟩
  have hHR : ∀ z, max ρ 0 + Lψ ≤ ‖z‖ → H z = 0 := fun z hz => by
    rw [hHz, hψ, StepAn.radCut_eq_zero hLψ0 hz, Complex.ofReal_zero, zero_smul]
  have havoid : ∀ z ∈ tsupport H, z ∉ LinearMap.range
      ((t' ^ (j + 1) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')) := by
    have hsupp : tsupport H ⊆ {z | 1 / 2 ≤ rd (S.fst z)} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const hrdcont)
      by_contra hlt
      have hlt' : rd (S.fst z) < 1 / 2 := not_le.1 hlt
      exact (Function.mem_support.1 hz) (by
        rw [hHz, hH₀z, cutoff_eq_zero hlt'.le, mul_zero, Complex.ofReal_zero, zero_smul,
          smul_zero])
    intro z hz
    refine hfirst z fun h0 => ?_
    have h1 : (1 : ℝ) / 2 ≤ rd (S.fst z) := hsupp hz
    rw [h0, hrd0] at h1
    norm_num at h1
  have hval : ∀ z, H z ∈ LinearMap.range
      ((t' ^ (2 * j + 2) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')) := by
    intro z
    rw [hHz, hH₀g]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hlast v₀))
  /- The interpolation lemma. -/
  let ζ := η₀ / (1 + ‖t'‖)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζη : ‖t'‖ * ζ ≤ η₀ := by
    calc
      _ ≤ (1 + ‖t'‖) * ζ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hζ.le
      _ = _ := by dsimp [ζ]; field_simp
  obtain ⟨P, hPmem, ⟨LP, hLP⟩, ⟨R', hR'⟩, happ, hElip⟩ :=
    interpolate_orderTwo ht' hcyc j hHlip hHR havoid hval hζ
  obtain ⟨MP, hMP⟩ : ∃ x : ℝ, x = ‖P 0‖ + LP * |R'| := ⟨_, rfl⟩
  have hPM : ∀ z, ‖P z‖ ≤ MP := fun z =>
    hMP ▸ StepAn.norm_le_of_lipschitzWith_of_supp hLP hR' z
  have hMP0 : 0 ≤ MP := (norm_nonneg _).trans (hPM 0)
  have hEr : ∀ z z', ‖(P z z - H z) - (P z' z' - H z')‖ ≤ η₀ * ‖z - z'‖ := fun z z' => by
    have h := hElip.dist_le_mul z z'
    simp only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, Real.coe_toNNReal _ hζ.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right hζη (norm_nonneg _))
  refine ⟨P, ⟨hPmem, ⟨LP, hLP⟩, ⟨R', hR'⟩⟩, ⟨cG * MP * cGi, fun z y => ?_⟩,
    fun z hz => ?_, fun z z' => ?_⟩
  · calc ‖G' (P z y)‖ ≤ cG * ‖P z y‖ := hGle _
      _ ≤ cG * (MP * (cGi * ‖G' y‖)) := by
          gcongr
          exact ((P z).le_opNorm y).trans
            (mul_le_mul (hPM z) (hGile y) (norm_nonneg _) hMP0)
      _ = cG * MP * cGi * ‖G' y‖ := by ring
  · have hψ1 : ψ z = 1 := hψ ▸ StepAn.radCut_eq_one hLψ0 (hz.trans (le_max_left _ _))
    rw [← hH₀z, show H₀ z = H z by rw [hHz, hψ1, Complex.ofReal_one, one_smul]]
    exact (happ z).trans (hζη.trans hη₀ε)
  · have hψ0 : 0 ≤ ψ z := hψ ▸ StepAn.radCut_nonneg _ _ z
    have hψ1 : ψ z ≤ 1 := hψ ▸ StepAn.radCut_le_one _ _ z
    have hψd : |ψ z - ψ z'| ≤ Lψ⁻¹ * ‖z - z'‖ := hψ ▸ StepAn.abs_radCut_sub_le hLψ0 z z'
    have hsplit : P z z - P z' z' = ((ψ z : ℂ) • (H₀ z - H₀ z') +
        ((ψ z - ψ z' : ℝ) : ℂ) • H₀ z') + ((P z z - H z) - (P z' z' - H z')) := by
      rw [hHz, hHz, Complex.ofReal_sub, sub_smul, smul_sub]
      abel
    rw [← hH₀z, ← hH₀z]
    calc ‖G' (P z z - P z' z')‖
        ≤ ‖G' ((ψ z : ℂ) • (H₀ z - H₀ z'))‖ + ‖G' (((ψ z - ψ z' : ℝ) : ℂ) • H₀ z')‖ +
            ‖G' ((P z z - H z) - (P z' z' - H z'))‖ := by
          rw [hsplit, map_add, map_add]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖G' (H₀ z - H₀ z')‖ + Lψ⁻¹ * ‖z - z'‖ * MH + cG * (η₀ * ‖z - z'‖) := by
          gcongr ?_ + ?_ + ?_
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hψ0]
            exact mul_le_of_le_one_left (norm_nonneg _) hψ1
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hψd (hMH ▸ hGH₀ z') (norm_nonneg _) (by positivity)
          · exact (hGle _).trans (by gcongr; exact hEr z z')
      _ ≤ ‖G' (H₀ z - H₀ z')‖ + ε * ‖G' (z - z')‖ := by
          have hcoef : 0 ≤ Lψ⁻¹ * MH + cG * η₀ := by positivity
          have h1 : (Lψ⁻¹ * MH + cG * η₀) * ‖z - z'‖ ≤
              (Lψ⁻¹ * MH + cG * η₀) * (cGi * ‖G' (z - z')‖) :=
            mul_le_mul_of_nonneg_left (hGile _) hcoef
          have h3 : (Lψ⁻¹ * MH * cGi + cG * η₀ * cGi) * ‖G' (z - z')‖ ≤
              ε * ‖G' (z - z')‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          nlinarith [h1, h3]

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_uniform_oldField
#print axioms KomorebiAtomic.exists_orderTwo_newField

