import KomorebiLp.CommonMatrix
import KomorebiLp.UniformReach

/-! Transport the finite Reach margin of one fixed real matrix across exponents. -/

namespace KomorebiLp.CommonReach

open CommonMatrix Polynomial
open scoped ENNReal Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [RCLike 𝕜]

def Margin (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T P J : Matrix ι ι ℝ) (B η m : ℝ) : Prop :=
  ∀ (v : Space 𝕜 p ι) (φ : Space 𝕜 p ι →L[𝕜] 𝕜),
    ‖v‖ ≤ B → ‖φ‖ ≤ B → η ≤ ‖realAction P v‖ → η ≤ ‖φ.comp (realAction J)‖ →
    ∃ a : 𝕜[X], ‖Polynomial.aeval (realAction (𝕜 := 𝕜) (p := p) T) (X ^ 2 * a)‖ ≤ 1 ∧
      m ≤ RCLike.re (φ (Polynomial.aeval (realAction (𝕜 := 𝕜) (p := p) T) (X ^ 2 * a) v))

theorem transfer (T P J : Matrix ι ι ℝ) (B η m : ℝ)
    (hB : 0 ≤ B) :
    let D : ℝ := max 1 (Fintype.card ι : ℝ)
    Margin 𝕜 1 T P J (D * B) (η / D) m →
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], Margin 𝕜 p T P J B η (m / D ^ 2) := by
  dsimp only
  intro href p inst
  unfold Margin at href ⊢
  intro v φ hv hφ hleft hright
  let D : ℝ := max 1 (Fintype.card ι : ℝ)
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hcard : (Fintype.card ι : ℝ) ≤ D := le_max_right _ _
  let e := recode (p := p) (𝕜 := 𝕜) (ι := ι) 1
  let G := e.conjContinuousAlgEquiv.toAlgEquiv
  let ψ := φ.comp e.symm.toContinuousLinearMap
  have he (x : Space 𝕜 p ι) : ‖e x‖ ≤ D * ‖x‖ :=
    (norm_recode_apply_le 1 x).trans (mul_le_mul_of_nonneg_right hcard (norm_nonneg _))
  have he' (x : Space 𝕜 1 ι) : ‖e.symm x‖ ≤ D * ‖x‖ :=
    (norm_recode_symm_apply_le (p := p) 1 x).trans (mul_le_mul_of_nonneg_right hcard (norm_nonneg _))
  have hmat (M : Matrix ι ι ℝ) : G (realAction M) = realAction (p := 1) M := conjugate_realAction 1 M
  have hacts (M : Matrix ι ι ℝ) (x : Space 𝕜 p ι) :
      realAction (p := 1) M (e x) = e (realAction M x) := by
    rw [← hmat]
    change e (realAction M (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hv' : ‖e v‖ ≤ D * B := (he v).trans (mul_le_mul_of_nonneg_left hv hD.le)
  have hφ' : ‖ψ‖ ≤ D * B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD.le hB)
    intro x
    change ‖φ (e.symm x)‖ ≤ _
    calc
      _ ≤ ‖φ‖ * ‖e.symm x‖ := φ.le_opNorm _
      _ ≤ B * (D * ‖x‖) := mul_le_mul hφ (he' x) (norm_nonneg _) hB
      _ = _ := by ring
  have hleft' : η / D ≤ ‖realAction (p := 1) P (e v)‖ := by
    apply (div_le_iff₀ hD).mpr
    rw [hacts, mul_comm]
    exact hleft.trans (by simpa only [e.symm_apply_apply] using he' (e (realAction P v)))
  have hright' : η / D ≤ ‖ψ.comp (realAction (p := 1) J)‖ := by
    apply (div_le_iff₀ hD).mpr
    have heq : φ.comp (realAction J) = (ψ.comp (realAction (p := 1) J)).comp e.toContinuousLinearMap := by
      ext x
      change φ (realAction J x) = φ (e.symm (realAction (p := 1) J (e x)))
      rw [hacts, e.symm_apply_apply]
    have hn : ‖e.toContinuousLinearMap‖ ≤ D :=
      ContinuousLinearMap.opNorm_le_bound _ hD.le he
    rw [heq] at hright
    exact hright.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  obtain ⟨a, ha, hapair⟩ := href (e v) ψ hv' hφ' hleft' hright'
  let A := Polynomial.aeval (realAction (p := p) (𝕜 := 𝕜) T) (X ^ 2 * a)
  have heval : G A = Polynomial.aeval (realAction (p := 1) T) (X ^ 2 * a) := by
    rw [show G A = Polynomial.aeval (G (realAction T)) (X ^ 2 * a) from
      (Polynomial.aeval_algHom_apply G (realAction T) _).symm, hmat]
  have hpair : m ≤ RCLike.re (φ (A v)) := by
    rw [← heval] at hapair
    change m ≤ RCLike.re (φ (e.symm (e (A (e.symm (e v)))))) at hapair
    simpa only [e.symm_apply_apply] using hapair
  have hAnorm : ‖A‖ ≤ D ^ 2 := by
    let M := (action (𝕜 := 𝕜) (p := p)).symm A
    have h₁ : action (p := p) M = A := RingEquiv.apply_symm_apply _ _
    have h₂ : action (p := 1) M = G A := by
      rw [← conjugate_action (p := p) 1 M, h₁]
    have htop : ‖action (p := 1) M‖ ≤ 1 := by rwa [h₂, heval]
    rw [← h₁]
    apply (norm_action_compare (p := p) (q := 1) M).trans
    exact (mul_le_of_le_one_right (by positivity) htop).trans (by gcongr)
  let c := (D ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos hD _)
  let r := (c : 𝕜) • a
  have hr : Polynomial.aeval (realAction (p := p) (𝕜 := 𝕜) T) (X ^ 2 * r) = (c : 𝕜) • A := by
    simp only [r, mul_smul_comm, map_smul, A]
  refine ⟨r, ?_, ?_⟩ <;> rw [hr]
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left hAnorm hc.le).trans_eq (inv_mul_cancel₀ (pow_pos hD _).ne')
  · rw [smul_apply, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
    exact (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hpair hc.le)

end KomorebiLp.CommonReach
