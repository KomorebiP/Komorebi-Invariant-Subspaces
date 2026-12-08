import KomorebiLp.SlotOperators
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Assemble the diagonal and the two shifts of the multiplier block. -/

namespace KomorebiLp.Wiring

open SlotOperators
open scoped ENNReal BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {D : ℕ}

noncomputable def permuted {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (B : ι → E →L[𝕜] E) : Slots p ι E →L[𝕜] Slots p ι E :=
  (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (B i).comp (PiLp.proj p (fun _ : ι => E) (σ i)))

omit [Fact (1 ≤ p)] in
@[simp] theorem permuted_apply {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (B : ι → E →L[𝕜] E) (x : Slots p ι E) (i : ι) :
    permuted σ B x i = B i (x (σ i)) := rfl

theorem norm_permuted_le {ι : Type*} [Fintype ι] (hp : p ≠ ⊤) (σ : Equiv.Perm ι)
    (B : ι → E →L[𝕜] E) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ i, ‖B i‖ ≤ C) :
    ‖(permuted σ B : Slots p ι E →L[𝕜] Slots p ι E)‖ ≤ C := by
  apply norm_le_of_permuted_rows hp _ σ C hC
  intro x i
  exact (ContinuousLinearMap.le_opNorm (B i) _).trans
    (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))

noncomputable def lowerEntry (τ : 𝕜) (i : Fin (D + 1)) : E →L[𝕜] E :=
  if i = 0 then 0 else τ • 1

noncomputable def endpointEntry (t : E →L[𝕜] E) (i : Fin (D + 1)) : E →L[𝕜] E :=
  if i = 0 then -t else if i = Fin.last D then t else 0

noncomputable def assembled (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜) :
    Slots p (Fin (D + 1)) E →L[𝕜] Slots p (Fin (D + 1)) E :=
  diag B + permuted (finRotate (D + 1)).symm (lowerEntry τ) + permuted (finRotate (D + 1)) U

theorem assembled_apply (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜)
    (x : Slots p (Fin (D + 1)) E) (i : Fin (D + 1)) :
    assembled B U τ x i =
      B i (x i) + lowerEntry τ i (x ((finRotate (D + 1)).symm i)) + U i (x (finRotate (D + 1) i)) := rfl

omit [Fact (1 ≤ p)] in
noncomputable def entry (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜) (i j : Fin (D + 1)) :
    E →L[𝕜] E :=
  (if j = i then B i else 0) +
    (if j = (finRotate (D + 1)).symm i then lowerEntry τ i else 0) +
    (if j = finRotate (D + 1) i then U i else 0)

theorem assembled_apply_sum (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜)
    (x : Slots p (Fin (D + 1)) E) (i : Fin (D + 1)) :
    assembled B U τ x i = ∑ j, entry B U τ i j (x j) := by
  have hsingle (k : Fin (D + 1)) (A : E →L[𝕜] E) :
      ∑ j : Fin (D + 1), (if j = k then A else 0) (x j) = A (x k) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [assembled_apply]
  simp only [entry, add_apply, Finset.sum_add_distrib, hsingle]

omit [Fact (1 ≤ p)] in
theorem entry_below_diagonal (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜)
    (hU : U (Fin.last D) = 0) (i j : Fin (D + 1)) (hij : j.val < i.val) :
    entry B U τ i j = if j.val + 1 = i.val then τ • 1 else 0 := by
  have hne : j ≠ i := fun he => by subst j; omega
  have hzero : i ≠ 0 := fun he => by subst i; simp at hij
  have hlower : j = (finRotate (D + 1)).symm i ↔ j.val + 1 = i.val := by
    rw [← Fin.val_inj, coe_finRotate_symm_of_ne_zero hzero]
    omega
  have hupper : (if j = finRotate (D + 1) i then U i else 0) = 0 := by
    by_cases hi : i = Fin.last D
    · simp [hi, hU]
    · have hn : j ≠ finRotate (D + 1) i := fun he => by
        have hv := congrArg Fin.val he
        rw [coe_finRotate_of_ne_last hi] at hv
        omega
      simp only [hn, ite_false]
  simp only [entry, hne, ite_false, zero_add, hlower, lowerEntry, hzero, hupper, add_zero]

theorem first_row (t : E →L[𝕜] E) (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜)
    (hB : B 0 = -t) (hU : U 0 = 0) (x : Slots p (Fin (D + 1)) E) :
    assembled B U τ x 0 = -(t (x 0)) := by
  simp [assembled_apply, hB, hU, lowerEntry]

theorem last_slot (t : E →L[𝕜] E) (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜)
    (hB : B (Fin.last D) = t)
    (hU : ∀ i, finRotate (D + 1) i = Fin.last D → U i = 0) (x : E) :
    assembled B U τ (PiLp.single p (Fin.last D) x) = PiLp.single p (Fin.last D) (t x) := by
  ext i
  rw [assembled_apply]
  have hlower : lowerEntry τ i
      (PiLp.single (β := fun _ => E) p (Fin.last D) x ((finRotate (D + 1)).symm i)) = 0 := by
    by_cases hi : i = 0
    · simp [hi, lowerEntry]
    · have hj : (finRotate (D + 1)).symm i ≠ Fin.last D := fun he =>
        hi (by simpa only [Equiv.apply_symm_apply, finRotate_last] using congrArg (finRotate (D + 1)) he)
      rw [PiLp.single_eq_of_ne p hj, map_zero]
  have hupper : U i (PiLp.single (β := fun _ => E) p (Fin.last D) x (finRotate (D + 1) i)) = 0 := by
    by_cases hi : finRotate (D + 1) i = Fin.last D
    · rw [hU i hi, zero_apply]
    · rw [PiLp.single_eq_of_ne p hi, map_zero]
  rw [hlower, hupper, add_zero, add_zero]
  by_cases hi : i = Fin.last D
  · simp [hi, hB]
  · rw [PiLp.single_eq_of_ne p hi, PiLp.single_eq_of_ne p hi, map_zero]

theorem norm_gap (hp : p ≠ ⊤) (t : E →L[𝕜] E) (B U : Fin (D + 1) → E →L[𝕜] E)
    (τ : 𝕜) {δ : ℝ} (hδ : 0 ≤ δ) (hτ : ‖τ‖ ≤ δ)
    (hB : ∀ i, ‖B i - endpointEntry t i‖ ≤ δ) (hU : ∀ i, ‖U i‖ ≤ δ) :
    ‖(assembled B U τ : Slots p (Fin (D + 1)) E →L[𝕜] Slots p (Fin (D + 1)) E) -
      diag (endpointEntry t)‖ ≤ 3 * δ := by
  let L : Slots p (Fin (D + 1)) E →L[𝕜] Slots p (Fin (D + 1)) E :=
    permuted (finRotate (D + 1)).symm (lowerEntry τ)
  let R : Slots p (Fin (D + 1)) E →L[𝕜] Slots p (Fin (D + 1)) E :=
    permuted (finRotate (D + 1)) U
  have hl : ‖L‖ ≤ δ := by
    apply norm_permuted_le hp _ _ _ hδ
    intro i
    by_cases hi : i = 0
    · simpa [lowerEntry, hi] using hδ
    · rw [lowerEntry, ite_eq_right hi, norm_smul]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
        (by simpa using hτ)
  have hr : ‖R‖ ≤ δ := norm_permuted_le hp _ _ _ hδ hU
  have he : assembled B U τ - diag (endpointEntry t) =
      diag (fun i => B i - endpointEntry t i) + L + R := by
    ext x i
    change (B i (x i) + _ + _) - endpointEntry t i (x i) =
      (B i (x i) - endpointEntry t i (x i)) + _ + _
    abel
  rw [he]
  have hb := norm_diag_le (p := p) hp (fun i => B i - endpointEntry t i) δ hδ hB
  have h := norm_add_le (diag (p := p) (fun i => B i - endpointEntry t i) + L) R
  linarith [norm_add_le (diag (p := p) (fun i => B i - endpointEntry t i)) L]

theorem commute_replicate (t : E →L[𝕜] E) (B U : Fin (D + 1) → E →L[𝕜] E) (τ : 𝕜)
    (hB : ∀ i, Commute t (B i)) (hU : ∀ i, Commute t (U i)) :
    Commute (replicate t : Slots p (Fin (D + 1)) E →L[𝕜] Slots p (Fin (D + 1)) E)
      (assembled B U τ) := by
  show _ * _ = _ * _
  ext x i
  simp only [mul_apply_eq_comp, replicate_apply, assembled_apply, map_add]
  have hpoint {a b : E →L[𝕜] E} (h : Commute a b) (z : E) : a (b z) = b (a z) := by
    simpa only [mul_apply_eq_comp] using congrArg (fun g : E →L[𝕜] E => g z) h.eq
  have hl (z : E) : t (lowerEntry τ i z) = lowerEntry τ i (t z) := by
    by_cases hi : i = 0 <;> simp [lowerEntry, hi, one_apply_eq_self]
  rw [hpoint (hB i), hl, hpoint (hU i)]

end KomorebiLp.Wiring
