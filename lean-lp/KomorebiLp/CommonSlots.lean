import KomorebiLp.CommonMatrix
import Mathlib.Data.Matrix.Composition

/-! Convert real slot matrices to dyadic coordinate order. -/

namespace KomorebiLp.CommonSlots

open CommonMatrix DyadicLayout DyadicWiring SlotOperators
open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {N d : ℕ}

noncomputable def pack (hN : 0 < N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (Matrix (Fin d) (Fin d) ℝ) ≃+*
      Matrix (Fin (d * (N + 1))) (Fin (d * (N + 1))) ℝ :=
  (Matrix.compRingEquiv (Fin (N + 1)) (Fin d) ℝ).trans (Matrix.reindexRingEquiv ℝ (layout hN))

theorem pack_entry (hN : 0 < N) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) (Matrix (Fin d) (Fin d) ℝ))
    (i j : Fin (N + 1)) (a b : Fin d) :
    pack hN M (layout hN (i, a)) (layout hN (j, b)) = M i j a b := by
  change M ((layout hN).symm (layout hN (i, a))).1 ((layout hN).symm (layout hN (j, b))).1
    ((layout hN).symm (layout hN (i, a))).2 ((layout hN).symm (layout hN (j, b))).2 = _
  simp only [Equiv.symm_apply_apply]

theorem flatten_entry (hN : 0 < N) (x : Slots p (Fin (N + 1)) (Coordinates 𝕜 p d))
    (i : Fin (N + 1)) (j : Fin d) :
    flatten hN x (layout hN (i, j)) = x i j := by
  change x ((layout hN).symm (layout hN (i, j))).1 ((layout hN).symm (layout hN (i, j))).2 = _
  simp only [Equiv.symm_apply_apply]

theorem conjugate_slot_action (hN : 0 < N)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) (Matrix (Fin d) (Fin d) ℝ)) :
    conjugate (flatten hN) (MatrixAction.ringHom ((realAction (𝕜 := 𝕜) (p := p)).mapMatrix M)) =
      realAction (𝕜 := 𝕜) (p := p) (pack hN M) := by
  ext v a
  obtain ⟨⟨i, j⟩, rfl⟩ := (layout hN).surjective a
  let x := (flatten hN).symm v
  rw [conjugate_apply, flatten_entry, MatrixAction.ringHom_apply, realAction_apply]
  let E := PiLp.continuousLinearEquiv p 𝕜 (fun _ : Fin d => 𝕜)
  change (E (∑ b, realAction (M i b) (x b))) j = _
  rw [map_sum, Finset.sum_apply]
  simp only [show ∀ w : Coordinates 𝕜 p d, E w j = w j from fun _ => rfl, realAction_apply]
  rw [← (layout hN).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
  rw [pack_entry]
  have he := flatten_entry hN x b c
  rw [show flatten hN x = v from LinearIsometryEquiv.apply_symm_apply _ _] at he
  rw [he]

theorem diag_action (A : Matrix (Fin d) (Fin d) ℝ) :
    MatrixAction.ringHom (p := p) ((realAction (𝕜 := 𝕜) (p := p)).mapMatrix
      (Matrix.diagonal (fun _ : Fin (N + 1) => A))) = replicate (p := p) (realAction (p := p) A) := by
  ext x i
  rw [MatrixAction.ringHom_apply, replicate_apply, Finset.sum_eq_single i]
  · rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ (Ne.symm hj), map_zero, zero_apply]
  · simp

theorem replicate_matrix (hN : 0 < N) (A : Matrix (Fin d) (Fin d) ℝ) :
    conjugate (flatten (𝕜 := 𝕜) (p := p) hN) (replicate (p := p) (realAction (𝕜 := 𝕜) (p := p) A)) =
      realAction (𝕜 := 𝕜) (p := p) (pack hN (Matrix.diagonal (fun _ : Fin (N + 1) => A))) := by
  rw [← diag_action, conjugate_slot_action]

noncomputable def slotMask (hN : 0 < N) (i : Fin (N + 1)) :
    Matrix (Fin (d * (N + 1))) (Fin (d * (N + 1))) ℝ :=
  pack hN (Matrix.diagonal fun j => if j = i then 1 else 0)

theorem mask_action (hN : 0 < N) (i : Fin (N + 1)) :
    realAction (𝕜 := 𝕜) (p := p) (slotMask (d := d) hN i) =
    conjugate (flatten hN) ((FiniteCoupling.insert i).comp
      (PiLp.proj p (fun _ : Fin (N + 1) => Coordinates 𝕜 p d) i)) := by
  rw [slotMask, ← conjugate_slot_action]
  congr 1
  ext x j
  rw [MatrixAction.ringHom_apply, Finset.sum_eq_single j]
  · by_cases h : j = i
    · subst j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, ite_true,
        map_one, one_apply_eq_self, ContinuousLinearMap.comp_apply, PiLp.proj_apply, insert_apply,
        PiLp.single_eq_same]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, h, ite_false,
        map_zero, zero_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, insert_apply,
        PiLp.single_eq_of_ne p h]
  · intro k _ hk
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ (Ne.symm hk), map_zero, zero_apply]
  · simp

end KomorebiLp.CommonSlots
