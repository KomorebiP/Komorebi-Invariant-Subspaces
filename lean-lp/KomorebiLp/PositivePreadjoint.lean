import KomorebiLp.PositiveMatrixTower

/-! The bilinear weighted transpose preserves both endpoint bounds. -/

namespace KomorebiLp.PositivePreadjoint

open PositiveCompanion WeightedSuccessor PositiveMatrixTower
open scoped BigOperators

variable {d : ℕ}

noncomputable def transposeEntries (w : Fin d → ℝ) (A : MatrixOp d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun j i => (↑(w i / w j) : ℂ) * entry A i j

noncomputable def transpose (w : Fin d → ℝ) (A : MatrixOp d) : MatrixOp d :=
  matrixOperator (transposeEntries w A)

theorem entry_matrixOperator (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    entry (matrixOperator A) i j = A i j := by
  simp [entry, matrixOperator, basisVector, EuclideanSpace.single, Matrix.toLpLin_apply]

theorem entry_transpose (w : Fin d → ℝ) (A : MatrixOp d) (j i : Fin d) :
    entry (transpose w A) j i = (↑(w i / w j) : ℂ) * entry A i j :=
  entry_matrixOperator _ _ _

theorem entry_inj {A B : MatrixOp d} (h : ∀ i j, entry A i j = entry B i j) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  simp only [apply_eq_sum_entry, h]

theorem transpose_sub (w : Fin d → ℝ) (A B : MatrixOp d) :
    transpose w (A - B) = transpose w A - transpose w B := by
  apply entry_inj
  intro i j
  simp only [entry_sub, entry_transpose, mul_sub]

theorem bound_transpose {w : Fin d → ℝ} {A : MatrixOp d} {r : ℝ}
    (hw : ∀ i, 0 < w i) (hA : Bound w A r) : Bound w (transpose w A) r := by
  have hnorm (j i : Fin d) : ‖entry (transpose w A) j i‖ =
      (w i / w j) * ‖entry A i j‖ := by
    rw [entry_transpose, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hw i).le (hw j).le)]
  refine ⟨hA.1, fun j => ?_, fun i => ?_⟩
  · simp_rw [hnorm, div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_le_iff₀ (hw j)).mpr (hA.2.2 j)
  · simp_rw [hnorm, ← mul_assoc]
    have hcancel (j : Fin d) : w j * (w i / w j) = w i := by
      field_simp [(hw j).ne']
    simp_rw [hcancel, ← Finset.mul_sum]
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left (hA.2.1 i) (hw i).le

/-- Bilinear pairing identity for arbitrary complex cell-value vectors. -/
theorem weighted_pair_transpose (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (A : MatrixOp d) (f g : K d) :
    (∑ i, (w i : ℂ) * (A f) i * g i) =
      ∑ j, (w j : ℂ) * f j * (transpose w A g) j := by
  simp_rw [apply_eq_sum_entry A, apply_eq_sum_entry (transpose w A), entry_transpose,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  field_simp [show (w j : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (hw j).ne']

theorem transpose_alpha (w : Fin d → ℝ) (v : Fin (stepDim d) → ℝ)
    (half : ∀ i b, v (slotIndex d (.inl (i,b))) = w i / 2) (A : MatrixOp d) :
    transpose v ((standardCopies d).alpha A) = (standardCopies d).alpha (transpose w A) := by
  apply entry_inj
  intro i j
  rw [entry_transpose]
  obtain ⟨a, rfl⟩ := (slotIndex d).surjective i
  obtain ⟨b, rfl⟩ := (slotIndex d).surjective j
  cases a with
  | inr a => simp only [Copies.alpha, fresh_col, fresh_row, mul_zero]
  | inl a =>
    cases b with
    | inr b => simp only [Copies.alpha, fresh_row, fresh_col, mul_zero]
    | inl b =>
      obtain ⟨i, s⟩ := a
      obtain ⟨j, t⟩ := b
      cases s <;> cases t <;>
        simp [entry_transpose, Copies.alpha, copy_entry, half,
          div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem transpose_repeat (n : ℕ) (A : MatrixOp (dim n)) :
    transpose (weights (n + 1))
      (show MatrixOp (dim (n + 1)) from (standardCopies (dim n)).alpha A) =
      (show MatrixOp (dim (n + 1)) from (standardCopies (dim n)).alpha (transpose (weights n) A)) :=
  transpose_alpha (weights n) (weights (n + 1)) (cell_copy_length n) A

end KomorebiLp.PositivePreadjoint
