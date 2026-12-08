import KomorebiLp.WeightedSuccessor
import KomorebiLp.PositiveCells

/-! A single sequence of nonnegative nilpotent stage matrices with the cell weights. -/

namespace KomorebiLp.PositiveMatrixTower

open PositiveCompanion WeightedSuccessor Set
open scoped ComplexOrder BigOperators

noncomputable def weights (n : ℕ) (i : Fin (dim n)) : ℝ := (cell n i).length

structure Stage (n : ℕ) where
  op : MatrixOp (dim n)
  triangular : Triangular op
  bound : ∃ r < 1, Bound (weights n) op r

noncomputable def initial : Stage 0 where
  op := 0
  triangular := by
    refine ⟨fun i j => ?_, fun i j _ => ?_, fun i j h => ?_⟩
    · exact le_refl _
    · rfl
    · exact False.elim ((by have hi := i.isLt; change i.val < 1 at hi; omega) : False)
  bound := ⟨0, zero_lt_one, by
    refine ⟨le_rfl, fun i => ?_, fun i => ?_⟩
    · simp [entry]
    · simp [entry]⟩

def Splits (s : Stage n) (t : Stage (n + 1)) (γ : ℝ) : Prop :=
  ∀ A B : MatrixOp (dim n), A ∈ squareIdeal s.op → B ∈ squareIdeal s.op →
    Bound (weights n) A 1 → Bound (weights n) B 1 →
    ∃ G ∈ squareIdeal t.op, Bound (weights (n + 1)) G 1 ∧
      Bound (weights (n + 1))
        (G - (show MatrixOp (dim (n + 1)) from (standardCopies (dim n)).dualBlock A B)) γ

noncomputable def repeated (s : Stage n) : MatrixOp (dim (n + 1)) :=
  (standardCopies (dim n)).alpha s.op

theorem exists_next (s : Stage n) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ t : Stage (n + 1),
      Bound (weights (n + 1)) (t.op - repeated s) δ ∧
      Splits s t γ := by
  obtain ⟨r, hr, hbound⟩ := s.bound
  obtain ⟨S, htri, hclose, hnorm, hsplit⟩ := exists_weighted_split s.triangular
    (cell_length_pos (n + 1)) (cell_copy_length n) hbound hr hδ hγ
  exact ⟨⟨S, htri, hnorm⟩, hclose, hsplit⟩

/-- The same sequence works for any prescribed positive movement and split tolerances. -/
noncomputable def stages (δ γ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hγ : ∀ n, 0 < γ n) :
    (n : ℕ) → Stage n
  | 0 => initial
  | n + 1 => (exists_next (stages δ γ hδ hγ n) (hδ n) (hγ n)).choose

theorem stages_step (δ γ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hγ : ∀ n, 0 < γ n) (n : ℕ) :
    let s := stages δ γ hδ hγ n
    let t := stages δ γ hδ hγ (n + 1)
    Bound (weights (n + 1)) (t.op - repeated s) (δ n) ∧
      Splits s t (γ n) :=
  (exists_next (stages δ γ hδ hγ n) (hδ n) (hγ n)).choose_spec

theorem Stage.nilpotent (s : Stage n) : s.op ^ dim n = 0 :=
  (triangular_minpoly s.triangular).1

theorem Stage.bound_one (s : Stage n) : Bound (weights n) s.op 1 := by
  obtain ⟨r, hr, h⟩ := s.bound
  exact h.mono (fun i => (cell_length_pos n i).le) hr.le

private theorem mem_half_imp_mem (c : Cell) (hc : 0 < c.length) (b : Bool) {x : ℝ}
    (hx : x ∈ Ico (c.half b).left (c.half b).right) : x ∈ Ico c.left c.right := by
  unfold Cell.length at hc
  cases b <;> simp [Cell.half] at hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem mem_some_half (c : Cell) {x : ℝ} (hx : x ∈ Ico c.left c.right) :
    ∃ b : Bool, x ∈ Ico (c.half b).left (c.half b).right := by
  by_cases hm : x < (c.left + c.right) / 2
  · exact ⟨false, hx.1, hm⟩
  · exact ⟨true, le_of_not_gt hm, hx.2⟩

/-- The affine realization of repeating a matrix on both halves agrees pointwise
with its original action, with zero action on the fresh cells. -/
theorem cellAction_repeat (n : ℕ) (A : MatrixOp (dim n)) (f : ℝ → ℂ) :
    cellAction (cell (n + 1))
      (Matrix.of (entry (show MatrixOp (dim (n + 1)) from (standardCopies (dim n)).alpha A))) f =
    cellAction (cell n) (Matrix.of (entry A)) f := by
  classical
  funext x
  by_cases h : ∃ i, x ∈ Ico (cell n i).left (cell n i).right
  · obtain ⟨i, hi⟩ := h
    obtain ⟨b, hb⟩ := mem_some_half (cell n i) hi
    have hb' : x ∈ Ico (cell (n + 1) (slotIndex (dim n) (.inl (i,b)))).left
        (cell (n + 1) (slotIndex (dim n) (.inl (i,b)))).right := by
      simpa only [cell_at_copy] using hb
    rw [cellAction_on_cell _ (cell_real_disjoint _) _ _ hb',
      cellAction_on_cell _ (cell_real_disjoint _) _ _ hi]
    change (∑ j : Fin (stepDim (dim n)),
      entry ((standardCopies (dim n)).dualBlock A A) (slotIndex (dim n) (.inl (i,b))) j *
        f ((cell (n + 1) (slotIndex (dim n) (.inl (i,b)))).transport (cell (n + 1) j) x)) =
      ∑ j, entry A i j * f ((cell n i).transport (cell n j) x)
    rw [← (slotIndex (dim n)).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    cases b <;>
      simp [copy_entry, fresh_col, cell_at_copy,
        Cell.transport_halves _ _ (cell_length_pos n i)]
  · push Not at h
    rw [cellAction_off_cells _ _ _ h]
    by_cases hnew : ∃ i, x ∈ Ico (cell (n + 1) i).left (cell (n + 1) i).right
    · obtain ⟨i, hi⟩ := hnew
      obtain ⟨s, rfl⟩ := (slotIndex (dim n)).surjective i
      cases s with
      | inl s =>
        obtain ⟨i,b⟩ := s
        rw [cell_at_copy] at hi
        exact False.elim (h i (mem_half_imp_mem (cell n i) (cell_length_pos n i) b hi))
      | inr s =>
        rw [cellAction_on_cell _ (cell_real_disjoint _) _ _ hi]
        change (∑ j : Fin (stepDim (dim n)), entry ((standardCopies (dim n)).dualBlock A A)
          (slotIndex (dim n) (.inr s)) j *
            f ((cell (n + 1) (slotIndex (dim n) (.inr s))).transport (cell (n + 1) j) x)) = 0
        simp only [fresh_row, zero_mul, Finset.sum_const_zero]
    · push Not at hnew
      exact cellAction_off_cells _ _ _ hnew

end KomorebiLp.PositiveMatrixTower
