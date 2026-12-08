import KomorebiLp.PositiveMatrixTower

/-! Iterated splitting of a family of separators indexed by binary paths. -/

namespace KomorebiLp.PositivePathSplit

open PositiveCompanion WeightedSuccessor PositiveMatrixTower

abbrev Path (k : ℕ) := Fin k → Bool

noncomputable def assemble (n : ℕ) :
    (k : ℕ) → (Path k → MatrixOp (dim n)) → MatrixOp (dim (n + k))
  | 0, leaf => leaf Fin.elim0
  | k + 1, leaf =>
    (standardCopies (dim (n + k))).dualBlock
      (assemble n k (fun s => leaf (Fin.cons false s)))
      (assemble n k (fun s => leaf (Fin.cons true s)))

def splitError (γ : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => splitError γ n k + γ (n + k)

theorem dualBlock_sub {d D : ℕ} (c : Copies d D) (A B C D₁ : MatrixOp d) :
    c.dualBlock A B - c.dualBlock C D₁ = c.dualBlock (A - C) (B - D₁) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [Copies.dualBlock, corner, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem bound_zero (w : Fin d → ℝ) : Bound w (0 : MatrixOp d) 0 := by
  refine ⟨le_rfl, fun i => ?_, fun i => ?_⟩ <;> simp [entry]

theorem assemble_bound (n k : ℕ) (leaf : Path k → MatrixOp (dim n))
    (h : ∀ s, Bound (weights n) (leaf s) 1) :
    Bound (weights (n + k)) (assemble n k leaf) 1 := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    exact bound_dualBlock (fun i => (cell_length_pos (n + k + 1) i).le)
      (cell_copy_length (n + k)) (ih _ fun s => h _) (ih _ fun s => h _)

/-- The two child errors combine by their maximum, giving the sum of the
one-step budgets along the depth rather than a factor for the number of leaves. -/
theorem exists_separator (S : (n : ℕ) → Stage n) (γ : ℕ → ℝ)
    (step : ∀ n, Splits (S n) (S (n + 1)) (γ n)) (n k : ℕ)
    (leaf : Path k → MatrixOp (dim n))
    (hi : ∀ s, leaf s ∈ squareIdeal (S n).op)
    (hb : ∀ s, Bound (weights n) (leaf s) 1) :
    ∃ G ∈ squareIdeal (S (n + k)).op, Bound (weights (n + k)) G 1 ∧
      Bound (weights (n + k)) (G - assemble n k leaf) (splitError γ n k) := by
  induction k with
  | zero =>
    exact ⟨leaf Fin.elim0, hi _, hb _, by simpa [assemble, splitError] using bound_zero (weights n)⟩
  | succ k ih =>
    let leaf₁ : Path k → MatrixOp (dim n) := fun s => leaf (Fin.cons false s)
    let leaf₂ : Path k → MatrixOp (dim n) := fun s => leaf (Fin.cons true s)
    obtain ⟨A, hAi, hA, hAe⟩ := ih leaf₁ (fun s => hi _) (fun s => hb _)
    obtain ⟨B, hBi, hB, hBe⟩ := ih leaf₂ (fun s => hi _) (fun s => hb _)
    obtain ⟨G, hGi, hG, he⟩ := step (n + k) A B hAi hBi hA hB
    refine ⟨G, hGi, hG, ?_⟩
    let c := standardCopies (dim (n + k))
    have hD : Bound (weights (n + k + 1))
        (c.dualBlock A B - c.dualBlock (assemble n k leaf₁) (assemble n k leaf₂))
        (splitError γ n k) := by
      rw [dualBlock_sub]
      exact bound_dualBlock (fun i => (cell_length_pos (n + k + 1) i).le)
        (cell_copy_length (n + k)) hAe hBe
    have hsum := hD.add (fun i => (cell_length_pos (n + k + 1) i).le) he
    let U : MatrixOp (dim (n + k + 1)) := c.dualBlock A B
    let V : MatrixOp (dim (n + k + 1)) := c.dualBlock (assemble n k leaf₁) (assemble n k leaf₂)
    change Bound (weights (n + k + 1)) ((U - V) + (G - U)) _ at hsum
    change Bound (weights (n + k + 1)) (G - V) _
    rw [show (U - V) + (G - U) = G - V by abel] at hsum
    exact hsum

end KomorebiLp.PositivePathSplit
