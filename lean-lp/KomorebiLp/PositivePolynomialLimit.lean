import KomorebiLp.PositiveLebesgueTower

/-! Passing a square-ideal polynomial on a finite matrix through the affine norm limit. -/

namespace KomorebiLp.PositivePolynomialLimit

open PositiveCompanion PositiveMatrixTower PositiveLebesgueTower WeightedSuccessor
  Polynomial Filter MeasureTheory
open scoped ENNReal Topology

private theorem cellAction_add_matrix {d : ℕ} (c : Fin d → Cell) (A B : Matrix (Fin d) (Fin d) ℂ)
    (f : ℝ → ℂ) : cellAction c (A + B) f = fun x => cellAction c A f x + cellAction c B f x := by
  funext x
  simp only [cellAction, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Set.indicator_add]

theorem realize_square_polynomial {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (A : MatrixOp (dim n)) (hA : Bound (weights n) A 1) (q : ℂ[X]) (f : Space p) :
    (aeval (realize n A hA) (X ^ 2 * q) f : ℝ → ℂ) =ᵐ[μ]
      cellAction (cell n) (Matrix.of (entry (aeval A (X ^ 2 * q)))) f := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [mul_add, map_add]
    let Q : ℂ[X] := X ^ 2 * q
    let R : ℂ[X] := X ^ 2 * r
    have he : Matrix.of (entry (aeval A Q + aeval A R)) =
        Matrix.of (entry (aeval A Q)) + Matrix.of (entry (aeval A R)) := by
      ext i j
      exact entry_add _ _ _ _
    rw [he, cellAction_add_matrix, add_apply]
    exact (Lp.coeFn_add _ _).trans (hq.add hr)
  | monomial k c =>
    simp only [X_pow_mul_monomial, aeval_monomial, ← Algebra.smul_def]
    have he : Matrix.of (entry (c • (A ^ (k + 2)))) = c • Matrix.of (entry (A ^ (k + 2))) := by
      ext i j
      exact entry_smul _ _ _ _
    rw [he, cellAction_smul_matrix, smul_apply]
    refine (Lp.coeFn_smul c _).trans ?_
    filter_upwards [realize_pow_succ_ae n A hA f (k + 1)] with x hx
    exact congrArg (c * ·) hx

theorem realize_polynomial_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (s : Stage n)
    (G : MatrixOp (dim n)) (hG : Bound (weights n) G 1) (q : ℂ[X])
    (hq : aeval s.op (X ^ 2 * q) = G) :
    aeval (realize (p := p) n s.op s.bound_one) (X ^ 2 * q) = realize n G hG := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have h := realize_square_polynomial n s.op s.bound_one q f
  rw [hq] at h
  exact h.trans (realize_coe n G hG f).symm

/-- All exponents share the same coefficient budget and perturbation estimate. -/
theorem exists_polynomial_close {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Space p →L[ℂ] Space p)
    (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (n : ℕ) (G : MatrixOp (dim n)) (hG : Bound (weights n) G 1)
    (hi : G ∈ squareIdeal (normStages n).op) :
    ∃ q : ℂ[X], ‖aeval T (X ^ 2 * q) - realize n G hG‖ ≤ PositiveSchedule.gamma n := by
  let := space_nontrivial p
  let D := normLimitData p
  obtain ⟨U, hU, _, _, htail⟩ := D.exists_limit
  have he : U = T := tendsto_nhds_unique hU hT
  subst U
  obtain ⟨q, hq, hc⟩ := PositiveSchedule.coeffBudget_spec (normStages n) G hi hG
  refine ⟨q, ?_⟩
  rw [← realize_polynomial_eq n (normStages n) G hG q hq]
  have h := Limit.norm_aeval_sub_le T (D.op n) hn (D.contract n) (X ^ 2 * q)
  apply h.trans
  change Assembler.coeffCost (X ^ 2 * q) * ‖T - D.op n‖ ≤ _
  exact (mul_le_mul hc (htail n) (norm_nonneg _) (by
    have := PositiveSchedule.coeffBudget_ge_one (normStages n)
    linarith)).trans (PositiveSchedule.polynomial_budget n)

end KomorebiLp.PositivePolynomialLimit
