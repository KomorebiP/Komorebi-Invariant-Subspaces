import KomorebiLp.Fibers
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

/-! Weighted endpoint estimates for the positive tower in cell-value coordinates. -/

namespace KomorebiLp.WeightedEndpoints

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def weightedMass (w x : ι → ℝ) : ℝ := ∑ i, w i * |x i|

def absoluteRow (A : Matrix ι κ ℝ) (i : ι) : ℝ := ∑ j, |A i j|

def absoluteColumn (w : ι → ℝ) (A : Matrix ι κ ℝ) (j : κ) : ℝ :=
  ∑ i, w i * |A i j|

omit [Fintype ι] in
/-- A bound for each absolute row controls the action on bounded cell values. -/
theorem abs_mulVec_le_of_row (A : Matrix ι κ ℝ) (x : κ → ℝ) (M R : ℝ)
    (hM : 0 ≤ M) (hx : ∀ j, |x j| ≤ M) (hA : ∀ i, absoluteRow A i ≤ R) (i : ι) :
    |(A *ᵥ x) i| ≤ R * M := by
  calc
    |(A *ᵥ x) i| ≤ ∑ j, |A i j * x j| := by
      simpa only [Matrix.mulVec, dotProduct] using
        (Finset.abs_sum_le_sum_abs (f := fun j => A i j * x j) Finset.univ)
    _ ≤ ∑ j, |A i j| * M := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = absoluteRow A i * M := (Finset.sum_mul ..).symm
    _ ≤ R * M := mul_le_mul_of_nonneg_right (hA i) hM

/-- The absolute-column bound is the weighted \( \ell^1 \) estimate. -/
theorem weightedMass_mulVec_le_of_column (w : ι → ℝ) (u : κ → ℝ)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (R : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ j, absoluteColumn w A j ≤ R * u j) :
    weightedMass w (A *ᵥ x) ≤ R * weightedMass u x := by
  unfold weightedMass
  calc
    _ ≤ ∑ i, w i * ∑ j, |A i j * x j| := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      simpa only [Matrix.mulVec, dotProduct] using
        (Finset.abs_sum_le_sum_abs (f := fun j => A i j * x j) Finset.univ)
    _ = ∑ j, absoluteColumn w A j * |x j| := by
      simp only [abs_mul, Finset.mul_sum, absoluteColumn, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j, R * (u j * |x j|) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA j) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

def weightedPair (w x y : ι → ℝ) : ℝ := ∑ i, w i * x i * y i

noncomputable def weightedTranspose (w : ι → ℝ) (u : κ → ℝ) (A : Matrix ι κ ℝ) :
    Matrix κ ι ℝ := fun j i => (w i / u j) * A i j

/-- The cell weights appear on opposite sides of the adjoint matrix. -/
theorem weightedPair_mulVec (w : ι → ℝ) (u : κ → ℝ) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (y : ι → ℝ) (hu : ∀ j, u j ≠ 0) :
    weightedPair w (A *ᵥ x) y = weightedPair u x (weightedTranspose w u A *ᵥ y) := by
  simp only [weightedPair, weightedTranspose, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hu j]

/-- Two families with small mean \( \ell^1 \) errors have a common set of good paths. -/
theorem good_mass_two_l1_errors (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwt : ∑ i, w i = 1) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hmeanA : Fibers.mean w a ≤ 1 / 64) (hmeanB : Fibers.mean w b ≤ 1 / 64) :
    3 / 4 ≤ Fibers.mass w (fun i => a i ≤ 1 / 8 ∧ b i ≤ 1 / 8) := by
  classical
  let P (i : ι) := a i ≤ 1 / 8 ∧ b i ≤ 1 / 8
  have hcost : Fibers.mean w (fun i => if P i then 0 else 1) ≤
      Fibers.mean w (fun i => 8 * (a i + b i)) := by
    apply Fibers.mean_mono _ _ _ hw
    intro i
    by_cases hi : P i
    · rw [ite_eq_left hi]
      linarith [ha i, hb i]
    · rw [ite_eq_right hi]
      change ¬ (a i ≤ 1 / 8 ∧ b i ≤ 1 / 8) at hi
      rcases not_and_or.mp hi with h | h
      · linarith [lt_of_not_ge h, hb i]
      · linarith [lt_of_not_ge h, ha i]
  rw [Fibers.mean_mul, Fibers.mean_add] at hcost
  have htot : Fibers.mass w P + Fibers.mean w (fun i => if P i then 0 else 1) = 1 := by
    unfold Fibers.mass
    rw [← Fibers.mean_add]
    calc
      _ = Fibers.mean w (fun _ => 1) := by
        unfold Fibers.mean
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : P i <;> simp [hi]
      _ = 1 := by simpa [Fibers.mean] using hwt
  change 3 / 4 ≤ Fibers.mass w P
  linarith

end KomorebiLp.WeightedEndpoints
