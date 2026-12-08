import KomorebiLp.PositiveReach
import KomorebiLp.PositivePathSplit

/-! Pairing and mass estimates for the two half-cell copies at each depth. -/

namespace KomorebiLp.PositivePathPairing

open PositiveCompanion PositiveMatrixTower PositiveReach PositivePathSplit WeightedSuccessor
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] PositiveCompanion.dim

noncomputable def pull (n : ℕ) (b : Bool) (x : K (dim (n + 1))) : K (dim n) :=
  WithLp.toLp 2 (fun i => x (slotIndex (dim n) (.inl (i, b))))

@[simp] theorem pull_apply (n : ℕ) (b : Bool) (x : K (dim (n + 1))) (i : Fin (dim n)) :
    pull n b x i = x (slotIndex (dim n) (.inl (i, b))) := rfl

noncomputable def pullPath (n : ℕ) : (k : ℕ) → Path k → K (dim (n + k)) → K (dim n)
  | 0, _, x => x
  | k + 1, s, x => pullPath n k (Fin.tail s) (pull (n + k) (s 0) x)

noncomputable def mean : (k : ℕ) → (Path k → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => (mean k (fun s => f (Fin.cons false s)) +
      mean k (fun s => f (Fin.cons true s))) / 2

theorem mean_mono (k : ℕ) {f g : Path k → ℝ} (h : ∀ s, f s ≤ g s) : mean k f ≤ mean k g := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    exact div_le_div_of_nonneg_right (add_le_add (ih fun s => h _) (ih fun s => h _)) (by norm_num)

@[simp] theorem mean_const (k : ℕ) (c : ℝ) : mean k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mean, ih]; ring

theorem mean_add (k : ℕ) (f g : Path k → ℝ) :
    mean k (fun s => f s + g s) = mean k f + mean k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mean]; rw [ih, ih]; ring

theorem mean_mul (k : ℕ) (c : ℝ) (f : Path k → ℝ) :
    mean k (fun s => c * f s) = c * mean k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mean]; rw [ih, ih]; ring

theorem endpointMass_eq (n : ℕ) (b : Bool) (x : K (dim (n + 1))) :
    endpointMass n b x = mass (weights n) (pull n b x) / 2 := by
  unfold endpointMass mass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [pull_apply]
  change (cell (n + 1) (slotIndex (dim n) (.inl (i, b)))).length * _ =
    (cell n i).length * _ / 2
  rw [cell_copy_length]
  ring

theorem mean_pull_mass_le (n : ℕ) (x : K (dim (n + 1))) :
    (mass (weights n) (pull n false x) + mass (weights n) (pull n true x)) / 2 ≤
      mass (weights (n + 1)) x := by
  rw [add_div, ← endpointMass_eq, ← endpointMass_eq]
  unfold mass endpointMass
  conv_rhs => rw [← (slotIndex (dim n)).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  have h : 0 ≤ ∑ i : FreshSlot (dim n), weights (n + 1) (slotIndex (dim n) (.inr i)) *
      ‖x (slotIndex (dim n) (.inr i))‖ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (cell_length_pos (n + 1) _).le (norm_nonneg _)
  linarith only [h]

/-- The average mass of all the old-cell descendants is bounded by the total mass. -/
theorem mean_path_mass_le (n k : ℕ) (x : K (dim (n + k))) :
    mean k (fun s => mass (weights n) (pullPath n k s x)) ≤ mass (weights (n + k)) x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [mean, pullPath, Fin.cons_zero, Fin.tail_cons]
    exact (div_le_div_of_nonneg_right
      (add_le_add (ih (pull (n + k) false x)) (ih (pull (n + k) true x))) (by norm_num)).trans
      (mean_pull_mass_le (n + k) x)

private theorem dualBlock_copy (n : ℕ) (A B : MatrixOp (dim n))
    (x : K (dim (n + 1))) (i : Fin (dim n)) (b : Bool) :
    ((standardCopies (dim n)).dualBlock A B x) (slotIndex (dim n) (.inl (i, b))) =
      (if b then B else A) (pull n b x) i := by
  conv_lhs => rw [apply_eq_sum_entry, ← (slotIndex (dim n)).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [apply_eq_sum_entry]
  cases b <;> simp [copy_entry, fresh_col]

theorem pair_dualBlock (n : ℕ) (A B : MatrixOp (dim n)) (x y : K (dim (n + 1))) :
    pair (weights (n + 1)) ((standardCopies (dim n)).dualBlock A B x) y =
      (pair (weights n) (A (pull n false x)) (pull n false y) +
        pair (weights n) (B (pull n true x)) (pull n true y)) / 2 := by
  let U := (standardCopies (dim n)).dualBlock A B
  have hz (i : FreshSlot (dim n)) : (U x) (slotIndex (dim n) (.inr i)) = 0 := by
    rw [apply_eq_sum_entry]
    simp [U, fresh_row]
  unfold pair
  rw [← (slotIndex (dim n)).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hw (i : Fin (dim n)) (b : Bool) :
      weights (n + 1) (slotIndex (dim n) (.inl (i, b))) = weights n i / 2 :=
    cell_copy_length n i b
  change (∑ i, ∑ b, (weights (n + 1) (slotIndex (dim n) (.inl (i, b))) : ℂ) *
      (U x) (slotIndex (dim n) (.inl (i, b))) * y (slotIndex (dim n) (.inl (i, b)))) +
      (∑ i, (weights (n + 1) (slotIndex (dim n) (.inr i)) : ℂ) *
        (U x) (slotIndex (dim n) (.inr i)) * y (slotIndex (dim n) (.inr i))) = _
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_bool,
    Finset.sum_add_distrib, hw, U, dualBlock_copy, Bool.false_eq_true, ite_false, ite_true]
  rw [add_div, Finset.sum_div, Finset.sum_div]
  conv_rhs => rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [pull_apply, Complex.ofReal_div, Complex.ofReal_ofNat] <;> ring

theorem pair_assemble_re (n k : ℕ) (leaf : Path k → MatrixOp (dim n)) (x y : K (dim (n + k))) :
    (pair (weights (n + k)) (assemble n k leaf x) y).re =
      mean k (fun s => (pair (weights n) (leaf s (pullPath n k s x)) (pullPath n k s y)).re) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [assemble]
    change (pair (weights (n + k + 1))
      ((standardCopies (dim (n + k))).dualBlock (assemble n k (fun s => leaf (Fin.cons false s)))
        (assemble n k (fun s => leaf (Fin.cons true s))) x) y).re = _
    rw [pair_dualBlock (n + k)]
    simp only [Complex.div_ofNat_re, Complex.add_re, ih, mean, pullPath, Fin.cons_zero, Fin.tail_cons]

end KomorebiLp.PositivePathPairing
