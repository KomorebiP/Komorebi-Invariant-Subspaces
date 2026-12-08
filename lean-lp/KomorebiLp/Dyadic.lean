import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The concrete dyadic cells used in the Lebesgue-space model. -/

namespace KomorebiLp.Dyadic

open MeasureTheory Set

noncomputable def cell (n k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)

theorem measurableSet_cell (n k : ℕ) : MeasurableSet (cell n k) := measurableSet_Ico

theorem volume_cell (n k : ℕ) :
    volume (cell n k) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
  rw [cell, Real.volume_Ico, ← sub_div, add_sub_cancel_left]

theorem cells_disjoint (n : ℕ) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (cell n k) (cell n l) := by
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  have before (a b : ℕ) (hab : a < b) : ((a : ℝ) + 1) / 2 ^ n ≤ (b : ℝ) / 2 ^ n := by
    apply (div_le_div_iff_of_pos_right hpos).mpr
    exact_mod_cast Nat.succ_le_of_lt hab
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hkl with h | h
  · exact ((hx.2.trans_le (before k l h)).not_ge hy.1)
  · exact ((hy.2.trans_le (before l k h)).not_ge hx.1)

theorem cell_bisect (n k : ℕ) :
    cell n k = cell (n + 1) (2 * k) ∪ cell (n + 1) (2 * k + 1) := by
  have hlo : (((2 * k : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  have hmid : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      (((2 * k + 1 : ℕ) : ℝ)) / 2 ^ (n + 1) := by
    push_cast
    rfl
  have hhi : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      ((k : ℝ) + 1) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  simp only [cell, hlo, hmid, hhi]
  ext x
  simp only [mem_union, mem_Ico]
  constructor
  · intro hx
    by_cases h : x < ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨le_of_not_gt h, hx.2⟩
  · have hpos : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    have h₁ : (k : ℝ) / 2 ^ n ≤ ((2 * k + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
      rw [← hlo]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      exact_mod_cast Nat.le_succ (2 * k)
    have h₂ : ((2 * k + 1 : ℕ) : ℝ) / 2 ^ (n + 1) ≤ ((k : ℝ) + 1) / 2 ^ n := by
      rw [← hhi]
      exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith)
    rintro (hx | hx)
    · exact ⟨hx.1, hx.2.trans_le h₂⟩
    · exact ⟨h₁.trans hx.1, hx.2⟩

end KomorebiLp.Dyadic
