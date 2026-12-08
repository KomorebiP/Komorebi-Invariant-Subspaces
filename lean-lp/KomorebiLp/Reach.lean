import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! The finite coefficient mechanisms in the separation proof. -/

namespace KomorebiLp
namespace Reach

open scoped BigOperators

theorem convolution_at_first {R : Type*} [Semiring R] (a b : ℕ → R) (i j : ℕ)
    (ha : ∀ k < i, a k = 0) (hb : ∀ k < j, b k = 0) :
    ∑ k ∈ Finset.range (i + j + 1), a k * b (i + j - k) = a i * b j := by
  have he : i + j - i = j := by omega
  calc
    _ = a i * b (i + j - i) := by
      apply Finset.sum_eq_single i
      · intro k hk hki
        have hk' := Finset.mem_range.mp hk
        by_cases h : k < i
        · rw [ha k h, zero_mul]
        · rw [hb (i + j - k) (by omega), mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_range.mpr (by omega)))
    _ = _ := by rw [he]

theorem first_coefficient_detects {R : Type*} [Semiring R] [NoZeroDivisors R]
    (a b : ℕ → R) (i j : ℕ)
    (ha : ∀ k < i, a k = 0) (hb : ∀ k < j, b k = 0)
    (hai : a i ≠ 0) (hbj : b j ≠ 0) :
    (∑ k ∈ Finset.range (i + j + 1), a k * b (i + j - k)) ≠ 0 := by
  rw [convolution_at_first a b i j ha hb]
  exact mul_ne_zero hai hbj

/-- The two first-index sequences have a simultaneous stationary step.
In the finite separation proof their initial sizes are at most B - 1. -/
theorem stationary_indices (f g : ℕ → ℕ) (hf : Antitone f) (hg : Antitone g) :
    ∃ k < f 0 + g 0 + 1, f (k + 1) = f k ∧ g (k + 1) = g k := by
  by_contra h
  push Not at h
  have step (k : ℕ) (hk : k < f 0 + g 0 + 1) : f (k + 1) + g (k + 1) < f k + g k := by
    have hm₁ : f (k + 1) ≤ f k := hf (Nat.le_succ k)
    have hm₂ : g (k + 1) ≤ g k := hg (Nat.le_succ k)
    by_contra hge
    have he₁ : f (k + 1) = f k := by omega
    have he₂ : g (k + 1) = g k := by omega
    exact h k hk he₁ he₂
  have bound (k : ℕ) (hk : k ≤ f 0 + g 0 + 1) : f k + g k + k ≤ f 0 + g 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := ih (by omega)
      have hs := step k (by omega)
      omega
  have hlast := bound (f 0 + g 0 + 1) le_rfl
  omega

/-- Lower bound on a convolution coefficient with one distinguished summand. -/
theorem convolution_lower {R : Type*} [NormedField R] (a b : ℕ → R) (i j : ℕ)
    (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hai : r ≤ ‖a i‖) (hbj : r ≤ ‖b j‖)
    (hrest : ∀ l ≤ i + j, l ≠ i → ‖a l * b (i + j - l)‖ ≤ e) :
    r ^ 2 - ((i + j + 1 : ℕ) : ℝ) * e ≤
      ‖∑ l ∈ Finset.range (i + j + 1), a l * b (i + j - l)‖ := by
  let s := Finset.range (i + j + 1)
  let f (l : ℕ) := a l * b (i + j - l)
  have hi : i ∈ s := Finset.mem_range.mpr (by omega)
  have hcard : ((s.erase i).card : ℝ) ≤ ((i + j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show (s.erase i).card ≤ i + j + 1 by
      rw [← Finset.card_range (i + j + 1)]
      exact Finset.card_le_card (Finset.erase_subset i s))
  have htail : ‖∑ l ∈ s.erase i, f l‖ ≤ ((i + j + 1 : ℕ) : ℝ) * e := by
    calc
      _ ≤ ∑ l ∈ s.erase i, ‖f l‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ s.erase i, e := by
        apply Finset.sum_le_sum
        intro l hl
        have hrange := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
        exact hrest l (by omega) (Finset.ne_of_mem_erase hl)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcard he
  have hprincipal : r ^ 2 ≤ ‖f i‖ := by
    rw [show f i = a i * b j by dsimp [f]; rw [show i + j - i = j by omega], norm_mul, pow_two]
    exact mul_le_mul hai hbj hr (norm_nonneg _)
  have hsplit : (∑ l ∈ s.erase i, f l) + f i = ∑ l ∈ s, f l :=
    Finset.sum_erase_add s f hi
  have htri : ‖f i‖ ≤ ‖∑ l ∈ s, f l‖ + ‖∑ l ∈ s.erase i, f l‖ := by
    have heq : f i = (∑ l ∈ s, f l) - ∑ l ∈ s.erase i, f l := by
      rw [← hsplit, add_sub_cancel_left]
    simpa only [← heq] using norm_sub_le (∑ l ∈ s, f l) (∑ l ∈ s.erase i, f l)
  change _ ≤ ‖∑ l ∈ s, f l‖
  linarith

end Reach
end KomorebiLp
