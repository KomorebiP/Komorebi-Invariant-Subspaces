import KomorebiLp.Fibers
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Bound bad dual fibers by varying the weights of one primal norming test. -/

namespace KomorebiLp.ScalarFiber

open Fibers Filter
open scoped Topology BigOperators

theorem small_decrease (r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (3 / 4) * r * t ≤ 1 - (1 - t) ^ r := by
  let f (t : ℝ) := 1 - (1 - t) ^ r
  have hf₀ : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub (hasDerivAt_id (0 : ℝ)) using 1 <;>
      first | rfl | norm_num
  have hf : HasDerivAt f r 0 := by
    have hp := Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0)) (p := r)
    convert (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub (hp.comp 0 hf₀) using 1 <;>
      first | rfl | norm_num
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (1 - (1 - t) ^ r)) (𝓝[>] 0) (𝓝 r) := by
    simpa [f, smul_eq_mul] using hf.tendsto_slope_zero_right
  have hl := hlim.eventually_const_lt (show (3 / 4) * r < r by linarith)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, hclose, ht₀, ht₁⟩ := (hl.and ht).exists
  exact ⟨t, ht₀, ht₁, (by
    rw [← div_eq_inv_mul] at hclose
    linarith [(lt_div_iff₀ ht₀).mp hclose])⟩

/-- If a primal test nearly norms the functional, few copies of that test can
have small pairing. The hypothesis is about primal reweighting only. -/
theorem dual_bad_mass_of_weights (r : ℝ) (hr : 1 ≤ r) :
    ∃ η > (0 : ℝ), ∀ (ι : Type*) [Fintype ι] (w z : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      1 - η ≤ mean w z →
      (∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) →
        mean w (fun i => a i * z i) ≤ (mean w (fun i => a i ^ r)) ^ (1 / r)) →
      mass w (fun i => z i ≤ 1 / 2) ≤ 1 / 16 := by
  classical
  have hr₀ : 0 < r := by linarith
  obtain ⟨t, ht₀, ht₁, ht⟩ := small_decrease r hr₀
  refine ⟨t / 64, by positivity, ?_⟩
  intro ι _ w z hw hw₁ hz htest
  let P (i : ι) : Prop := z i ≤ 1 / 2
  let m := mass w P
  let a (i : ι) := if P i then 1 - t else 1
  have hm₀ : 0 ≤ m := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (show 0 ≤ (if P i then (1 : ℝ) else 0) by split_ifs <;> norm_num)
  have hm₁ : m ≤ 1 := by
    unfold m mass
    calc
      _ ≤ mean w (fun _ => 1) := mean_mono _ _ _ hw fun i => by split_ifs <;> norm_num
      _ = 1 := by simpa [mean] using hw₁
  have ha₀ (i : ι) : 0 ≤ a i := by unfold a; split_ifs <;> linarith
  have ha₁ (i : ι) : a i ≤ 1 := by unfold a; split_ifs <;> linarith
  let u := 1 - (1 - t) ^ r
  have hu₀ : 0 ≤ u := sub_nonneg.mpr (Real.rpow_le_one (by linarith) (by linarith) hr₀.le)
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 - t) r]
  have hpow : mean w (fun i => a i ^ r) = 1 - m * u := by
    have he : (fun i => a i ^ r) = fun i => 1 - u * (if P i then 1 else 0) := by
      funext i
      by_cases h : P i <;> simp [a, u, h]
    rw [he, mean_sub, mean_mul]
    have h1 : mean w (fun _ => 1) = 1 := by simpa [mean] using hw₁
    rw [h1, mul_comm]
    rfl
  have hdiff : mean w (fun i => z i - a i * z i) ≤ t / 2 * m := by
    unfold m mass
    rw [← mean_mul]
    apply mean_mono _ _ _ hw
    intro i
    by_cases hi : P i
    · have hz' : z i ≤ 1 / 2 := hi
      simp only [a, hi, ite_true, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left hz' ht₀.le]
    · simp [a, hi]
  have hlin : (1 - m * u) ^ (1 / r) ≤ 1 - (1 / r) * (m * u) := by
    have hm : m * u ≤ 1 := by nlinarith [mul_le_mul hm₁ hu₁ hu₀ zero_le_one]
    have hbern := rpow_one_add_le_one_add_mul_self (s := -(m * u)) (by linarith)
      (p := 1 / r) (by positivity) ((div_le_one₀ hr₀).mpr hr)
    simpa only [sub_eq_add_neg, neg_mul, mul_neg, mul_comm (m * u) (1 / r)] using hbern
  have hmain := (htest a ha₀ ha₁).trans (hpow ▸ hlin)
  have hdec : 3 / 4 * t ≤ (1 / r) * u := by
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hr₀).mpr
    dsimp [u]
    linarith
  have hloss : m * (3 / 4 * t) ≤ (1 / r) * (m * u) := by
    calc
      _ ≤ m * ((1 / r) * u) := mul_le_mul_of_nonneg_left hdec hm₀
      _ = _ := by ring
  rw [mean_sub] at hdiff
  change m ≤ 1 / 16
  by_contra! h
  have h' := mul_lt_mul_of_pos_left h ht₀
  nlinarith

end KomorebiLp.ScalarFiber
