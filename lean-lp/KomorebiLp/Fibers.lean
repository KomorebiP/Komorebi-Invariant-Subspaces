import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Finite weighted estimates used to select the two endpoint fibers. -/

namespace KomorebiLp
namespace Fibers

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def mean (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

theorem mean_mono (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem mean_add (w f g : ι → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (w f g : ι → ℝ) :
    mean w (fun i => f i - g i) = mean w f - mean w g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul (w f : ι → ℝ) (t : ℝ) :
    mean w (fun i => t * f i) = t * mean w f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_sum {κ : Type*} [Fintype κ] (w : ι → ℝ) (f : κ → ι → ℝ) :
    mean w (fun i => ∑ j, f j i) = ∑ j, mean w (f j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def mass (w : ι → ℝ) (P : ι → Prop) : ℝ := by
  classical
  exact mean w (fun i => if P i then 1 else 0)

theorem markov (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i)
    (t : ℝ) : t * mass w (fun i => t ≤ f i) ≤ mean w f := by
  classical
  unfold mass
  rw [← mean_mul]
  apply mean_mono _ _ _ hw
  intro i
  by_cases ht : t ≤ f i
  · simp [ht]
  · simp [ht, hf i]

/-- The four bad path costs each have mean ≤ 1/8. Their simultaneous complement
has mass ≥ 1/2, even when the individual conditions are dependent. -/
theorem good_mass (w : ι → ℝ) (c : Fin 4 → ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (hc : ∀ j i, 0 ≤ c j i)
    (hmean : ∀ j, mean w (c j) ≤ 1 / 8) :
    1 / 2 ≤ mass w (fun i => ∀ j, c j i < 1) := by
  classical
  let P (i : ι) : Prop := ∀ j, c j i < 1
  have hbad : mean w (fun i => if P i then 0 else 1) ≤ 1 / 2 := by
    calc
      _ ≤ mean w (fun i => ∑ j, c j i) := by
        apply mean_mono _ _ _ hw
        intro i
        by_cases hi : P i
        · rw [ite_eq_left hi]
          exact Finset.sum_nonneg (fun j _ => hc j i)
        · have ⟨j, hj⟩ : ∃ j, 1 ≤ c j i := by
            simpa only [P, not_forall, not_lt] using hi
          rw [ite_eq_right hi]
          exact hj.trans
            (Finset.single_le_sum (f := fun j => c j i) (fun j _ => hc j i)
              (Finset.mem_univ j))
      _ = ∑ j, mean w (c j) := mean_sum w c
      _ ≤ ∑ _j : Fin 4, (1 / 8 : ℝ) := Finset.sum_le_sum (fun j _ => hmean j)
      _ = 1 / 2 := by norm_num
  have htot : mass w P + mean w (fun i => if P i then 0 else 1) = 1 := by
    unfold mass
    rw [← mean_add]
    calc
      _ = mean w (fun _ => 1) := by
        unfold mean
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : P i <;> simp [hi]
      _ = 1 := by simpa [mean] using hw₁
  change 1 / 2 ≤ mass w P
  linarith

noncomputable def defect (q z : ℝ) : ℝ := |z| ^ q - 1 - q * (z - 1)

private noncomputable def posDefect (q z : ℝ) : ℝ := z ^ q - 1 - q * (z - 1)

private theorem posDefect_deriv {q : ℝ} (hq : 1 ≤ q) (z : ℝ) :
    HasDerivAt (posDefect q) (q * z ^ (q - 1) - q) z := by
  change HasDerivAt ((fun y : ℝ => y ^ q - 1) - fun y => q * (y - 1)) (q * z ^ (q - 1) - q) z
  simpa only [id_eq, mul_one] using ((Real.hasDerivAt_rpow_const (x := z) (p := q)
    (Or.inr hq)).sub_const 1).sub (((hasDerivAt_id z).sub_const 1).const_mul q)

private theorem posDefect_continuous {q : ℝ} (hq : 0 ≤ q) :
    Continuous (posDefect q) :=
  ((Real.continuous_rpow_const hq).sub continuous_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const))

private theorem posDefect_strictAnti {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (posDefect q) (Set.Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (posDefect_continuous (by linarith : 0 ≤ q)).continuousOn
  intro z hz
  rw [(posDefect_deriv hq.le z).deriv]
  have hz' : z ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hz
  have he : z ^ (q - 1) < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hz'.1.le hz'.2 (sub_pos.mpr hq)
  nlinarith [mul_lt_mul_of_pos_left he (by linarith : 0 < q)]

private theorem posDefect_mono {q : ℝ} (hq : 1 < q) :
    MonotoneOn (posDefect q) (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (posDefect_continuous (by linarith : 0 ≤ q)).continuousOn
  · exact fun z _ => (posDefect_deriv hq.le z).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(posDefect_deriv hq.le z).deriv]
    have hz' : 1 ≤ z := interior_subset hz
    have he := Real.one_le_rpow hz' (sub_nonneg.mpr hq.le)
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ q)]

theorem defect_nonneg {q : ℝ} (hq : 1 < q) (z : ℝ) : 0 ≤ defect q z := by
  have h1 : posDefect q 1 = 0 := by simp [posDefect]
  by_cases hz : 0 ≤ z
  · rw [defect, abs_of_nonneg hz]
    change 0 ≤ posDefect q z
    by_cases hle : z ≤ 1
    · rw [← h1]
      exact (posDefect_strictAnti hq).antitoneOn ⟨hz, hle⟩ (by simp) hle
    · rw [← h1]
      exact posDefect_mono hq (by simp) (le_of_not_ge hle) (le_of_not_ge hle)
  · have h0 := (posDefect_strictAnti hq).antitoneOn
        (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
        (show (0 : ℝ) ≤ 1 by norm_num)
    rw [h1, posDefect, Real.zero_rpow (by linarith : q ≠ 0)] at h0
    unfold defect
    nlinarith [Real.rpow_nonneg (abs_nonneg z) q,
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ q) (le_of_not_ge hz)]

theorem defect_half_pos {q : ℝ} (hq : 1 < q) : 0 < defect q (1 / 2) := by
  have h := posDefect_strictAnti hq
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  simpa [defect, posDefect, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] using h

theorem defect_half_le {q z : ℝ} (hq : 1 < q) (hz : z ≤ 1 / 2) :
    defect q (1 / 2) ≤ defect q z := by
  have hhalf : defect q (1 / 2) = posDefect q (1 / 2) := by
    simp [defect, posDefect]
  rw [hhalf]
  by_cases hn : 0 ≤ z
  · simpa [defect, posDefect, abs_of_nonneg hn] using
      (posDefect_strictAnti hq).antitoneOn ⟨hn, hz.trans (by norm_num)⟩ (by norm_num) hz
  · have h₀ := (posDefect_strictAnti hq).antitoneOn
        (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply h₀.trans
    rw [posDefect, Real.zero_rpow (by linarith : q ≠ 0), defect]
    nlinarith [Real.rpow_nonneg (abs_nonneg z) q,
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ q) (le_of_not_ge hn)]

/-- The real-power calculation of the expected supporting-line defect. -/
theorem mean_defect_le (w z : ι → ℝ) (q η : ℝ) (hq : 0 ≤ q)
    (hw₁ : ∑ i, w i = 1)
    (hmoment : mean w (fun i => |z i| ^ q) ≤ 1)
    (hmean : 1 - η ≤ mean w z) :
    mean w (fun i => defect q (z i)) ≤ q * η := by
  have hone : mean w (fun _ => 1) = 1 := by simpa [mean] using hw₁
  change mean w (fun i => |z i| ^ q - 1 - q * (z i - 1)) ≤ q * η
  rw [mean_sub, mean_sub, mean_mul, mean_sub, hone]
  linarith [mul_le_mul_of_nonneg_left hmean hq]

/-- Turning a positive mass of good paths into a uniform pairing. -/
theorem mean_pairing_ge (w f : ι → ℝ) (P : ι → Prop) (μ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hμ : 0 ≤ μ) (hmass : 1 / 2 ≤ mass w P)
    (hgood : ∀ i, P i → μ ≤ f i) (hbad : ∀ i, ¬ P i → 0 ≤ f i) :
    μ / 2 ≤ mean w f := by
  classical
  calc
    μ / 2 ≤ μ * mass w P := by linarith [mul_le_mul_of_nonneg_left hmass hμ]
    _ ≤ mean w f := by
      unfold mass
      rw [← mean_mul]
      apply mean_mono _ _ _ hw
      intro i
      by_cases hi : P i
      · simpa [hi] using hgood i hi
      · simpa [hi] using hbad i hi

/-- The finite-exponent step: use the supporting-line defect at level c.
The two pointwise hypotheses state the calculus bounds on that defect. -/
theorem dual_finite_bad_mass (w z : ι → ℝ) (q η c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hq : 0 ≤ q) (hc : 0 < c)
    (hmoment : mean w (fun i => |z i| ^ q) ≤ 1)
    (hmean : 1 - η ≤ mean w z)
    (hdefect : ∀ u, 0 ≤ defect q u)
    (hlevel : ∀ u ≤ 1 / 2, c ≤ defect q u) :
    mass w (fun i => z i ≤ 1 / 2) ≤ q * η / c := by
  classical
  have hle : c * mass w (fun i => z i ≤ 1 / 2) ≤ mean w (fun i => defect q (z i)) := by
    unfold mass
    rw [← mean_mul]
    apply mean_mono _ _ _ hw
    intro i
    by_cases hi : z i ≤ 1 / 2
    · rw [ite_eq_left hi, mul_one]
      exact hlevel (z i) hi
    · rw [ite_eq_right hi, mul_zero]
      exact hdefect (z i)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact hle.trans (mean_defect_le w z q η hq hw₁ hmoment hmean)

theorem dual_rpow_bad_mass (w z : ι → ℝ) (q η : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (hq : 1 < q)
    (hmoment : mean w (fun i => |z i| ^ q) ≤ 1)
    (hmean : 1 - η ≤ mean w z) :
    mass w (fun i => z i ≤ 1 / 2) ≤ q * η / defect q (1 / 2) :=
  dual_finite_bad_mass w z q η _ hw hw₁ (by linarith) (defect_half_pos hq)
    hmoment hmean (defect_nonneg hq) (fun _ hu => defect_half_le hq hu)

/-- Dual endpoint estimate when the dual exponent is infinite. -/
theorem dual_infty_bad_mass (w z : ι → ℝ) (η : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (hz : ∀ i, z i ≤ 1)
    (hmean : 1 - η ≤ mean w z) :
    mass w (fun i => z i ≤ 1 / 2) ≤ 2 * η := by
  have hmark := markov w (fun i => 1 - z i) hw (fun i => sub_nonneg.mpr (hz i)) (1 / 2)
  have he : (fun i => 1 / 2 ≤ 1 - z i) = fun i => z i ≤ 1 / 2 := by
    funext i
    apply propext
    constructor <;> intro hi <;> linarith
  rw [he, mean_sub] at hmark
  have hone : mean w (fun _ => 1) = 1 := by simpa [mean] using hw₁
  linarith

end Fibers
end KomorebiLp
