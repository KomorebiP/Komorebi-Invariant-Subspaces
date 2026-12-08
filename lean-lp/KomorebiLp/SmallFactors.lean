import KomorebiLp.Multipliers
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Positivity

/-! Successive real coefficient cancellation and uniformly small complex roots. -/

namespace KomorebiLp.SmallFactors

open Polynomial
open scoped Polynomial ComplexConjugate

structure SmallFactor (r : ℝ) where
  k : ℕ
  m : ℕ
  a : ℝ
  k_pos : 0 < k
  m_pos : 0 < m
  a_bound : |a| ≤ r ^ k

noncomputable def SmallFactor.poly {r : ℝ} (f : SmallFactor r) : ℝ[X] :=
  (1 - C f.a * X ^ f.k) ^ f.m

theorem clear_all_coeffs (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ f : List (SmallFactor r),
      (X : ℝ[X]) ^ (n + 1) ∣ (1 - X ^ 2) * (f.map SmallFactor.poly).prod - 1 := by
  induction n with
  | zero =>
    refine ⟨[], (Polynomial.X_pow_dvd_iff.mpr fun j hj => ?_)⟩
    have hj' : j = 0 := by omega
    subst j
    simp [coeff_X_pow]
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    let k := n + 1
    let P : ℝ[X] := (1 - X ^ 2) * (f.map SmallFactor.poly).prod
    have hk : 0 < k := by omega
    have hf' := Polynomial.X_pow_dvd_iff.mp hf
    have hP0 : P.coeff 0 = 1 := by
      have h := hf' 0 hk
      change (P - 1).coeff 0 = 0 at h
      simpa [coeff_sub, sub_eq_zero] using h
    have hρ : 0 < r ^ k := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (|P.coeff k| / r ^ k)
    have hmR : 0 < (m : ℝ) := (by positivity : 0 ≤ |P.coeff k| / r ^ k).trans_lt hm
    let a := P.coeff k / (m : ℝ)
    have ha_bound : |a| ≤ r ^ k := by
      rw [show |a| = |P.coeff k| / (m : ℝ) by simp [a, abs_div, abs_of_pos hmR]]
      exact (div_le_iff₀ hmR).mpr (by
        rw [mul_comm]
        exact ((div_lt_iff₀ hρ).mp hm).le)
    have ha : (m : ℝ) * a = P.coeff k := by
      dsimp [a]
      rw [mul_div_cancel₀ _ hmR.ne']
    let last : SmallFactor r := ⟨k, m, a, hk, by exact_mod_cast hmR, ha_bound⟩
    refine ⟨f ++ [last], Polynomial.X_pow_dvd_iff.mpr fun j hj => ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc]
    change (P * (1 - C a * X ^ k) ^ m - 1).coeff j = 0
    have hc := Multipliers.clear_one_coeff P k m a hk hP0 ha
    dsimp only at hc
    by_cases hjk : j < k
    · rw [coeff_sub, hc.1 j hjk, ← coeff_sub]
      exact hf' j hjk
    · have he : j = k := by dsimp [k] at *; omega
      subst j
      rw [coeff_sub, hc.2, coeff_one, ite_eq_right hk.ne', sub_zero]

noncomputable def SmallFactor.rootPoly {r : ℝ} (f : SmallFactor r) : ℂ[X] :=
  X ^ f.k - C (f.a : ℂ)

theorem rootPoly_monic {r : ℝ} (f : SmallFactor r) : f.rootPoly.Monic := by
  unfold SmallFactor.rootPoly
  exact monic_X_pow_sub_C (f.a : ℂ) f.k_pos.ne'

theorem root_bound {r : ℝ} (hr : 0 ≤ r) (f : SmallFactor r)
    {z : ℂ} (hz : z ∈ f.rootPoly.roots) : ‖z‖ ≤ r := by
  rw [mem_roots (rootPoly_monic f).ne_zero, IsRoot.def] at hz
  have he : z ^ f.k = (f.a : ℂ) := by
    simpa [SmallFactor.rootPoly, sub_eq_zero] using hz
  have hnorm : ‖z‖ ^ f.k = |f.a| := by
    rw [← norm_pow, he, Complex.norm_real, Real.norm_eq_abs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr f.k_pos.ne').mp
    (hnorm ▸ f.a_bound)

theorem rootPoly_factor {r : ℝ} (f : SmallFactor r) :
    f.rootPoly = (f.rootPoly.roots.map fun z => X - C z).prod :=
  (IsAlgClosed.splits f.rootPoly).eq_prod_roots_of_monic (rootPoly_monic f)

theorem rootPoly_conj {r : ℝ} (f : SmallFactor r) :
    f.rootPoly.roots.map (starRingEnd ℂ) = f.rootPoly.roots := by
  have hm : f.rootPoly.map (starRingEnd ℂ) = f.rootPoly := by
    simp [SmallFactor.rootPoly, Polynomial.map_sub, Polynomial.map_pow]
  calc
    _ = (f.rootPoly.map (starRingEnd ℂ)).roots :=
      ((IsAlgClosed.splits f.rootPoly).roots_map_of_injective
        (starRingEnd ℂ).injective).symm
    _ = _ := congrArg Polynomial.roots hm

end KomorebiLp.SmallFactors
