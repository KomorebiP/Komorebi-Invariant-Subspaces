import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! One coefficient-clearing step in the construction of small multipliers. -/

namespace KomorebiLp.Multipliers

open Polynomial
open scoped Polynomial

theorem square_dvd_power_remainder {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    a ^ 2 ∣ (1 - a) ^ m - (1 - (m : R) * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b * (1 - a) + (m : R), ?_⟩
    have hs : (1 - a) ^ m = a ^ 2 * b + (1 - (m : R) * a) := sub_eq_iff_eq_add.mp hb
    rw [pow_succ, hs, Nat.cast_succ]
    ring

theorem clear_one_coeff {R : Type*} [CommRing R] (P : R[X])
    (k m : ℕ) (a : R) (hk : 0 < k) (hP : P.coeff 0 = 1) (ha : (m : R) * a = P.coeff k) :
    let Q := P * (1 - C a * X ^ k) ^ m
    (∀ j < k, Q.coeff j = P.coeff j) ∧ Q.coeff k = 0 := by
  dsimp only
  let v : R[X] := C a * X ^ k
  let F : R[X] := (1 - v) ^ m - (1 - C (P.coeff k) * X ^ k)
  have he : (m : R[X]) * v = C (P.coeff k) * X ^ k := by
    rw [← ha, map_mul, map_natCast, ← mul_assoc]
  have hdiv : X ^ (k + 1) ∣ P * F := by
    have hrem : v ^ 2 ∣ F := by
      unfold F
      rw [← he]
      exact square_dvd_power_remainder v m
    obtain ⟨b, hb⟩ := hrem
    refine ⟨P * (C a ^ 2 * X ^ (k - 1) * b), ?_⟩
    rw [hb, show v ^ 2 = C a ^ 2 * X ^ (k + 1) * X ^ (k - 1) by
      rw [show v = C a * X ^ k by rfl, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      congr 2
      omega]
    ring
  have hc (j : ℕ) (hj : j < k + 1) : (P * F).coeff j = 0 :=
    (Polynomial.X_pow_dvd_iff.mp hdiv) j hj
  have hQ : P * (1 - v) ^ m = P * F + (P - (C (P.coeff k) * P) * X ^ k) := by
    unfold F
    ring
  change (∀ j < k, (P * (1 - v) ^ m).coeff j = P.coeff j) ∧
    (P * (1 - v) ^ m).coeff k = 0
  rw [hQ]
  constructor
  · intro j hj
    rw [coeff_add, hc j (by omega), zero_add, coeff_sub,
      coeff_mul_X_pow', ite_eq_right (by omega : ¬ k ≤ j), sub_zero]
  · rw [coeff_add, hc k (by omega), zero_add, coeff_sub, coeff_mul_X_pow',
      ite_eq_left le_rfl, Nat.sub_self, coeff_C_mul, hP, mul_one, sub_self]

end KomorebiLp.Multipliers
