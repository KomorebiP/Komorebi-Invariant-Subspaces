import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Real companion blocks

The lemmas work over any commutative coefficient ring. In the real construction
that ring can be taken to be the truncated polynomial algebra at the old block.
-/

namespace KomorebiLp
namespace RealBlocks

open Matrix Polynomial

variable {R : Type*} [CommRing R]

/-- Real companion block for the formal roots a*x ± i*b*x. -/
def companion (a b x u τ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a * x, -(b ^ 2 * x ^ 2 * u); τ, a * x]

theorem det_sub_companion (z a b x u τ : R) (h : u * τ = 1) :
    Matrix.det (!![z - a * x, b ^ 2 * x ^ 2 * u; -τ, z - a * x] :
      Matrix (Fin 2) (Fin 2) R) = (z - a * x) ^ 2 + b ^ 2 * x ^ 2 := by
  rw [Matrix.det_fin_two]
  change (z - a * x) * (z - a * x) - (b ^ 2 * x ^ 2 * u) * (-τ) = _
  calc
    _ = (z - a * x) ^ 2 + (b ^ 2 * x ^ 2) * (u * τ) := by ring
    _ = _ := by rw [h, mul_one]

theorem charpoly_companion (a b x u τ : R) (h : u * τ = 1) :
    (companion a b x u τ).charpoly =
      (X - C (a * x)) ^ 2 + C (b ^ 2 * x ^ 2) := by
  have hM : (companion a b x u τ).charmatrix =
      !![X - C (a * x), C b ^ 2 * C x ^ 2 * C u;
        -(C τ), X - C (a * x)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [companion, map_mul, map_pow]
  rw [Matrix.charpoly, hM]
  have hu : C u * C τ = (1 : R[X]) := by rw [← map_mul, h, map_one]
  simpa only [map_mul, map_pow] using
    (det_sub_companion X (C a) (C b) (C x) (C u) (C τ) hu)

theorem conjugate_factor (a b z ι : R) (hι : ι ^ 2 = -1) :
    (z - (a + ι * b)) * (z - (a - ι * b)) = (z - a) ^ 2 + b ^ 2 := by
  calc
    _ = (z - a) ^ 2 - ι ^ 2 * b ^ 2 := by ring
    _ = _ := by rw [hι]; ring

section Homogenize

open LaurentPolynomial

/-- The multiplier congruence kills every nonleading characteristic coefficient
after replacing the old indeterminate by a nilpotent element. -/
theorem homogenize {J : Type*} (s : Finset J) (u : J → R) (x : R) (d : ℕ)
    (hx : x ^ d = 0)
    (hc : (Polynomial.X : R[X]) ^ d ∣
      (∏ j ∈ s, (1 - Polynomial.C (u j) * Polynomial.X)) - 1) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (u j * x))) = (Polynomial.X : R[X]) ^ s.card := by
  let v : LaurentPolynomial R := LaurentPolynomial.C x * T (-1)
  let ev : R[X] →ₐ[R] LaurentPolynomial R := Polynomial.aeval v
  have hv : v ^ d = 0 := by
    dsimp [v]
    rw [mul_pow, ← map_pow, hx, map_zero, zero_mul]
  obtain ⟨k, hk⟩ := hc
  have he : ev (∏ j ∈ s, (1 - Polynomial.C (u j) * Polynomial.X)) = 1 := by
    have h := congrArg ev hk
    simp only [map_sub, map_one, map_mul, map_pow] at h
    have hevX : ev X = v := Polynomial.aeval_X v
    rw [hevX, hv, zero_mul, sub_eq_zero] at h
    exact h
  apply Polynomial.toLaurent_injective
  rw [map_prod, map_pow, Polynomial.toLaurent_X]
  have hT : (T 1 : LaurentPolynomial R) * T (-1) = 1 := by
    rw [← T_add]
    norm_num
  have hf (j : J) :
      Polynomial.toLaurent (Polynomial.X - Polynomial.C (u j * x)) =
        T 1 * ev (1 - Polynomial.C (u j) * Polynomial.X) := by
    dsimp [ev, v]
    simp only [map_sub, map_one, map_mul, Polynomial.toLaurent_X,
      Polynomial.toLaurent_C, aeval_C, aeval_X, mul_sub, mul_one]
    rw [← LaurentPolynomial.C_eq_algebraMap]
    congr 1
    calc
      _ = (LaurentPolynomial.C (u j) * LaurentPolynomial.C x) * (T 1 * T (-1)) := by rw [hT, mul_one]
      _ = _ := by ring
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, ← map_prod, he, mul_one, Finset.prod_const]

/-- The homogeneous product identity also allows repeated multipliers. -/
theorem homogenize_multiset (s : Multiset R) (x : R) (d : ℕ) (hx : x ^ d = 0)
    (hc : (Polynomial.X : R[X]) ^ d ∣ (s.map fun u => 1 - Polynomial.C u * Polynomial.X).prod - 1) :
    (s.map fun u => Polynomial.X - Polynomial.C (u * x)).prod = (Polynomial.X : R[X]) ^ s.card := by
  rw [← Multiset.coe_toList s] at hc ⊢
  simp only [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card] at hc ⊢
  rw [← Fin.prod_univ_fun_getElem] at hc ⊢
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (homogenize (R := R) Finset.univ (fun i : Fin s.toList.length => s.toList[i.val]) x d hx hc)

end Homogenize

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The algebraic implication needed after cancellation of the characteristic factors. -/
theorem pow_eq_zero_of_charpoly (Y : Matrix n n R) (D : ℕ)
    (h : Y.charpoly = X ^ D) : Y ^ D = 0 := by
  have hY := Matrix.aeval_self_charpoly Y
  rw [h] at hY
  simpa only [map_pow, aeval_X] using hY

theorem lower_block_charpoly {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix m m R) :
    (Matrix.fromBlocks A 0 B C).charpoly = A.charpoly * C.charpoly :=
  Matrix.charpoly_fromBlocks_zero₁₂ A B C

/-- Complex splitting of the characteristic polynomial suffices for nilpotence
over the smaller coefficient ring, provided the coefficient map is injective. -/
theorem pow_eq_zero_of_mapped_multiplier_product {S : Type*} [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (Y : Matrix n n R)
    (s : Multiset S) (x : S) (d : ℕ) (hx : x ^ d = 0)
    (hc : (Polynomial.X : S[X]) ^ d ∣ (s.map fun u => 1 - Polynomial.C u * Polynomial.X).prod - 1)
    (hY : Y.charpoly.map f = (s.map fun u => Polynomial.X - Polynomial.C (u * x)).prod) :
    Y ^ s.card = 0 := by
  apply pow_eq_zero_of_charpoly
  apply Polynomial.map_injective f hf
  rw [Polynomial.map_pow, Polynomial.map_X, hY, homogenize_multiset s x d hx hc]

end RealBlocks
end KomorebiLp
