import KomorebiLp.CyclicBasis
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Polynomial reachability in a cyclic nilpotent block over either scalar field.
The Bezout argument follows the reach step in Anthropic's pinned `Minimal/Blocks.lean`. -/

namespace KomorebiLp.CyclicReach

open Polynomial Module
open scoped BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {n : ℕ}

theorem finite_eval (T : E →L[𝕜] E) (hT : T ^ n = 0) (q : 𝕜[X]) (v : E) :
    aeval T q v = ∑ i : Fin n, q.coeff i.val • (T ^ i.val) v := by
  let bound := q.natDegree + n + 1
  have hbound : q.natDegree < bound := by dsimp [bound]; omega
  have he := aeval_eq_sum_range' hbound T
  have hsum : (∑ i ∈ Finset.range n, q.coeff i • T ^ i) =
      ∑ i ∈ Finset.range bound, q.coeff i • T ^ i := by
    apply Finset.sum_subset (Finset.range_mono (by dsimp [bound]; omega))
    intro i _ hi
    have hi' : n ≤ i := by simpa using hi
    rw [pow_eq_zero_of_le hi' hT, smul_zero]
  rw [he, ← hsum, Finset.sum_range]
  simp only [sum_apply, smul_apply]

theorem evaluate_coeff (T : E →L[𝕜] E) (hT : T ^ n = 0) (e : E)
    (b : Basis (Fin n) 𝕜 E) (hb : ∀ i, b i = (T ^ i.val) e) (q : 𝕜[X]) (i : Fin n) :
    b.repr (aeval T q e) i = q.coeff i.val := by
  rw [finite_eval T hT]
  simp only [← hb, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, b.repr_self]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem evaluate_zero_iff (T : E →L[𝕜] E) (hT : T ^ n = 0) (e : E)
    (b : Basis (Fin n) 𝕜 E) (hb : ∀ i, b i = (T ^ i.val) e) (q : 𝕜[X]) :
    aeval T q e = 0 ↔ X ^ n ∣ q := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i hi
    rw [← evaluate_coeff T hT e b hb q (⟨i, hi⟩ : Fin n), h, map_zero]
    rfl
  · intro h
    rw [finite_eval T hT]
    exact Finset.sum_eq_zero fun i _ => by rw [h i.val i.isLt, zero_smul]

theorem exists_eval (T : E →L[𝕜] E) (hT : T ^ n = 0) (e : E)
    (b : Basis (Fin n) 𝕜 E) (hb : ∀ i, b i = (T ^ i.val) e) (v : E) :
    ∃ q : 𝕜[X], aeval T q e = v := by
  classical
  let q : 𝕜[X] := ∑ i : Fin n, monomial i.val (b.repr v i)
  have hc (i : Fin n) : q.coeff i.val = b.repr v i := by
    unfold q
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have he : j.val ≠ i.val := fun h => hj (Fin.ext h)
      simp [coeff_monomial, he]
    · simp
  refine ⟨q, b.repr.injective ?_⟩
  ext i
  rw [evaluate_coeff T hT e b hb, hc]

private theorem eval_pow_mul (T : E →L[𝕜] E) (k : ℕ) (f : 𝕜[X]) (x : E) :
    aeval T (X ^ k * f) x = (T ^ k) (aeval T f x) := by
  rw [map_mul, map_pow, aeval_X, mul_apply_eq_comp]

/-- If `v` lies outside the `k`-th range, its square-ideal orbit covers the `k`-th kernel. -/
theorem reach_kernel (T : E →L[𝕜] E) (hT : T ^ n = 0) (e : E)
    (b : Basis (Fin n) 𝕜 E) (hb : ∀ i, b i = (T ^ i.val) e)
    {k : ℕ} (hk : 2 * k + 1 ≤ n) (v w : E)
    (hv : ∀ u, (T ^ k) u ≠ v) (hw : (T ^ k) w = 0) :
    ∃ q : 𝕜[X], aeval T (X ^ 2 * q) v = w := by
  obtain ⟨f, rfl⟩ := exists_eval T hT e b hb v
  obtain ⟨g, rfl⟩ := exists_eval T hT e b hb w
  have hf : f ≠ 0 := by
    rintro rfl
    exact hv 0 (by simp)
  obtain ⟨j, u, hu, rfl⟩ := WfDvdMonoid.max_power_factor hf (irreducible_X (R := 𝕜))
  have hj : j < k := by
    by_contra! h
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    apply hv (aeval T (X ^ l * u) e)
    rw [← eval_pow_mul, pow_add, mul_assoc]
  have hg : X ^ n ∣ X ^ k * g := (evaluate_zero_iff T hT e b hb _).mp (by
    rw [eval_pow_mul, hw])
  obtain ⟨l, hl⟩ : ∃ l, n = k + (j + 2 + l) := ⟨n - k - (j + 2), by omega⟩
  have hgd : X ^ (j + 2 + l) ∣ g := by
    rw [hl, pow_add, mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)] at hg
    exact hg
  obtain ⟨r, rfl⟩ := hgd
  have hcop : IsCoprime ((X : 𝕜[X]) ^ n) u := ((irreducible_X (R := 𝕜)).coprime_iff_not_dvd.2 hu).pow_left
  obtain ⟨a, c, hac⟩ := hcop
  let q := X ^ l * r * c
  refine ⟨q, ?_⟩
  have he : aeval T ((X ^ 2 * q) * (X ^ j * u) - X ^ (j + 2 + l) * r) e = 0 := by
    apply (evaluate_zero_iff T hT e b hb _).mpr
    use -(a * (X ^ (j + 2 + l) * r))
    unfold q
    rw [pow_add (X : 𝕜[X]) (j + 2) l, pow_add (X : 𝕜[X]) j 2]
    linear_combination (X ^ j * X ^ 2 * X ^ l * r) * hac
  simpa only [map_sub, sub_apply, sub_eq_zero, map_mul, mul_apply_eq_comp] using he

end KomorebiLp.CyclicReach
