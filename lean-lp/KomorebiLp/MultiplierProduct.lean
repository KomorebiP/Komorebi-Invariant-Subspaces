import KomorebiLp.RootPairs
import Mathlib.Algebra.Polynomial.Reverse

/-! The full small-multiplier product, with a conjugation-invariant multiset. -/

namespace KomorebiLp.MultiplierProduct

open Polynomial
open scoped Polynomial ComplexConjugate

private noncomputable def revHom : ℂ[X] →* ℂ[X] where
  toFun := reverse
  map_one' := by change reverse (1 : ℂ[X]) = 1; simp [reverse]
  map_mul' := reverse_mul_of_domain

private theorem reverse_binomial (k : ℕ) (a : ℂ) :
    reverse (X ^ k - C a) = 1 - C a * X ^ k := by
  rw [reverse, natDegree_X_pow_sub_C, reflect_sub, reflect_monomial, reflect_C,
    revAt_le le_rfl, Nat.sub_self, pow_zero]

private noncomputable def linearFactor (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun z => 1 - C z * X).prod

private theorem map_repeat {α β : Type*} (f : α → β) (s : Multiset α) (m : ℕ) :
    (m • s).map f = m • s.map f := by
  induction m with
  | zero => simp
  | succ m ih => simp [succ_nsmul, Multiset.map_add, ih]

private theorem factor_poly {r : ℝ} (f : SmallFactors.SmallFactor r) :
    (f.poly.map Complex.ofRealHom) = linearFactor (f.m • f.rootPoly.roots) := by
  have hf := congrArg revHom (SmallFactors.rootPoly_factor f)
  rw [map_multiset_prod, Multiset.map_map] at hf
  change reverse (X ^ f.k - C (f.a : ℂ)) =
    (f.rootPoly.roots.map fun z => reverse (X - C z)).prod at hf
  have h (z : ℂ) : reverse (X - C z) = 1 - C z * X := by
    simpa only [pow_one] using reverse_binomial 1 z
  simp only [reverse_binomial, h] at hf
  rw [linearFactor, map_repeat, Multiset.prod_nsmul]
  unfold SmallFactors.SmallFactor.poly
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  change (1 - C (f.a : ℂ) * X ^ f.k) ^ f.m = _
  rw [hf]

private theorem satisfies_multiset {r : ℝ} (hr : 0 ≤ r) (L : List (SmallFactors.SmallFactor r)) :
    ∃ s : Multiset ℂ, s.map (starRingEnd ℂ) = s ∧ (∀ z ∈ s, ‖z‖ ≤ r) ∧
      (L.map SmallFactors.SmallFactor.poly).prod.map Complex.ofRealHom = linearFactor s := by
  induction L with
  | nil => exact ⟨0, by simp [linearFactor]⟩
  | cons f L ih =>
    obtain ⟨s, hs, hsB, hsPoly⟩ := ih
    let t := f.m • f.rootPoly.roots
    refine ⟨t + s, ?_, ?_, ?_⟩
    · simp only [Multiset.map_add, hs, t, map_repeat, SmallFactors.rootPoly_conj]
    · intro z hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · have hmem : z ∈ f.rootPoly.roots := by
          change z ∈ f.m • f.rootPoly.roots at hz
          generalize f.m = m at hz
          induction m with
          | zero => simp at hz
          | succ m ih =>
            rw [succ_nsmul, Multiset.mem_add] at hz
            exact hz.elim ih id
        exact SmallFactors.root_bound hr f hmem
      · exact hsB z hz
    · rw [List.map_cons, List.prod_cons, Polynomial.map_mul, factor_poly, hsPoly]
      simp only [linearFactor, Multiset.map_add, Multiset.prod_add, t]

/-- The two marked endpoint factors are retained. Every other multiplier is
small, and the interior multiset is invariant under conjugation. -/
theorem exists_multipliers (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ s : Multiset ℂ, s.map (starRingEnd ℂ) = s ∧ (∀ z ∈ s, ‖z‖ ≤ r) ∧
      (X : ℂ[X]) ^ (n + 1) ∣ (1 - X ^ 2) * (s.map fun z => 1 - C z * X).prod - 1 := by
  obtain ⟨L, hL⟩ := SmallFactors.clear_all_coeffs r hr n
  obtain ⟨s, hs, hsB, hsPoly⟩ := satisfies_multiset hr.le L
  refine ⟨s, hs, hsB, ?_⟩
  have h := Polynomial.map_dvd Complex.ofRealHom hL
  simpa only [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, hsPoly, linearFactor] using h

end KomorebiLp.MultiplierProduct
