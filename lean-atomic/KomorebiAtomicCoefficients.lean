import TransitiveOperators.SeqSpace.ConstructionStep

/-! Finite coefficient budgets for the order-two polynomial ideal. The
zero-middle recurrence can use a finite-dimensional linear section without
approximating the polynomial on a prescribed spectral set. -/

noncomputable section

open Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators

/-- A nilpotent stage admits order-two representatives with a uniform
coefficient bound relative to the operator they represent. -/
theorem exists_orderTwo_coefficient_budget {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ} (A : E →L[ℂ] E) (hA : A ^ d = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ[X], f.coeff 0 = 0 → f.coeff 1 = 0 →
      ∃ q : ℂ[X], q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ aeval A q = aeval A f ∧
        lipConst q 1 ≤ C * ‖aeval A f‖ := by
  let basis (i : Fin d) : ℂ[X] := X ^ ((i : ℕ) + 2)
  let Φ : (Fin d → ℂ) →ₗ[ℂ] (E →L[ℂ] E) :=
    Fintype.linearCombination ℂ (fun i : Fin d => A ^ ((i : ℕ) + 2))
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker Φ)
  have hker : LinearMap.ker (Φ ∘ₗ W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (Submodule.disjoint_def.1 hW.disjoint _ ha a.2)
  obtain ⟨L, -, hL⟩ := (Φ ∘ₗ W.subtype).exists_antilipschitzWith hker
  let M := ∑ i : Fin d, lipConst (basis i) 1
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => lipConst_nonneg (basis i) zero_le_one
  refine ⟨(L : ℝ) * M, mul_nonneg L.coe_nonneg hM, fun f hf0 hf1 => ?_⟩
  have hmem : aeval A f ∈ LinearMap.range Φ := by
    rw [show Φ = Fintype.linearCombination ℂ (fun i : Fin d => A ^ ((i : ℕ) + 2)) from rfl,
      Fintype.range_linearCombination, aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun n _ => ?_
    rcases n with _ | n
    · rw [hf0, zero_smul]
      exact Submodule.zero_mem _
    rcases n with _ | n
    · rw [hf1, zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    by_cases hn : n < d
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    · rw [show n + 1 + 1 = d + (n + 2 - d) by omega, pow_add, hA, zero_mul]
      exact Submodule.zero_mem _
  obtain ⟨a₀, ha₀⟩ := hmem
  have haTop : a₀ ∈ LinearMap.ker Φ ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨aZero, haz, a, haW, rfl⟩ := Submodule.mem_sup.1 haTop
  let q := ∑ i : Fin d, a i • basis i
  have hΦa : Φ a = aeval A f := by
    rw [← ha₀, map_add, LinearMap.mem_ker.1 haz, zero_add]
  have heval : aeval A q = Φ a := by
    simp [q, basis, Φ, Fintype.linearCombination_apply, map_sum, map_smul]
  have hcoeff (k : ℕ) (hk : k < 2) : q.coeff k = 0 := by
    change (∑ i : Fin d, a i • basis i).coeff k = 0
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [basis, coeff_X_pow, show k ≠ (i : ℕ) + 2 by omega]
  have hsize : ‖a‖ ≤ L * ‖aeval A f‖ := by
    have h := hL.le_mul_norm (map_zero _) ⟨a, haW⟩
    simpa [hΦa] using h
  have hcoord (i : Fin d) : ‖a i‖ ≤ L * ‖aeval A f‖ := (norm_le_pi_norm a i).trans hsize
  refine ⟨q, hcoeff 0 (by decide), hcoeff 1 (by decide), heval.trans hΦa, ?_⟩
  calc
    lipConst q 1 ≤ ∑ i : Fin d, ‖a i‖ * lipConst (basis i) 1 :=
      lipConst_sum_smul_le Finset.univ a basis zero_le_one
    _ ≤ ∑ i : Fin d, ((L : ℝ) * ‖aeval A f‖) * lipConst (basis i) 1 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hcoord i) (lipConst_nonneg _ zero_le_one)
    _ = ((L : ℝ) * M) * ‖aeval A f‖ := by rw [← Finset.mul_sum]; ring

/-- Convert a bound in the auxiliary norm of a weighted level to a bound on
the Lipschitz cost of a chosen order-two polynomial representative. -/
theorem exists_auxiliary_orderTwo_coefficient_budget
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (tower : SeqTower p α ω)
    (n d : ℕ) (A : tower.E n →L[ℂ] tower.E n) (hA : A ^ d = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ[X]) (B : ℝ), 0 ≤ B → f.coeff 0 = 0 → f.coeff 1 = 0 →
      (∀ y, tower.ny n (aeval A f y) ≤ B * tower.ny n y) →
      ∃ q : ℂ[X], q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ aeval A q = aeval A f ∧
        lipConst q 1 ≤ C * B := by
  obtain ⟨C, hC, hrep⟩ := exists_orderTwo_coefficient_budget A hA
  obtain ⟨U, hU, hUle⟩ := tower.exists_norm_le_ny n
  obtain ⟨V, hV, hVle⟩ := tower.exists_ny_le_norm n
  refine ⟨C * U * V, by positivity, fun f B hB hf0 hf1 haux => ?_⟩
  obtain ⟨q, hq0, hq1, heval, hcost⟩ := hrep f hf0 hf1
  have hn : ‖aeval A f‖ ≤ U * B * V := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    calc
      ‖aeval A f y‖ ≤ U * tower.ny n (aeval A f y) := hUle _
      _ ≤ U * (B * tower.ny n y) := mul_le_mul_of_nonneg_left (haux y) hU.le
      _ ≤ U * (B * (V * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVle y) hB) hU.le
      _ = (U * B * V) * ‖y‖ := by ring
  refine ⟨q, hq0, hq1, heval, hcost.trans ?_⟩
  calc
    _ ≤ C * (U * B * V) := mul_le_mul_of_nonneg_left hn hC
    _ = C * U * V * B := by ring

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_orderTwo_coefficient_budget
#print axioms KomorebiAtomic.exists_auxiliary_orderTwo_coefficient_budget
