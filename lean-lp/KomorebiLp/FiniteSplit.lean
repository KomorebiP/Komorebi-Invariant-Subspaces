import KomorebiLp.MultiplierBlock
import KomorebiLp.Split
import KomorebiLp.CoefficientBudget

/-! Apply the polynomial splitting bounds to the actual endpoint slot actions. -/

namespace KomorebiLp.FiniteSplit

open SlotOperators
open scoped ENNReal Polynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

abbrev BlockMap (N : ℕ) (p : ℝ≥0∞) (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fact (1 ≤ p)] :=
  Slots p (Fin (N + 1)) E →L[𝕜] Slots p (Fin (N + 1)) E

noncomputable def endpoints (h k : E →L[𝕜] E) : BlockMap N p 𝕜 E :=
  diag (fun i => if i = 0 then h else if i = Fin.last N then k else 0)

theorem norm_endpoints_le (hp : p ≠ ⊤) (h k : E →L[𝕜] E) (C : ℝ) (hC : 0 ≤ C)
    (hh : ‖h‖ ≤ C) (hk : ‖k‖ ≤ C) : ‖(endpoints h k : BlockMap N p 𝕜 E)‖ ≤ C := by
  unfold endpoints
  apply norm_diag_le hp _ C hC
  intro i
  by_cases h₀ : i = 0
  · simpa only [h₀, ite_true] using hh
  by_cases h₁ : i = Fin.last N
  · rw [ite_eq_right h₀, ite_eq_left h₁]
    exact hk
  simpa [h₀, h₁] using hC

theorem norm_endpoints_sub_le (hp : p ≠ ⊤) (h k h' k' : E →L[𝕜] E) :
    ‖(endpoints h k : BlockMap N p 𝕜 E) - endpoints h' k'‖ ≤ max ‖h - h'‖ ‖k - k'‖ := by
  have he : (endpoints h k : BlockMap N p 𝕜 E) - endpoints h' k' = endpoints (h - h') (k - k') := by
    ext v i
    simp only [endpoints, sub_apply, PiLp.sub_apply, diag_apply]
    split_ifs <;> simp
  rw [he]
  exact norm_endpoints_le hp _ _ _ ((norm_nonneg _).trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)

theorem endpoint_formulas (t : E →L[𝕜] E) (hN : (Fin.last N : Fin (N + 1)) ≠ 0) :
    let X : BlockMap N p 𝕜 E := replicate t
    let Z : BlockMap N p 𝕜 E := diag (Wiring.endpointEntry t)
    Split.endpoint (-1 : 𝕜) X Z = endpoints (t ^ 2) 0 ∧
    Split.endpoint (1 : 𝕜) X Z = endpoints 0 (t ^ 2) := by
  dsimp only
  have half_double (w : E) : (((algebraMap ℝ 𝕜) 2)⁻¹ : 𝕜) • (2 : 𝕜) • w = w := by
    rw [map_ofNat, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
  constructor <;> ext v i <;>
    simp only [Split.endpoint, smul_apply, PiLp.smul_apply, add_apply, PiLp.add_apply, pow_two,
      mul_apply_eq_comp, replicate_apply, diag_apply, endpoints]
  all_goals
    by_cases h₀ : i = 0
    · subst i
      simp [Wiring.endpointEntry, ← two_smul 𝕜, half_double]
    · by_cases h₁ : i = Fin.last N
      · subst i
        simp [Wiring.endpointEntry, hN, ← two_smul 𝕜, half_double]
      · simp [Wiring.endpointEntry, h₀, h₁]

theorem evaluate_targets (t : E →L[𝕜] E) (qLeft qRight : 𝕜[X]) :
    let X : BlockMap N p 𝕜 E := replicate t
    (Polynomial.aeval X qLeft) * endpoints (t ^ 2) 0 +
        (Polynomial.aeval X qRight) * endpoints 0 (t ^ 2) =
      endpoints (Polynomial.aeval t (qLeft * Polynomial.X ^ 2))
        (Polynomial.aeval t (qRight * Polynomial.X ^ 2)) := by
  dsimp only
  simp only [Polynomial.aeval_algHom_apply (replicate (p := p) (ι := Fin (N + 1))) t]
  ext v i
  simp only [endpoints, mul_apply_eq_comp, replicate_apply, add_apply, PiLp.add_apply,
    diag_apply, map_mul, map_pow, Polynomial.aeval_X]
  by_cases h₀ : i = 0
  · simp [h₀, mul_apply_eq_comp]
  by_cases h₁ : i = Fin.last N
  · have hn : N ≠ 0 := fun h => h₀ (h₁.trans (by subst N; rfl))
    simp [h₁, hn, mul_apply_eq_comp]
  simp [h₀, h₁]

theorem split_multiplier [Nontrivial E] (hp : p ≠ ⊤)
    (t : E →L[𝕜] E) (ht : ‖t‖ ≤ 1) {d : ℕ} (hd : 0 < d) (htnil : t ^ d = 0)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 3)
    (m : MultiplierBlock.Multiplier (p := p) t d τ)
    (S : BlockMap m.N p 𝕜 E) (hS : ‖S‖ ≤ 1) (hnear : ‖S - replicate t‖ ≤ τ)
    {ε : 𝕜} (hε : ε ≠ 0) (hseam : S ^ d = ε • m.Y)
    (qLeft qRight : 𝕜[X]) {L : ℝ} (hL : 1 ≤ L)
    (hcLeft : Split.weightedCost qLeft ≤ L) (hcRight : Split.weightedCost qRight ≤ L)
    (ha : ‖Polynomial.aeval t (qLeft * Polynomial.X ^ 2)‖ ≤ 1)
    (hb : ‖Polynomial.aeval t (qRight * Polynomial.X ^ 2)‖ ≤ 1) :
    ∃ r : 𝕜[X], ‖Polynomial.aeval S (Polynomial.X ^ 2 * r)‖ ≤ 1 ∧
      ‖Polynomial.aeval S (Polynomial.X ^ 2 * r) -
        endpoints (Polynomial.aeval t (qLeft * Polynomial.X ^ 2))
          (Polynomial.aeval t (qRight * Polynomial.X ^ 2))‖ ≤ 32 * L * τ := by
  by_cases hd' : 2 ≤ d
  swap
  · have htzero : t = 0 := by simpa [show d = 1 by omega] using htnil
    refine ⟨0, by simp, ?_⟩
    have hzero : (endpoints 0 0 : BlockMap m.N p 𝕜 E) = 0 := by
      ext v i
      simp [endpoints]
    have hright : 0 ≤ 32 * L * τ := by positivity
    simpa [htzero, map_mul, map_pow, Polynomial.aeval_X, hzero] using hright
  have hN : (Fin.last m.N : Fin (m.N + 1)) ≠ 0 := fun h => by
    have he := congrArg Fin.val h
    have hh := m.enough
    simp at he
    omega
  let X : BlockMap m.N p 𝕜 E := replicate t
  let Z : BlockMap m.N p 𝕜 E := diag (Wiring.endpointEntry t)
  have hx : ‖X‖ ≤ 1 := (norm_replicate_le hp t).trans ht
  have hz : ‖Z‖ ≤ 1 := by
    change ‖(endpoints (-t) t : BlockMap m.N p 𝕜 E)‖ ≤ 1
    exact norm_endpoints_le hp _ _ _ zero_le_one (by simpa using ht) ht
  have hy : ‖m.Y‖ ≤ 2 := by
    have he := norm_add_le (m.Y - Z) Z
    rw [sub_add_cancel] at he
    linarith [m.near]
  have he := endpoint_formulas (p := p) t hN
  change Split.endpoint (-1 : 𝕜) X Z = endpoints (t ^ 2) 0 ∧
    Split.endpoint (1 : 𝕜) X Z = endpoints 0 (t ^ 2) at he
  have ht2 : ‖t ^ 2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ht)
  have hleft : ‖Split.endpoint (-1 : 𝕜) X Z‖ ≤ 1 := by
    rw [he.1]
    exact norm_endpoints_le hp _ _ _ zero_le_one ht2 (by simp)
  have hright : ‖Split.endpoint (1 : 𝕜) X Z‖ ≤ 1 := by
    rw [he.2]
    exact norm_endpoints_le hp _ _ _ zero_le_one (by simp) ht2
  let C : BlockMap m.N p 𝕜 E := endpoints (Polynomial.aeval t (qLeft * Polynomial.X ^ 2))
    (Polynomial.aeval t (qRight * Polynomial.X ^ 2))
  have hC : ‖C‖ ≤ 1 := norm_endpoints_le hp _ _ _ zero_le_one ha hb
  have hCeq : C = Polynomial.aeval X qLeft * Split.endpoint (-1 : 𝕜) X Z +
      Polynomial.aeval X qRight * Split.endpoint (1 : 𝕜) X Z := by
    rw [he.1, he.2]
    exact (evaluate_targets (N := m.N) (p := p) t qLeft qRight).symm
  let : Nontrivial (Slots p (Fin (m.N + 1)) E) := inferInstance
  exact Split.split_polynomial S X m.Y Z hS hx hy hz hτ.le hL m.near hnear d hd' hε hseam
    qLeft qRight hcLeft hcRight hleft hright C hC hCeq

/-- A budget depending only on the old block suffices for every subsequent real coupling. -/
theorem exists_split_budget [Nontrivial E] [FiniteDimensional 𝕜 E] (hp : p ≠ ⊤)
    (t : E →L[𝕜] E) (ht : ‖t‖ ≤ 1) {d : ℕ} (hd : 0 < d) (htnil : t ^ d = 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 3 →
      ∀ (m : MultiplierBlock.Multiplier (p := p) t d τ) (S : BlockMap m.N p 𝕜 E),
        ‖S‖ ≤ 1 → ‖S - replicate t‖ ≤ τ →
        ∀ {ε : 𝕜}, ε ≠ 0 → S ^ d = ε • m.Y →
        ∀ A ∈ LinearMap.range (CoefficientBudget.squareEval t),
        ∀ B ∈ LinearMap.range (CoefficientBudget.squareEval t),
          ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∃ r : 𝕜[X], ‖Polynomial.aeval S (Polynomial.X ^ 2 * r)‖ ≤ 1 ∧
            ‖Polynomial.aeval S (Polynomial.X ^ 2 * r) - endpoints A B‖ ≤ 32 * L * τ := by
  obtain ⟨L, hL, hcoeff⟩ := CoefficientBudget.exists_coefficient_budget t
  refine ⟨L, hL, ?_⟩
  intro τ hτ hτ' m S hS hnear ε hε hseam A ha B hb hA hB
  obtain ⟨qA, hqA, hcA⟩ := hcoeff A ha hA
  obtain ⟨qB, hqB, hcB⟩ := hcoeff B hb hB
  rw [mul_comm (Polynomial.X ^ 2) qA] at hqA
  rw [mul_comm (Polynomial.X ^ 2) qB] at hqB
  simpa only [hqA, hqB] using split_multiplier hp t ht hd htnil hτ hτ' m S hS hnear hε hseam
    qA qB hL hcA hcB (hqA.symm ▸ hA) (hqB.symm ▸ hB)

end KomorebiLp.FiniteSplit
