import KomorebiLp.FiniteSplit

/-! A uniform unit-ball splitting estimate yields a linear lift of the
two endpoint actions by lifting a fixed basis of the old square ideal. -/

namespace KomorebiLp.AtomicLinearSplit

open Module Polynomial SlotOperators FiniteSplit
open scoped ENNReal

/-- A fixed basis turns unit-ball approximation into a linear lift with a
constant depending only on the source space. -/
theorem exists_linear_approximation_budget {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [FiniteDimensional 𝕜 H] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      (K : Submodule 𝕜 V) (f : H →ₗ[𝕜] V) (ε : ℝ), 0 ≤ ε →
      (∀ x : H, ‖x‖ ≤ 1 → ∃ y, y ∈ K ∧ ‖y - f x‖ ≤ ε) →
      ∃ L : H →ₗ[𝕜] V, (∀ x, L x ∈ K) ∧ ∀ x, ‖L x - f x‖ ≤ C * ε * ‖x‖ := by
  classical
  let b := Module.finBasis 𝕜 H
  let coord i : H →L[𝕜] 𝕜 := (b.coord i).toContinuousLinearMap
  let a i := 1 + ‖b i‖
  have ha i : 0 < a i := by dsimp [a]; positivity
  let C := ∑ i, ‖coord i‖ * a i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (ha i).le
  refine ⟨C, hC, ?_⟩
  intro V _ _ K f ε hε happ
  have hnorm i : ‖((a i)⁻¹ : 𝕜) • b i‖ ≤ 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (ha i)]
    exact (mul_le_mul_of_nonneg_left (by dsimp [a]; linarith : ‖b i‖ ≤ a i)
      (inv_nonneg.mpr (ha i).le)).trans_eq (inv_mul_cancel₀ (ha i).ne')
  choose y hyK hy using fun i => happ _ (hnorm i)
  let L := b.constr 𝕜 fun i => (a i : 𝕜) • y i
  have hL i : L (b i) = (a i : 𝕜) • y i := by simp [L]
  have hoff i : ‖L (b i) - f (b i)‖ ≤ a i * ε := by
    have he : L (b i) - f (b i) = (a i : 𝕜) • (y i - f (((a i)⁻¹ : 𝕜) • b i)) := by
      have hne : (a i : 𝕜) ≠ 0 := by exact_mod_cast (ha i).ne'
      rw [hL, smul_sub, map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [he, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ha i).le]
    exact mul_le_mul_of_nonneg_left (hy i) (ha i).le
  have hval (D : H →ₗ[𝕜] V) (x : H) : D x = ∑ i, b.repr x i • D (b i) := by
    calc
      D x = D (∑ i, b.repr x i • b i) := congrArg D (b.sum_repr x).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  refine ⟨L, ?_, ?_⟩
  · intro x
    rw [hval L x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (hL i ▸ Submodule.smul_mem _ _ (hyK i))
  · intro x
    change ‖(L - f) x‖ ≤ _
    rw [hval (L - f) x]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (‖coord i‖ * ‖x‖) * (a i * ε) := by
        apply Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul ((coord i).le_opNorm x) (hoff i) (norm_nonneg _) (by positivity)
      _ = C * ε * ‖x‖ := by
        simp only [C, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

section Endpoints

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

theorem endpoints_add (A B C D : E →L[𝕜] E) :
    (endpoints (N := N) (p := p) (A + C) (B + D)) = endpoints A B + endpoints C D := by
  ext v i
  simp only [endpoints, add_apply, PiLp.add_apply, diag_apply]
  split_ifs <;> simp

theorem endpoints_smul (c : 𝕜) (A B : E →L[𝕜] E) :
    (endpoints (N := N) (p := p) (c • A) (c • B)) = c • endpoints A B := by
  ext v i
  simp only [endpoints, smul_apply, PiLp.smul_apply, diag_apply]
  split_ifs <;> simp

noncomputable abbrev SquareIdeal (t : E →L[𝕜] E) :=
  LinearMap.range (CoefficientBudget.squareEval t)

noncomputable def leftAction (t : E →L[𝕜] E) : SquareIdeal t →ₗ[𝕜] BlockMap N p 𝕜 E where
  toFun A := endpoints A.val 0
  map_add' A B := by simpa using endpoints_add (N := N) (p := p) A.val 0 B.val 0
  map_smul' c A := by simpa using endpoints_smul (N := N) (p := p) c A.val 0

noncomputable def rightAction (t : E →L[𝕜] E) : SquareIdeal t →ₗ[𝕜] BlockMap N p 𝕜 E where
  toFun A := endpoints 0 A.val
  map_add' A B := by simpa using endpoints_add (N := N) (p := p) 0 A.val 0 B.val
  map_smul' c A := by simpa using endpoints_smul (N := N) (p := p) c 0 A.val

/-- The endpoint lift is linear in the old square-ideal actions. Its error
budget is chosen from the old block before the multiplier or slot count. -/
theorem exists_linear_split_budget [Nontrivial E] [FiniteDimensional 𝕜 E] (hp : p ≠ ⊤)
    (t : E →L[𝕜] E) (ht : ‖t‖ ≤ 1) {d : ℕ} (hd : 0 < d) (htnil : t ^ d = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 3 →
      ∀ (m : MultiplierBlock.Multiplier (p := p) t d τ) (S : BlockMap m.N p 𝕜 E),
      ‖S‖ ≤ 1 → ‖S - replicate t‖ ≤ τ → ∀ {ε : 𝕜}, ε ≠ 0 → S ^ d = ε • m.Y →
      ∃ L : (SquareIdeal t × SquareIdeal t) →ₗ[𝕜] BlockMap m.N p 𝕜 E,
        (∀ u, L u ∈ SquareIdeal S) ∧ ∀ A B : SquareIdeal t,
        ‖L (A, B) - endpoints A.val B.val‖ ≤ C * τ * (‖A‖ + ‖B‖) := by
  let H := SquareIdeal t
  let : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup ↥(SquareIdeal t))
  let : NormedSpace 𝕜 H := inferInstanceAs (NormedSpace 𝕜 ↥(SquareIdeal t))
  obtain ⟨L₀, hL₀, hsplit⟩ := exists_split_budget hp t ht hd htnil
  obtain ⟨C₀, hC₀, hlinear⟩ := exists_linear_approximation_budget (𝕜 := 𝕜) (H := H)
  refine ⟨C₀ * (32 * L₀), by positivity, ?_⟩
  intro τ hτ hτ' m S hS hnear ε hε hseam
  have herr : 0 ≤ 32 * L₀ * τ := by positivity
  obtain ⟨L, hL, hLeft⟩ := hlinear (SquareIdeal S) (leftAction t) (32 * L₀ * τ) herr
    (fun A hA => by
      obtain ⟨q, -, hq⟩ := hsplit hτ hτ' m S hS hnear hε hseam A.val A.property 0
        (Submodule.zero_mem _) hA (by simp)
      exact ⟨aeval S (X ^ 2 * q), ⟨q, CoefficientBudget.squareEval_apply S q⟩, hq⟩)
  obtain ⟨R, hR, hRight⟩ := hlinear (SquareIdeal S) (rightAction t) (32 * L₀ * τ) herr
    (fun A hA => by
      obtain ⟨q, -, hq⟩ := hsplit hτ hτ' m S hS hnear hε hseam 0
        (Submodule.zero_mem _) A.val A.property (by simp) hA
      exact ⟨aeval S (X ^ 2 * q), ⟨q, CoefficientBudget.squareEval_apply S q⟩, hq⟩)
  refine ⟨L.comp (LinearMap.fst _ _ _) + R.comp (LinearMap.snd _ _ _),
    fun u => Submodule.add_mem _ (hL u.1) (hR u.2), fun A B => ?_⟩
  change ‖L A + R B - endpoints A.val B.val‖ ≤ _
  have hsum : endpoints A.val 0 + endpoints 0 B.val =
      (endpoints A.val B.val : BlockMap m.N p 𝕜 E) := by
    simpa using (endpoints_add (N := m.N) (p := p) A.val 0 0 B.val).symm
  rw [← hsum, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (hLeft A) (hRight B)).trans ?_)
  ring_nf
  rfl

end Endpoints
end KomorebiLp.AtomicLinearSplit

#print axioms KomorebiLp.AtomicLinearSplit.exists_linear_approximation_budget
#print axioms KomorebiLp.AtomicLinearSplit.exists_linear_split_budget
