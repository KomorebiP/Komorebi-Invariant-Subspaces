import KomorebiAtomicLimit
import KomorebiAtomicGroups
import KomorebiAtomicCoefficients

/-! Assemble the checked complex limit from the finite inputs of the signed
recurrence. The hypotheses expose the successor data and the quantitative
group estimate. -/

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ}
variable {tower : SeqTower p α ω}

/-- The budget for a field value at one level, stated independently of any
later stages. -/
def HasCoefficientCost (n : ℕ) (A : tower.E n →L[ℂ] tower.E n) (cost : ℝ) : Prop :=
  ∀ (f : ℂ[X]) (B : ℝ), 0 ≤ B → f.coeff 0 = 0 → f.coeff 1 = 0 →
    (∀ y, tower.ny n (aeval A f y) ≤ B * tower.ny n y) →
    ∃ q : ℂ[X], q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ aeval A q = aeval A f ∧
      lipConst q 1 ≤ cost * B

/-- Choosing the cost of each already built stage makes the power and
polynomial radius constraints simultaneously satisfiable. -/
theorem exists_weighted_stage_budgets
    (A : ∀ n, tower.E n →L[ℂ] tower.E n) (d : ℕ → ℕ) (hnil : ∀ n, A n ^ d n = 0) :
    ∃ c r δ : ℕ → ℝ,
      (∀ n, 0 ≤ c n ∧ HasCoefficientCost n (A n) (c n)) ∧
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ (d n : ℝ) * r n ≤ stageScale n ^ d n ∧
        c n * r n ≤ stageScale n) ∧
      (∀ m, 0 < δ m) ∧ ∀ n m, n ≤ m → δ m ≤ r n * (1 / 2) ^ (m + 2) := by
  choose c hc hcost using fun n => exists_auxiliary_orderTwo_coefficient_budget tower n (d n) (A n) (hnil n)
  obtain ⟨r, hr⟩ := exists_stage_radii d c hc
  obtain ⟨δ, hδ, hbudget⟩ := exists_scheduled_movements r fun n => (hr n).1
  exact ⟨c, r, δ, fun n => ⟨hc n, hcost n⟩, hr, hδ, hbudget⟩

/-- The final assembly uses a field in the order-two ideal and the finite
weighted group inequality. The operator space is the completion of the
tower in its actual coordinates. -/
theorem exists_weighted_atomic_limit (st : ZeroMiddleStages tower)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (embedding : TowerEmbedding tower.J X) (π : tower.Truncation embedding)
    (hw : SeqWeights p α ω) (b : ∀ N, tower.E N)
    (P : ∀ (_N m : ℕ), tower.E m → (tower.E m →L[ℂ] tower.E m))
    (hP : ∀ N m z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ P N m z = aeval (st.op m) f)
    (hfield : ∀ N, ∃ B : ℝ, 0 ≤ B ∧ ∀ m z y, tower.ny m (P N m z y) ≤ B * tower.ny m y)
    (cost : ℕ → ℝ) (hcost : ∀ m, HasCoefficientCost m (st.op m) (cost m))
    (hbudget : ∀ m, cost m * st.radius m ≤ stageScale m)
    (ε : ℕ → ℝ) (hε : Summable ε) (hε₀ : ∀ n, 0 ≤ ε n)
    (hrecur : ∀ n, ∃ D : Set (tower.E n), Dense D ∧
      ∀ y ∈ D, ∀ n₀, ∃ K ≥ n₀, b (n + K) = Jpow tower.J n K y)
    (hgroup : ∀ (N : ℕ) (x : X) (S : ℝ), ‖x‖ ≤ (N : ℝ) + 2 →
      1 ≤ tower.ny N (π.π N x) →
      (∀ K, secNorm p (fun m => ω m * π.diffSeq x m) N K ≤ S) →
      ∀ᶠ m in atTop,
        ‖embedding.ι m (P N m (π.π m x) (π.π m x)) - embedding.ι N (b N)‖ ≤
          weightedGroupError π b ε N x S) :
    ∃ T : X →L[ℂ] X, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  obtain ⟨R, T, hR, -, hn, hrad, htail⟩ := st.exists_quasinilpotent_limit embedding
  refine ⟨T, hn, hrad, isTransitive_of_weighted_group_bound π hw T b
    (fun N m x => embedding.ι m (P N m (π.π m x) (π.π m x))) ε hε hε₀ hrecur ?_ hgroup⟩
  intro N x
  obtain ⟨B, hB, hNB⟩ := hfield N
  have hscale : Tendsto stageScale atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hγ : Tendsto (fun m => B * stageScale m) atTop (𝓝 0) := by simpa using hscale.const_mul B
  refine st.orbit_distance_tendsto embedding hR hn htail π (fun m z => P N m z z) x hB hγ ?_
  apply Eventually.of_forall
  intro m
  obtain ⟨f, hf₀, hf₁, hf⟩ := hP N m (π.π m x)
  have haux : ∀ y, tower.ny m (aeval (st.op m) f y) ≤ B * tower.ny m y := by
    simpa only [← hf] using hNB m (π.π m x)
  obtain ⟨q, hq₀, -, hq, hqcost⟩ := hcost m f B hB hf₀ hf₁ haux
  refine ⟨q, hq₀, by rw [hq, ← hf], fun y => by rw [hq]; exact haux y, ?_⟩
  have hr : 0 ≤ st.radius m := by
    have hm : 0 ≤ st.radius m * (1 / 2) ^ (m + 2) :=
      (norm_nonneg _).trans ((st.inc m).trans (st.budget m m le_rfl))
    exact nonneg_of_mul_nonneg_left hm (by positivity)
  have hs : stageScale m ≤ 1 := by unfold stageScale; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hs₀ : 0 ≤ stageScale m := by unfold stageScale; positivity
  calc
    _ = (lipConst q 1 * st.radius m) * stageScale m := by unfold stageScale; ring
    _ ≤ ((cost m * B) * st.radius m) * stageScale m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqcost hr) hs₀
    _ = (cost m * st.radius m) * B * stageScale m := by ring
    _ ≤ (stageScale m * B) * stageScale m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbudget m) hB) hs₀
    _ ≤ (stageScale m * B) * 1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hs₀ hB)
    _ = B * stageScale m := by ring

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_weighted_stage_budgets
#print axioms KomorebiAtomic.exists_weighted_atomic_limit
