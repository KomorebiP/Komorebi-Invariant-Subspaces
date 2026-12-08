import KomorebiLp.TowerBlock
import KomorebiLp.Propagation
import Mathlib.Analysis.SpecificLimits.Basic

/-! A tolerance schedule that preserves all earlier endpoint margins. -/

namespace KomorebiLp.TowerSchedule

open TowerBlock Filter
open scoped ENNReal Topology

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

structure State (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  block : Block 𝕜 p
  reserve : ℝ
  previous : ℝ
  floor : ℝ
  reserve_pos : 0 < reserve
  previous_pos : 0 < previous
  floor_pos : 0 < floor
  floor_le_one : floor ≤ 1
  norm_budget : ‖block.op‖ + reserve ≤ 1

noncomputable def start : State 𝕜 p where
  block := initial
  reserve := 1 / 2
  previous := 1
  floor := 1
  reserve_pos := by norm_num
  previous_pos := one_pos
  floor_pos := one_pos
  floor_le_one := le_rfl
  norm_budget := by
    change ‖(0 : DyadicLayout.Coordinates 𝕜 p 1 →L[𝕜] DyadicLayout.Coordinates 𝕜 p 1)‖ + 1 / 2 ≤ 1
    norm_num

noncomputable def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

noncomputable def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 16

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_tendsto : Tendsto weight atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n / 16) atTop (𝓝 0)
  simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)).div_const 16

structure Budget (b : Block 𝕜 p) where
  value : ℝ
  ge_one : 1 ≤ value
  spec : ∀ (A : _ →L[𝕜] _), A ∈ LinearMap.range (CoefficientBudget.squareEval b.op) → ‖A‖ ≤ 1 →
    ∃ q : Polynomial 𝕜, Polynomial.aeval b.op (Polynomial.X ^ 2 * q) = A ∧ Split.weightedCost q ≤ value

class BudgetChoice (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  select (n : ℕ) (b : Block 𝕜 p) : Budget b

noncomputable instance (priority := 100) : BudgetChoice 𝕜 p where
  select _ b := ⟨b.budget, b.budget_ge_one, b.budget_spec⟩

variable [BudgetChoice 𝕜 p]

noncomputable def tolerance (n : ℕ) (a : State 𝕜 p) : ℝ :=
  min (a.reserve / 2) (min (a.previous / 2) (min (1 / 3)
    (min (rate n ^ a.block.d / (2 * (a.block.d : ℝ)))
      (a.floor * weight n / (32 * (BudgetChoice.select n a.block).value)))))

theorem tolerance_bounds (n : ℕ) (a : State 𝕜 p) :
    0 < tolerance n a ∧ tolerance n a ≤ a.reserve / 2 ∧ tolerance n a ≤ a.previous / 2 ∧
    tolerance n a ≤ 1 / 3 ∧ 2 * (a.block.d : ℝ) * tolerance n a ≤ rate n ^ a.block.d ∧
    32 * (BudgetChoice.select n a.block).value * tolerance n a ≤ a.floor * weight n := by
  have hL : 0 < (BudgetChoice.select n a.block).value :=
    zero_lt_one.trans_le (BudgetChoice.select n a.block).ge_one
  have hd : 0 < (a.block.d : ℝ) := by exact_mod_cast a.block.d_pos
  have hpos : 0 < tolerance n a := by
    unfold tolerance
    simp only [lt_min_iff]
    exact ⟨by linarith [a.reserve_pos], by linarith [a.previous_pos], by norm_num,
      div_pos (pow_pos (rate_pos n) _) (by positivity),
      div_pos (mul_pos a.floor_pos (weight_pos n)) (by positivity)⟩
  have hr : tolerance n a ≤ a.reserve / 2 := min_le_left _ _
  have hp : tolerance n a ≤ a.previous / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht : tolerance n a ≤ 1 / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf : tolerance n a ≤ rate n ^ a.block.d / (2 * (a.block.d : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg : tolerance n a ≤ a.floor * weight n / (32 * (BudgetChoice.select n a.block).value) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hpos, hr, hp, ht, ?_, ?_⟩
  · simpa only [mul_comm (2 * (a.block.d : ℝ))] using (le_div_iff₀ (by positivity)).mp hf
  · simpa only [mul_comm (32 * (BudgetChoice.select n a.block).value)] using (le_div_iff₀ (by positivity)).mp hg

open scoped Polynomial

structure Reach (b : Block 𝕜 p) {τ : ℝ} (s : Step b τ) where
  value : ℝ
  pos : 0 < value
  spec : ∀ (v : SlotOperators.Slots p (Fin (s.m.N + 1)) (DyadicLayout.Coordinates 𝕜 p b.d))
    (φ : SlotOperators.Slots p (Fin (s.m.N + 1)) (DyadicLayout.Coordinates 𝕜 p b.d) →L[𝕜] 𝕜),
    ‖v‖ ≤ 8 → ‖φ‖ ≤ 8 → 1 / 4 ≤ ‖v 0‖ → 1 / 4 ≤ ‖φ.comp (FiniteCoupling.insert (Fin.last s.m.N))‖ →
    ∃ q : 𝕜[X], ‖Polynomial.aeval s.op (Polynomial.X ^ 2 * q)‖ ≤ 1 ∧
      value ≤ RCLike.re (φ (Polynomial.aeval s.op (Polynomial.X ^ 2 * q) v))

class StepChoice (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] [BudgetChoice 𝕜 p] where
  select (hp : p ≠ ⊤) (n : ℕ) (a : State 𝕜 p) : Σ s : Step a.block (tolerance n a), Reach a.block s

noncomputable instance (priority := 100) defaultStepChoice : StepChoice 𝕜 p where
  select hp n a := by
    let s := Classical.choice (exists_step hp a.block (tolerance_bounds n a).1
      (by linarith [a.norm_budget, a.reserve_pos, (tolerance_bounds n a).2.1]))
    let h := s.margin 8 (1 / 4) (by norm_num)
    exact ⟨s, ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩⟩

variable [StepChoice 𝕜 p]

noncomputable abbrev chooseStep (hp : p ≠ ⊤) (n : ℕ) (a : State 𝕜 p) : Step a.block (tolerance n a) :=
  (StepChoice.select hp n a).1

noncomputable abbrev margin (hp : p ≠ ⊤) (n : ℕ) (a : State 𝕜 p) : ℝ :=
  (StepChoice.select hp n a).2.value

theorem margin_pos (hp : p ≠ ⊤) (n : ℕ) (a : State 𝕜 p) : 0 < margin hp n a :=
  (StepChoice.select hp n a).2.pos

noncomputable def advance (hp : p ≠ ⊤) (n : ℕ) (a : State 𝕜 p) : State 𝕜 p where
  block := (chooseStep hp n a).next
  reserve := a.reserve / 2
  previous := tolerance n a
  floor := min a.floor (margin hp n a)
  reserve_pos := by linarith [a.reserve_pos]
  previous_pos := (tolerance_bounds n a).1
  floor_pos := lt_min a.floor_pos (margin_pos hp n a)
  floor_le_one := (min_le_left _ _).trans a.floor_le_one
  norm_budget := by
    have h := (chooseStep hp n a).norm_next_le hp
    linarith [h, a.norm_budget, (tolerance_bounds n a).2.1]

noncomputable def states (hp : p ≠ ⊤) : ℕ → State 𝕜 p
  | 0 => start
  | n + 1 => advance hp n (states hp n)

noncomputable abbrev block (hp : p ≠ ⊤) (n : ℕ) : Block 𝕜 p := (states hp n).block
noncomputable abbrev budget (hp : p ≠ ⊤) (n : ℕ) : Budget (block (𝕜 := 𝕜) hp n) :=
  BudgetChoice.select n (block hp n)
noncomputable abbrev δ (hp : p ≠ ⊤) (n : ℕ) : ℝ := tolerance n (states (𝕜 := 𝕜) hp n)
noncomputable abbrev γ (hp : p ≠ ⊤) (n : ℕ) : ℝ := 32 * (budget (𝕜 := 𝕜) hp n).value * δ (𝕜 := 𝕜) hp n

noncomputable abbrev step (hp : p ≠ ⊤) (n : ℕ) : Step (block (𝕜 := 𝕜) hp n) (δ (𝕜 := 𝕜) hp n) :=
  chooseStep hp n (states hp n)

theorem successive_halve (hp : p ≠ ⊤) (n : ℕ) : δ (𝕜 := 𝕜) hp (n + 1) ≤ δ (𝕜 := 𝕜) hp n / 2 :=
  (tolerance_bounds (n + 1) (states (𝕜 := 𝕜) hp (n + 1))).2.2.1

theorem fast (hp : p ≠ ⊤) (n : ℕ) :
    2 * ((block (𝕜 := 𝕜) hp n).d : ℝ) * δ (𝕜 := 𝕜) hp n ≤ rate n ^ (block (𝕜 := 𝕜) hp n).d :=
  (tolerance_bounds n (states (𝕜 := 𝕜) hp n)).2.2.2.2.1

theorem γ_decay (hp : p ≠ ⊤) (n : ℕ) : γ (𝕜 := 𝕜) hp n ≤ (states (𝕜 := 𝕜) hp n).floor * weight n :=
  (tolerance_bounds n (states (𝕜 := 𝕜) hp n)).2.2.2.2.2

theorem floor_antitone (hp : p ≠ ⊤) : Antitone (fun n => (states (𝕜 := 𝕜) hp n).floor) :=
  antitone_nat_of_succ_le (fun n => min_le_left (states (𝕜 := 𝕜) hp n).floor (margin hp n (states hp n)))

theorem floor_le_previous_margin (hp : p ≠ ⊤) (n : ℕ) :
    (states (𝕜 := 𝕜) hp (n + 1)).floor ≤ margin hp n (states (𝕜 := 𝕜) hp n) := min_le_right _ _

theorem split_error_bound (hp : p ≠ ⊤) (n k : ℕ) :
    Propagation.errorSum (γ (𝕜 := 𝕜) hp) n k ≤
      (states (𝕜 := 𝕜) hp n).floor / 8 * (1 - (1 / 2 : ℝ) ^ k) := by
  let m := (states (𝕜 := 𝕜) hp n).floor
  have hm : 0 ≤ m := (states (𝕜 := 𝕜) hp n).floor_pos.le
  induction k with
  | zero => simp [Propagation.errorSum]
  | succ k ih =>
    have hw : weight (n + k) ≤ weight k := by
      unfold weight
      rw [pow_add]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
    have hγ : γ (𝕜 := 𝕜) hp (n + k) ≤ m * weight k :=
      (γ_decay (𝕜 := 𝕜) hp (n + k)).trans
        (mul_le_mul (floor_antitone (𝕜 := 𝕜) hp (by omega)) hw (weight_pos _).le hm)
    change Propagation.errorSum (γ (𝕜 := 𝕜) hp) n k + γ (𝕜 := 𝕜) hp (n + k) ≤
      m / 8 * (1 - (1 / 2 : ℝ) ^ (k + 1))
    calc
      _ ≤ m / 8 * (1 - (1 / 2 : ℝ) ^ k) + m * weight k := add_le_add ih hγ
      _ = _ := by unfold weight; rw [pow_succ]; ring

theorem budget_tendsto (hp : p ≠ ⊤) :
    Tendsto (fun n => 2 * (2 * (budget (𝕜 := 𝕜) hp n).value) * δ (𝕜 := 𝕜) hp n) atTop (𝓝 0) := by
  apply squeeze_zero
  · intro n
    exact mul_nonneg (by linarith [(budget (𝕜 := 𝕜) hp n).ge_one])
      (tolerance_bounds n (states (𝕜 := 𝕜) hp n)).1.le
  · intro n
    have h₁ := γ_decay (𝕜 := 𝕜) hp n
    have h₂ := mul_le_of_le_one_left (weight_pos n).le (states (𝕜 := 𝕜) hp n).floor_le_one
    have h₀ := mul_nonneg (zero_le_one.trans (budget (𝕜 := 𝕜) hp n).ge_one)
      (tolerance_bounds n (states (𝕜 := 𝕜) hp n)).1.le
    dsimp only [γ, block, δ] at h₁ h₀ ⊢
    nlinarith
  · exact weight_tendsto

end KomorebiLp.TowerSchedule
