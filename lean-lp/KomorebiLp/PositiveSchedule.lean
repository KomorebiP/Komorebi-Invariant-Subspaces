import KomorebiLp.PositiveReach
import KomorebiLp.PositivePathSplit
import KomorebiLp.CoefficientBudget

/-! Choose each positive successor after bounding the loss that its perturbation may cause. -/

namespace KomorebiLp.PositiveSchedule

open PositiveCompanion PositiveMatrixTower PositiveReach PositivePathSplit WeightedSuccessor
open Polynomial

noncomputable def margin : (n : ℕ) → Stage n → ℝ
  | 0, _ => 1
  | n + 1, s => (exists_margin n s).choose

theorem margin_pos (n : ℕ) (s : Stage n) : 0 < margin n s := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact (exists_margin n s).choose_spec.1

theorem margin_spec (n : ℕ) (s : Stage (n + 1)) (x y : K (dim (n + 1)))
    (hx : mass (weights (n + 1)) x ≤ 2) (hy : mass (weights (n + 1)) y ≤ 2)
    (hmx : 1 / 4 ≤ endpointMass n false x) (hmy : 1 / 4 ≤ endpointMass n true y) :
    ∃ A ∈ squareIdeal s.op, Bound (weights (n + 1)) A 1 ∧
      margin (n + 1) s ≤ (pair (weights (n + 1)) (A x) y).re :=
  (exists_margin n s).choose_spec.2 x y hx hy hmx hmy

private theorem exists_coeff_budget {n : ℕ} (s : Stage n) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A ∈ squareIdeal s.op, Bound (weights n) A 1 →
      ∃ q : ℂ[X], aeval s.op (X ^ 2 * q) = A ∧ Assembler.coeffCost (X ^ 2 * q) ≤ 2 * L := by
  obtain ⟨L, hL, h⟩ := CoefficientBudget.exists_coefficient_budget_of_bound s.op (dim n) (by positivity)
  refine ⟨L, hL, fun A hi hb => ?_⟩
  have hnorm : ‖A‖ ≤ dim n := by simpa using hb.opNorm_le
  obtain ⟨q, hq, hcost⟩ := h A hi hnorm
  exact ⟨q, hq, (CoefficientBudget.square_cost q).trans (by linarith)⟩

noncomputable def coeffBudget {n : ℕ} (s : Stage n) : ℝ := (exists_coeff_budget s).choose

theorem coeffBudget_ge_one {n : ℕ} (s : Stage n) : 1 ≤ coeffBudget s :=
  (exists_coeff_budget s).choose_spec.1

theorem coeffBudget_spec {n : ℕ} (s : Stage n) (A : MatrixOp (dim n))
    (hi : A ∈ squareIdeal s.op) (hb : Bound (weights n) A 1) :
    ∃ q : ℂ[X], aeval s.op (X ^ 2 * q) = A ∧
      Assembler.coeffCost (X ^ 2 * q) ≤ 2 * coeffBudget s :=
  (exists_coeff_budget s).choose_spec.2 A hi hb

noncomputable def rate (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

noncomputable def powerCap (n : ℕ) : ℝ := rate n ^ dim n / (2 * dim n)

theorem dim_pos (n : ℕ) : 0 < dim n := (Nat.succ_pos n).trans_le (dim_ge n)

private theorem powerCap_pos (n : ℕ) : 0 < powerCap n := by
  have hd : (0 : ℝ) < dim n := by exact_mod_cast dim_pos n
  unfold powerCap rate
  positivity

/-- The tolerances carried forward with a stage are for its outgoing successor. -/
structure Budgeted (n : ℕ) where
  stage : Stage n
  delta : ℝ
  gamma : ℝ
  delta_pos : 0 < delta
  gamma_pos : 0 < gamma
  delta_power : delta ≤ powerCap n
  delta_coeff : delta ≤ gamma / (4 * coeffBudget stage)
  gamma_margin : gamma ≤ rate n / 8 * margin n stage

private noncomputable def budgeted {n : ℕ} (s : Stage n) (δ γ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) :
    Budgeted n := by
  let g := min (γ / 2) (rate n / 8 * margin n s)
  let d := min (δ / 2) (min (powerCap n) (g / (4 * coeffBudget s)))
  have hg : 0 < g := by
    dsimp [g]
    have := margin_pos n s
    have hr : 0 < rate n := by unfold rate; positivity
    exact lt_min (by positivity) (by positivity)
  have hL : 0 < coeffBudget s := zero_lt_one.trans_le (coeffBudget_ge_one s)
  exact ⟨s, d, g, lt_min (by positivity) (lt_min (powerCap_pos n) (by positivity)),
    hg, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), min_le_right _ _⟩

noncomputable def states : (n : ℕ) → Budgeted n
  | 0 => budgeted initial 1 1 zero_lt_one zero_lt_one
  | n + 1 =>
    let s := states n
    budgeted (exists_next s.stage s.delta_pos s.gamma_pos).choose s.delta s.gamma s.delta_pos s.gamma_pos

noncomputable abbrev stage (n : ℕ) : Stage n := (states n).stage
noncomputable abbrev delta (n : ℕ) : ℝ := (states n).delta
noncomputable abbrev gamma (n : ℕ) : ℝ := (states n).gamma

theorem movement (n : ℕ) :
    Bound (weights (n + 1)) ((stage (n + 1)).op - repeated (stage n)) (delta n) :=
  (exists_next (stage n) (states n).delta_pos (states n).gamma_pos).choose_spec.1

theorem splits (n : ℕ) : Splits (stage n) (stage (n + 1)) (gamma n) :=
  (exists_next (stage n) (states n).delta_pos (states n).gamma_pos).choose_spec.2

theorem delta_halve (n : ℕ) : delta (n + 1) ≤ delta n / 2 := min_le_left _ _

theorem gamma_halve (n : ℕ) : gamma (n + 1) ≤ gamma n / 2 := min_le_left _ _

theorem power_budget (n : ℕ) : (dim n : ℝ) * (2 * delta n) ≤ rate n ^ dim n := by
  have h := (states n).delta_power
  have hd : (0 : ℝ) < dim n := by exact_mod_cast dim_pos n
  unfold powerCap at h
  have h' := (le_div_iff₀ (show 0 < 2 * (dim n : ℝ) by positivity)).mp h
  linarith only [h', show (dim n : ℝ) * (2 * delta n) = delta n * (2 * dim n) by ring]

theorem polynomial_budget (n : ℕ) : (2 * coeffBudget (stage n)) * (2 * delta n) ≤ gamma n := by
  have hL := zero_lt_one.trans_le (coeffBudget_ge_one (stage n))
  have h := (le_div_iff₀ (show 0 < 4 * coeffBudget (stage n) by positivity)).mp (states n).delta_coeff
  exact h.trans_eq' (by ring)

/-- A finite-depth split and the final polynomial perturbation together cost at most one
geometric budget, measured against the margin at the original stage. -/
theorem split_and_limit_budget (n k : ℕ) :
    splitError gamma n k + gamma (n + k) ≤ rate n / 4 * margin n (stage n) := by
  have h (k : ℕ) : splitError gamma n k + 2 * gamma (n + k) ≤ 2 * gamma n := by
    induction k with
    | zero => simp [splitError]
    | succ k ih =>
      have hh := gamma_halve (n + k)
      change splitError gamma n k + gamma (n + k) + 2 * gamma (n + k + 1) ≤ _
      linarith
  have hp := (states (n + k)).gamma_pos
  have hm := (states n).gamma_margin
  change 0 < gamma (n + k) at hp
  change gamma n ≤ rate n / 8 * margin n (stage n) at hm
  linarith [h k]

end KomorebiLp.PositiveSchedule
