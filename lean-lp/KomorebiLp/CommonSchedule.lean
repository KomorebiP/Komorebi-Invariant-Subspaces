import KomorebiLp.CommonStageReach
import KomorebiLp.CommonBudget

/-! A real matrix schedule with choices made before choosing an exponent or field. -/

namespace KomorebiLp.CommonSchedule

open CommonMatrix CommonSuccessor TowerSchedule
open scoped ENNReal

structure State where
  d : ℕ
  d_pos : 0 < d
  block : Block d
  reserve : ℝ
  previous : ℝ
  floor : ℝ
  reserve_pos : 0 < reserve
  previous_pos : 0 < previous
  floor_pos : 0 < floor
  floor_le_one : floor ≤ 1
  norm_budget : UniformBound block.op (1 - reserve)

noncomputable def initial : Block 1 where
  op := 0
  seed := fun _ => 1
  nilpotent := by simp
  cyclic := by
    have h : CommonCyclic.columns (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      simp [CommonCyclic.columns]
    rw [h]
    exact isUnit_one

noncomputable def start : State where
  d := 1
  d_pos := one_pos
  block := initial
  reserve := 1 / 2
  previous := 1
  floor := 1
  reserve_pos := by norm_num
  previous_pos := one_pos
  floor_pos := one_pos
  floor_le_one := le_rfl
  norm_budget := by
    intro 𝕜 inst p instp hp
    change ‖realAction (𝕜 := 𝕜) (p := p) (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ _
    rw [map_zero, norm_zero]
    norm_num

noncomputable def budget (a : State) : ℝ :=
  Classical.choose (CommonBudget.exists_common a.block.op)

theorem budget_spec (a : State) :
    1 ≤ budget a ∧ CommonBudget.Valid ℝ a.block.op (budget a) ∧ CommonBudget.Valid ℂ a.block.op (budget a) :=
  Classical.choose_spec (CommonBudget.exists_common a.block.op)

noncomputable def tolerance (n : ℕ) (a : State) : ℝ :=
  min (a.reserve / 2) (min (a.previous / 2) (min (1 / 3)
    (min (rate n ^ a.d / (2 * (a.d : ℝ))) (a.floor * weight n / (32 * budget a)))))

theorem tolerance_pos (n : ℕ) (a : State) : 0 < tolerance n a := by
  have hd : 0 < (a.d : ℝ) := by exact_mod_cast a.d_pos
  have hL := zero_lt_one.trans_le (budget_spec a).1
  unfold tolerance
  simp only [lt_min_iff]
  exact ⟨by linarith [a.reserve_pos], by linarith [a.previous_pos], by norm_num,
    div_pos (pow_pos (rate_pos n) _) (by positivity),
    div_pos (mul_pos a.floor_pos (weight_pos n)) (by positivity)⟩

theorem norm_le_one (a : State) : UniformBound a.block.op 1 := by
  intro 𝕜 inst p instp hp
  exact (a.norm_budget 𝕜 p hp).trans (by linarith [a.reserve_pos])

noncomputable def step (n : ℕ) (a : State) : Step a.block (tolerance n a) :=
  Classical.choice (exists_step a.block a.d_pos (norm_le_one a) (tolerance_pos n a))

theorem next_bound (n : ℕ) (a : State) : UniformBound (step n a).next.op (1 - a.reserve / 2) := by
  intro 𝕜 inst p instp hp
  have h := (step n a).realized_norm_next (𝕜 := 𝕜) hp
  have hτ : tolerance n a ≤ a.reserve / 2 := min_le_left _ _
  linarith [a.norm_budget 𝕜 p hp]

theorem next_le_one (n : ℕ) (a : State) : UniformBound (step n a).next.op 1 := by
  intro 𝕜 inst p instp hp
  exact (next_bound n a 𝕜 p hp).trans (by linarith [a.reserve_pos])

noncomputable def margin (n : ℕ) (a : State) : ℝ :=
  Classical.choose (CommonStageReach.uniform_margin (step n a) a.d_pos (tolerance_pos n a)
    (norm_le_one a) (next_le_one n a))

theorem margin_spec (n : ℕ) (a : State) :
    let s := step n a
    0 < margin n a ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        CommonReach.Margin ℝ p s.next.op (CommonStageReach.left s) (CommonStageReach.right s) 8 (1 / 4) (margin n a)) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        CommonReach.Margin ℂ p s.next.op (CommonStageReach.left s) (CommonStageReach.right s) 8 (1 / 4) (margin n a)) :=
  Classical.choose_spec (CommonStageReach.uniform_margin (step n a) a.d_pos (tolerance_pos n a)
    (norm_le_one a) (next_le_one n a))

noncomputable def advance (n : ℕ) (a : State) : State where
  d := a.d * ((step n a).order.count + 1)
  d_pos := Nat.mul_pos a.d_pos (Nat.succ_pos _)
  block := (step n a).next
  reserve := a.reserve / 2
  previous := tolerance n a
  floor := min a.floor (margin n a)
  reserve_pos := by linarith [a.reserve_pos]
  previous_pos := tolerance_pos n a
  floor_pos := lt_min a.floor_pos (margin_spec n a).1
  floor_le_one := (min_le_left _ _).trans a.floor_le_one
  norm_budget := next_bound n a

noncomputable def states : ℕ → State
  | 0 => start
  | n + 1 => advance n (states n)

end KomorebiLp.CommonSchedule
