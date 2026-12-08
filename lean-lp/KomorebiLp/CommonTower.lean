import KomorebiLp.CommonSchedule
import KomorebiLp.HalfLineResult

/-! Realize the shared schedule in the already verified tower and pairing proof. -/

namespace KomorebiLp.CommonTower

open CommonSuccessor CommonSchedule
open scoped ENNReal Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

structure FieldView (𝕜 : Type) [RCLike 𝕜] where
  budget_valid (a : CommonSchedule.State) : CommonBudget.Valid 𝕜 a.block.op (CommonSchedule.budget a)
  margin_valid (n : ℕ) (a : CommonSchedule.State) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let s := CommonSchedule.step n a
    CommonReach.Margin 𝕜 p s.next.op (CommonStageReach.left s) (CommonStageReach.right s)
      8 (1 / 4) (CommonSchedule.margin n a)

theorem realView : FieldView ℝ where
  budget_valid a := (budget_spec a).2.1
  margin_valid n a := (margin_spec n a).2.1

theorem complexView : FieldView ℂ where
  budget_valid a := (budget_spec a).2.2
  margin_valid n a := (margin_spec n a).2.2

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def stage (hp : p ≠ ⊤) (a : CommonSchedule.State) : TowerSchedule.State 𝕜 p where
  block := realize a.block a.d_pos
  reserve := a.reserve
  previous := a.previous
  floor := a.floor
  reserve_pos := a.reserve_pos
  previous_pos := a.previous_pos
  floor_pos := a.floor_pos
  floor_le_one := a.floor_le_one
  norm_budget := by
    change ‖CommonMatrix.realAction (𝕜 := 𝕜) (p := p) a.block.op‖ + a.reserve ≤ 1
    linarith [a.norm_budget 𝕜 p hp]

noncomputable def chosenBudget (view : FieldView 𝕜) (a : CommonSchedule.State) :
    TowerSchedule.Budget (realize (𝕜 := 𝕜) (p := p) a.block a.d_pos) where
  value := CommonSchedule.budget a
  ge_one := (budget_spec a).1
  spec := view.budget_valid a p

@[instance_reducible]
noncomputable def budgetChoice (view : FieldView 𝕜) : TowerSchedule.BudgetChoice 𝕜 p where
  select n b := by
    classical
    let a := CommonSchedule.states n
    by_cases h : b = realize a.block a.d_pos
    · exact h ▸ chosenBudget view a
    · exact ⟨b.budget, b.budget_ge_one, b.budget_spec⟩

theorem budget_at (view : FieldView 𝕜) (n : ℕ) :
    let a := CommonSchedule.states n
    (budgetChoice (p := p) view).select n (realize a.block a.d_pos) = chosenBudget view a := by
  classical
  let a := CommonSchedule.states n
  change @TowerSchedule.BudgetChoice.select 𝕜 _ p _ (budgetChoice view)
      n (realize a.block a.d_pos) = chosenBudget view a
  unfold budgetChoice
  dsimp only
  split
  · rfl
  · contradiction

section Specialize

variable (view : FieldView 𝕜)

theorem tolerance_at (hp : p ≠ ⊤) (n : ℕ) :
    letI := budgetChoice (p := p) view
    TowerSchedule.tolerance n (stage (𝕜 := 𝕜) hp (CommonSchedule.states n)) =
      CommonSchedule.tolerance n (CommonSchedule.states n) := by
  let : TowerSchedule.BudgetChoice 𝕜 p := budgetChoice view
  unfold TowerSchedule.tolerance CommonSchedule.tolerance
  change min _ (min _ (min _ (min _ (_ / (32 * ((budgetChoice view).select n
      (realize (CommonSchedule.states n).block (CommonSchedule.states n).d_pos)).value))))) = _
  rw [budget_at]
  rfl

noncomputable def chosenStep (hp : p ≠ ⊤) (n : ℕ) :
    let a := CommonSchedule.states n
    let b := (stage (𝕜 := 𝕜) hp a).block
    Σ s : TowerBlock.Step b (CommonSchedule.tolerance n a), TowerSchedule.Reach b s :=
  let a := CommonSchedule.states n
  let s := CommonSchedule.step n a
  ⟨s.realizeStep hp a.d_pos (tolerance_pos n a) (norm_le_one a) (next_le_one n a),
    CommonStageReach.realizedReach s hp a.d_pos (tolerance_pos n a) (norm_le_one a) (next_le_one n a)
      (CommonSchedule.margin n a) (margin_spec n a).1 (view.margin_valid n a p)⟩

@[instance_reducible]
noncomputable def stepChoice : @TowerSchedule.StepChoice 𝕜 _ p _ (budgetChoice view) := by
  letI := budgetChoice (p := p) view
  refine ⟨fun hp n a => ?_⟩
  classical
  by_cases he : a = stage (𝕜 := 𝕜) hp (CommonSchedule.states n)
  · subst a
    rw [tolerance_at view hp n]
    exact chosenStep view hp n
  · exact TowerSchedule.defaultStepChoice.select hp n a

theorem step_at (hp : p ≠ ⊤) (n : ℕ) :
    letI := budgetChoice (p := p) view
    HEq ((stepChoice (p := p) view).select hp n (stage (𝕜 := 𝕜) hp (CommonSchedule.states n)))
      (chosenStep view hp n) := by
  let : TowerSchedule.BudgetChoice 𝕜 p := budgetChoice view
  classical
  simp only [stepChoice]
  exact cast_heq _ _

private theorem next_of_heq {b : TowerBlock.Block 𝕜 p} {r t : ℝ}
    {s : Σ x : TowerBlock.Step b r, TowerSchedule.Reach b x}
    {u : Σ x : TowerBlock.Step b t, TowerSchedule.Reach b x} (he : r = t) (h : HEq s u) :
    s.1.next = u.1.next := by
  subst t
  rw [eq_of_heq h]

private theorem margin_of_heq {b : TowerBlock.Block 𝕜 p} {r t : ℝ}
    {s : Σ x : TowerBlock.Step b r, TowerSchedule.Reach b x}
    {u : Σ x : TowerBlock.Step b t, TowerSchedule.Reach b x} (he : r = t) (h : HEq s u) :
    s.2.value = u.2.value := by
  subst t
  rw [eq_of_heq h]

theorem initial_eq : TowerBlock.initial (𝕜 := 𝕜) (p := p) =
    realize CommonSchedule.initial one_pos := by
  refine TowerBlock.Block.eq_of_cyclic_data (TowerBlock.initial (𝕜 := 𝕜) (p := p))
    (realize CommonSchedule.initial one_pos) rfl ?_ ?_ <;> apply heq_of_eq
  · change 0 = CommonMatrix.realAction (𝕜 := 𝕜) (p := p) 0
    rw [map_zero]
  · change PiLp.single p (0 : Fin 1) 1 = CommonCyclic.seed (𝕜 := 𝕜) p (fun _ : Fin 1 => 1)
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [CommonCyclic.seed]

theorem stages_eq (hp : p ≠ ⊤) (n : ℕ) :
    letI := budgetChoice (p := p) view
    letI := stepChoice (p := p) view
    TowerSchedule.states (𝕜 := 𝕜) hp n = stage hp (CommonSchedule.states n) := by
  let : TowerSchedule.BudgetChoice 𝕜 p := budgetChoice view
  let : TowerSchedule.StepChoice 𝕜 p := stepChoice view
  induction n with
  | zero =>
    change TowerSchedule.start = stage hp CommonSchedule.start
    unfold TowerSchedule.start stage CommonSchedule.start
    congr 1
    exact initial_eq
  | succ n ih =>
    rw [TowerSchedule.states, ih, CommonSchedule.states]
    let a := CommonSchedule.states n
    have h := step_at view hp n
    let S := chosenStep (p := p) view hp n
    have hnext : (TowerSchedule.chooseStep hp n (stage (𝕜 := 𝕜) hp a)).next = S.1.next :=
      next_of_heq (tolerance_at view hp n) h
    have hm : TowerSchedule.margin hp n (stage (𝕜 := 𝕜) hp a) = CommonSchedule.margin n a :=
      margin_of_heq (tolerance_at view hp n) h
    have hreal : S.1.next = realize (CommonSchedule.step n a).next (Nat.mul_pos a.d_pos (Nat.succ_pos _)) :=
      (CommonSchedule.step n a).realizeStep_next hp a.d_pos (tolerance_pos n a) (norm_le_one a) (next_le_one n a)
    unfold TowerSchedule.advance CommonSchedule.advance stage
    congr 1
    · exact hnext.trans hreal
    · exact tolerance_at view hp n
    · exact congrArg (min a.floor) hm

theorem exists_shared_limit (hp : p ≠ ⊤) :
    letI := budgetChoice (p := p) view
    letI := stepChoice (p := p) view
    (∀ n, TowerSchedule.states (𝕜 := 𝕜) hp n = stage hp (CommonSchedule.states n)) ∧
    ∃ T : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p,
      Filter.Tendsto (DyadicTower.op hp) Filter.atTop (𝓝 T) ∧
      ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 ∧ Limit.NoInvariant T := by
  let : TowerSchedule.BudgetChoice 𝕜 p := budgetChoice view
  let : TowerSchedule.StepChoice 𝕜 p := stepChoice view
  exact ⟨stages_eq view hp, HalfLineResult.exists_limit_operator hp⟩

end Specialize

end KomorebiLp.CommonTower
