import KomorebiLp.TowerSchedule
import KomorebiLp.MainBridge
import KomorebiLp.AmbientTails

/-! The concrete dyadic tower and its compatible ambient operators. -/

namespace KomorebiLp.DyadicTower

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open TowerSchedule DyadicStages DyadicWiring DyadicLayout Filter
open scoped ENNReal Polynomial Topology

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] [BudgetChoice 𝕜 p] [StepChoice 𝕜 p]
variable (hp : p ≠ ⊤)

noncomputable abbrev dim (n : ℕ) : ℕ := (block (𝕜 := 𝕜) hp n).d
noncomputable abbrev K (n : ℕ) : Submodule 𝕜 (HalfLineLp 𝕜 p) := stage 𝕜 p n (dim (𝕜 := 𝕜) hp n)

theorem growth (n : ℕ) : 3 * dim (𝕜 := 𝕜) hp n ≤ dim (𝕜 := 𝕜) hp (n + 1) :=
  (step (𝕜 := 𝕜) hp n).grow

theorem monotone : Monotone (K (𝕜 := 𝕜) hp) :=
  stages_monotone _ (fun n => (by omega : 2 * dim (𝕜 := 𝕜) hp n ≤ 3 * dim (𝕜 := 𝕜) hp n).trans (growth hp n))

theorem dense : Dense (↑(⨆ n, K (𝕜 := 𝕜) hp n) : Set (HalfLineLp 𝕜 p)) :=
  DyadicDense.dense_growing_stages hp _ ((block (𝕜 := 𝕜) hp 0).d_pos) (growth hp)

noncomputable def repetition (n : ℕ) : (K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) →ₐ[𝕜]
    (K (𝕜 := 𝕜) hp (n + 1) →L[𝕜] K (𝕜 := 𝕜) hp (n + 1)) :=
  repeatStage hp n (step (𝕜 := 𝕜) hp n).n_pos

theorem repetition_norm (n : ℕ) (A : K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) :
    ‖repetition hp n A‖ = ‖A‖ := norm_repeatStage hp n (step (𝕜 := 𝕜) hp n).n_pos A

theorem repetition_compat (n : ℕ) (A : K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) (v : K (𝕜 := 𝕜) hp n) :
    let inc := Submodule.inclusion (monotone (𝕜 := 𝕜) hp (Nat.le_succ n))
    repetition hp n A (inc v) = inc (A v) :=
  repeatStage_compat hp n (step (𝕜 := 𝕜) hp n).n_pos A v

noncomputable def representation (n : ℕ) : (K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) →ₐ[𝕜]
    (HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p) :=
  AmbientTails.embedding (𝕜 := 𝕜) (E := HalfLineLp 𝕜 p) (K (𝕜 := 𝕜) hp) (repetition (𝕜 := 𝕜) hp) (monotone (𝕜 := 𝕜) hp)
    (repetition_compat (𝕜 := 𝕜) hp) (repetition_norm (𝕜 := 𝕜) hp) (dense (𝕜 := 𝕜) hp) n

theorem representation_norm (n : ℕ) (A : K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) :
    ‖representation hp n A‖ = ‖A‖ := AmbientTails.embedding_norm (K (𝕜 := 𝕜) hp) (repetition (𝕜 := 𝕜) hp)
      (monotone (𝕜 := 𝕜) hp) (repetition_compat (𝕜 := 𝕜) hp) (repetition_norm (𝕜 := 𝕜) hp) (dense (𝕜 := 𝕜) hp) n A

theorem representation_step (n : ℕ) (A : K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) :
    representation hp (n + 1) (repetition hp n A) = representation hp n A :=
  AmbientTails.embedding_step (K (𝕜 := 𝕜) hp) (repetition (𝕜 := 𝕜) hp) (monotone (𝕜 := 𝕜) hp)
    (repetition_compat (𝕜 := 𝕜) hp) (repetition_norm (𝕜 := 𝕜) hp) (dense (𝕜 := 𝕜) hp) n A

theorem representation_value (n : ℕ) (A : K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n) (x : K (𝕜 := 𝕜) hp n) :
    representation hp n A x = (A x : HalfLineLp 𝕜 p) := by
  have he := AmbientTails.embedding_apply (K (𝕜 := 𝕜) hp) (repetition (𝕜 := 𝕜) hp) (monotone (𝕜 := 𝕜) hp)
    (repetition_compat (𝕜 := 𝕜) hp) (repetition_norm (𝕜 := 𝕜) hp) (dense (𝕜 := 𝕜) hp) (le_refl n) A x
  rw [AmbientTails.along_self, AlgHom.id_apply] at he
  exact he

noncomputable def stageOperator (n : ℕ) : K (𝕜 := 𝕜) hp n →L[𝕜] K (𝕜 := 𝕜) hp n :=
  conjugate (dyadicEquiv hp n (dim (𝕜 := 𝕜) hp n)) (block (𝕜 := 𝕜) hp n).op

theorem stageOperator_norm (n : ℕ) : ‖stageOperator (𝕜 := 𝕜) hp n‖ = ‖(block (𝕜 := 𝕜) hp n).op‖ :=
  norm_conjugate _ _

theorem stageOperator_nilpotent (n : ℕ) : stageOperator (𝕜 := 𝕜) hp n ^ dim (𝕜 := 𝕜) hp n = 0 := by
  unfold stageOperator
  rw [← map_pow, (block (𝕜 := 𝕜) hp n).nilpotent, map_zero]

theorem stageOperator_step (n : ℕ) :
    ‖stageOperator (𝕜 := 𝕜) hp (n + 1) - repetition hp n (stageOperator hp n)‖ ≤ δ (𝕜 := 𝕜) hp n := by
  let b := block (𝕜 := 𝕜) hp n
  let s := step (𝕜 := 𝕜) hp n
  let Q := dyadicEquiv (𝕜 := 𝕜) hp n b.d
  let P := slotChart (𝕜 := 𝕜) (p := p) (d := b.d) hp n s.n_pos
  have h₀ : repetition hp n (stageOperator hp n) = conjugate P (SlotOperators.replicate b.op) := by
    change conjugate P (SlotOperators.replicate (conjugate Q.symm (conjugate Q b.op))) = _
    have he : conjugate Q.symm (conjugate Q b.op) = b.op := by ext x; simp
    rw [he]
  have h₁ : stageOperator hp (n + 1) = conjugate P s.op := by
    change conjugate (dyadicEquiv hp (n + 1) s.next.d) (conjugate (flatten s.n_pos) s.op) = _
    ext x
    rfl
  rw [h₁, h₀]
  let R : _ →L[𝕜] _ := SlotOperators.replicate (p := p) (ι := Fin (s.m.N + 1)) b.op
  change ‖conjugate P s.op - conjugate P R‖ ≤ _
  calc
    _ = ‖conjugate P (s.op - R)‖ := congrArg norm (map_sub (conjugate P) s.op R).symm
    _ = ‖s.op - R‖ := norm_conjugate _ _
    _ ≤ _ := s.near

noncomputable def op (n : ℕ) : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p :=
  representation hp n (stageOperator hp n)

theorem op_contract (n : ℕ) : ‖op (𝕜 := 𝕜) hp n‖ ≤ 1 := by
  rw [op, representation_norm, stageOperator_norm]
  have h := (states (𝕜 := 𝕜) hp n).norm_budget
  have he := (states (𝕜 := 𝕜) hp n).reserve_pos
  change ‖(block (𝕜 := 𝕜) hp n).op‖ + _ ≤ 1 at h
  linarith

theorem op_nilpotent (n : ℕ) : op (𝕜 := 𝕜) hp n ^ dim (𝕜 := 𝕜) hp n = 0 := by
  rw [op, ← map_pow, stageOperator_nilpotent, map_zero]

theorem op_step (n : ℕ) : ‖op (𝕜 := 𝕜) hp (n + 1) - op hp n‖ ≤ δ (𝕜 := 𝕜) hp n := by
  unfold op
  rw [← representation_step hp n (stageOperator hp n), ← map_sub, representation_norm]
  exact stageOperator_step hp n

/-- The concrete approximants already have a quasinilpotent norm limit. -/
theorem exists_norm_limit :
    ∃ T : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p,
      Tendsto (op hp) atTop (𝓝 T) ∧ ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 := by
  let : Nontrivial (HalfLineLp 𝕜 p) := halfLineLp_nontrivial hp
  obtain ⟨T, hT, htail⟩ := Decay.geometric_tower_limit (op (𝕜 := 𝕜) hp) (δ (𝕜 := 𝕜) hp)
    (op_step hp) (successive_halve hp)
  have hnorm : ‖T‖ ≤ 1 := le_of_tendsto' hT.norm (op_contract hp)
  have hfast (n : ℕ) : (dim (𝕜 := 𝕜) hp n : ℝ) * ‖T - op hp n‖ ≤ rate n ^ dim (𝕜 := 𝕜) hp n := by
    calc
      _ ≤ (dim (𝕜 := 𝕜) hp n : ℝ) * (2 * δ (𝕜 := 𝕜) hp n) :=
        mul_le_mul_of_nonneg_left (htail n) (Nat.cast_nonneg _)
      _ = 2 * (dim (𝕜 := 𝕜) hp n : ℝ) * δ (𝕜 := 𝕜) hp n := by ring
      _ ≤ _ := fast hp n
  exact ⟨T, hT, hnorm, Decay.spectralRadius_eq_zero T
    (Decay.fastDecay_of_stages T (op hp) (dim (𝕜 := 𝕜) hp) rate hnorm (op_contract hp)
      (fun n => (block (𝕜 := 𝕜) hp n).d_pos) (fun n => (rate_pos n).le)
      (op_nilpotent hp) hfast rate_tendsto)⟩

noncomputable def approx : ℕ → HalfLineLp 𝕜 p → HalfLineLp 𝕜 p :=
  Classical.choose (dyadic_approximants hp (dim (𝕜 := 𝕜) hp) (block (𝕜 := 𝕜) hp 0).d_pos (growth hp))

theorem approx_mem (n : ℕ) (x : HalfLineLp 𝕜 p) : approx hp n x ∈ K hp n ∧ ‖approx hp n x‖ ≤ ‖x‖ :=
  (Classical.choose_spec (dyadic_approximants hp (dim (𝕜 := 𝕜) hp) (block (𝕜 := 𝕜) hp 0).d_pos (growth hp))).1 n x

theorem approx_tendsto (x : HalfLineLp 𝕜 p) : Tendsto (fun n => approx hp n x) atTop (𝓝 x) :=
  (Classical.choose_spec (dyadic_approximants hp (dim (𝕜 := 𝕜) hp) (block (𝕜 := 𝕜) hp 0).d_pos (growth hp))).2 x

def PairingCondition : Prop :=
  ∀ (x : HalfLineLp 𝕜 p) (φ : HalfLineLp 𝕜 p →L[𝕜] 𝕜), x ≠ 0 → φ ≠ 0 →
    ∃ μ > (0 : ℝ), ∀ᶠ n in atTop, ∃ q : 𝕜[X],
      Assembler.coeffCost q ≤ 2 * (budget (𝕜 := 𝕜) hp n).value ∧
      ‖Polynomial.aeval (stageOperator (𝕜 := 𝕜) hp n) q‖ ≤ 1 ∧
      μ ≤ RCLike.re (φ (Polynomial.aeval (stageOperator (𝕜 := 𝕜) hp n) q
        (⟨approx hp n x, (approx_mem hp n x).1⟩ : K hp n) : HalfLineLp 𝕜 p))

/-- The dyadic construction supplies every stage estimate except the pairing witnesses. -/
noncomputable def estimates (hφ : PairingCondition (𝕜 := 𝕜) hp) : Assembler.StageEstimates 𝕜 (HalfLineLp 𝕜 p) where
  op := op hp
  d := dim (𝕜 := 𝕜) hp
  δ := δ (𝕜 := 𝕜) hp
  rate := rate
  budget n := 2 * (budget (𝕜 := 𝕜) hp n).value
  approx := approx hp
  contractive := op_contract hp
  d_pos n := (block (𝕜 := 𝕜) hp n).d_pos
  rate_nonneg n := (rate_pos n).le
  nilpotent := op_nilpotent hp
  step := op_step hp
  halve := successive_halve hp
  fast := fast hp
  rate_lim := rate_tendsto
  budget_lim := budget_tendsto hp
  approx_lim := approx_tendsto hp
  stagePairing x φ hx hf := by
    obtain ⟨μ, hμ, ha⟩ := hφ x φ hx hf
    refine ⟨μ, hμ, ha.mono fun n hn => ?_⟩
    obtain ⟨q, hq, hqn, hpair⟩ := hn
    refine ⟨q, hq, ?_, ?_⟩
    · rw [op, Polynomial.aeval_algHom_apply (representation hp n), representation_norm]
      exact hqn
    · rw [op, Polynomial.aeval_algHom_apply (representation hp n)]
      let y : K (𝕜 := 𝕜) hp n := ⟨approx hp n x, (approx_mem hp n x).1⟩
      change μ ≤ RCLike.re (φ (representation hp n (Polynomial.aeval (stageOperator hp n) q) y))
      rw [representation_value]
      exact hpair

end KomorebiLp.DyadicTower
