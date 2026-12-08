import KomorebiLp.TowerSchedule

/-! Endpoint actions and accumulated errors on the constructed finite tower. -/

namespace KomorebiLp.TowerSplitting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open TowerSchedule TowerBlock DyadicLayout DyadicWiring
open scoped ENNReal Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] [BudgetChoice 𝕜 p] [StepChoice 𝕜 p] (hp : p ≠ ⊤)

noncomputable abbrev Space (n : ℕ) := Coordinates 𝕜 p (block (𝕜 := 𝕜) hp n).d
noncomputable abbrev End (n : ℕ) := Space (𝕜 := 𝕜) hp n →L[𝕜] Space (𝕜 := 𝕜) hp n

def Admissible (n : ℕ) (A : End (𝕜 := 𝕜) hp n) : Prop :=
  A ∈ LinearMap.range (CoefficientBudget.squareEval (block (𝕜 := 𝕜) hp n).op) ∧ ‖A‖ ≤ 1

noncomputable def endpoints (n : ℕ) (A B : End (𝕜 := 𝕜) hp n) : End (𝕜 := 𝕜) hp (n + 1) :=
  conjugate (flatten (step (𝕜 := 𝕜) hp n).n_pos) (FiniteSplit.endpoints A B)

theorem endpoints_lip (n : ℕ) (A B A' B' : End (𝕜 := 𝕜) hp n) :
    ‖endpoints hp n A B - endpoints hp n A' B'‖ ≤ max ‖A - A'‖ ‖B - B'‖ := by
  rw [endpoints, endpoints, ← map_sub, norm_conjugate]
  exact FiniteSplit.norm_endpoints_sub_le hp A B A' B'

theorem admissible_zero (n : ℕ) : Admissible (𝕜 := 𝕜) hp n 0 :=
  ⟨Submodule.zero_mem _, by simp⟩

theorem split_next (n : ℕ) (A B : End (𝕜 := 𝕜) hp n) (hA : Admissible hp n A) (hB : Admissible hp n B) :
    ∃ C : End (𝕜 := 𝕜) hp (n + 1), Admissible hp (n + 1) C ∧ ‖C - endpoints hp n A B‖ ≤ γ (𝕜 := 𝕜) hp n := by
  let b := block (𝕜 := 𝕜) hp n
  let s := step (𝕜 := 𝕜) hp n
  let P := flatten (𝕜 := 𝕜) (p := p) (d := b.d) s.n_pos
  let : Nonempty (Fin b.d) := ⟨⟨0, b.d_pos⟩⟩
  have hbn : ‖b.op‖ ≤ 1 := by
    have h := (states (𝕜 := 𝕜) hp n).norm_budget
    have he := (states (𝕜 := 𝕜) hp n).reserve_pos
    change ‖b.op‖ + _ ≤ 1 at h
    linarith
  obtain ⟨qA, hqA, hcA⟩ := (budget (𝕜 := 𝕜) hp n).spec A hA.1 hA.2
  obtain ⟨qB, hqB, hcB⟩ := (budget (𝕜 := 𝕜) hp n).spec B hB.1 hB.2
  rw [mul_comm (Polynomial.X ^ 2) qA] at hqA
  rw [mul_comm (Polynomial.X ^ 2) qB] at hqB
  have hτ := tolerance_bounds n (states (𝕜 := 𝕜) hp n)
  obtain ⟨q, hqn, hgap⟩ := FiniteSplit.split_multiplier hp b.op hbn b.d_pos b.nilpotent
    hτ.1 hτ.2.2.2.1 s.m s.op s.contractive s.near s.epsilon_ne s.seam qA qB
    (budget (𝕜 := 𝕜) hp n).ge_one hcA hcB (hqA.symm ▸ hA.2) (hqB.symm ▸ hB.2)
  let C := conjugate P (Polynomial.aeval s.op (Polynomial.X ^ 2 * q))
  have hC : C = Polynomial.aeval (block (𝕜 := 𝕜) hp (n + 1)).op (Polynomial.X ^ 2 * q) := by
    change _ = Polynomial.aeval (conjugate P s.op) _
    exact (Polynomial.aeval_algHom_apply (conjugate P) s.op (Polynomial.X ^ 2 * q)).symm
  refine ⟨C, ⟨⟨q, (CoefficientBudget.squareEval_apply _ _).trans hC.symm⟩, ?_⟩, ?_⟩
  · change ‖conjugate P (Polynomial.aeval s.op (Polynomial.X ^ 2 * q))‖ ≤ 1
    rwa [norm_conjugate]
  · change ‖conjugate P (Polynomial.aeval s.op (Polynomial.X ^ 2 * q)) -
      conjugate P (FiniteSplit.endpoints A B)‖ ≤ _
    rw [← map_sub, norm_conjugate]
    rw [hqA, hqB] at hgap
    exact hgap

theorem split_tree (n k : ℕ) (ops : Propagation.Leaves (End (𝕜 := 𝕜) hp) n k)
    (h : Propagation.admissible (Admissible hp) n k ops) :
    ∃ C : End (𝕜 := 𝕜) hp (n + k), Admissible hp (n + k) C ∧
      ‖C - Propagation.assemble (endpoints hp) n k ops‖ ≤ (states (𝕜 := 𝕜) hp n).floor / 8 := by
  obtain ⟨C, hC, hclose⟩ := Propagation.split_tree (Admissible hp) (endpoints hp) (γ hp)
    (endpoints_lip hp) (split_next hp) n k ops h
  refine ⟨C, hC, hclose.trans ((split_error_bound (𝕜 := 𝕜) hp n k).trans ?_)⟩
  have hm := (states (𝕜 := 𝕜) hp n).floor_pos.le
  exact mul_le_of_le_one_right (div_nonneg hm (by norm_num))
    (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])

end KomorebiLp.TowerSplitting
