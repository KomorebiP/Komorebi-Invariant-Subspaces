import KomorebiLp.TowerObservers

/-! Select a positive mass of paths satisfying the finite Reach conditions. -/

namespace KomorebiLp.TowerSelection

open TowerSchedule TowerSplitting TowerObservers
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] [BudgetChoice 𝕜 p] [StepChoice 𝕜 p] (hp : p ≠ ⊤)

theorem project_sub (n k : ℕ) (x y : Space (𝕜 := 𝕜) hp (n + k)) (path : BinaryObservers.Path k) :
    BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k (x - y) path =
      BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k x path -
        BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k y path := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [BinaryObservers.project, map_sub]
    apply ih

theorem reach_at_depth (η : ℝ)
    (htest : ∀ n k (φ : Space (𝕜 := 𝕜) hp (n + 1 + k) →L[𝕜] 𝕜)
      (b : Space (𝕜 := 𝕜) hp n), ‖φ‖ ≤ 1 → ‖b‖ ≤ 1 →
      1 - η ≤ RCLike.re (φ (BottomObservers.assemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => b))) →
      Fibers.mass (BinaryObservers.weight k) (fun path =>
        RCLike.re (BottomObservers.restrict (Space (𝕜 := 𝕜) hp) (up hp) n k φ (path, true) b) ≤ 1 / 2) ≤ 1 / 8)
    (n k : ℕ) (v : Space (𝕜 := 𝕜) hp (n + 1 + k))
    (φ : Space (𝕜 := 𝕜) hp (n + 1 + k) →L[𝕜] 𝕜) (a b : Space (𝕜 := 𝕜) hp n)
    (hv : ‖v‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) (ha : 3 / 4 ≤ ‖a‖) (hb : ‖b‖ ≤ 1)
    (hdiff : ‖v - BottomObservers.assemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => a)‖ ≤ 1 / 64)
    (hbpair : 1 - η ≤ RCLike.re (φ (BottomObservers.assemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => b)))) :
    ∃ C : End (𝕜 := 𝕜) hp (n + 1 + k), Admissible hp _ C ∧
      margin hp n (states (𝕜 := 𝕜) hp n) / 4 ≤ RCLike.re (φ (C v)) := by
  classical
  let V := Space (𝕜 := 𝕜) hp
  let w := BottomObservers.assemble V (up hp) n k (fun _ => a)
  let X := BinaryObservers.project V (down hp) (n + 1) k v
  let F := BinaryObservers.restrict V (up hp) (n + 1) k φ
  let e := BinaryObservers.project V (down hp) (n + 1) k (v - w)
  let bad (s : BinaryObservers.Path k) := RCLike.re (F s (up hp n true b)) ≤ 1 / 2
  let cost : Fin 4 → BinaryObservers.Path k → ℝ :=
    ![fun s => (1 / 8 : ℝ) * ‖X s‖, fun s => (1 / 8 : ℝ) * ‖F s‖,
      fun s => 8 * ‖e s‖, fun s => if bad s then 1 else 0]
  have hnonneg (j : Fin 4) (s : BinaryObservers.Path k) : 0 ≤ cost j s := by
    fin_cases j
    · exact mul_nonneg (by norm_num) (norm_nonneg _)
    · exact mul_nonneg (by norm_num) (norm_nonneg _)
    · exact mul_nonneg (by norm_num) (norm_nonneg _)
    · change 0 ≤ if bad s then 1 else 0
      split_ifs <;> norm_num
  have hmean (j : Fin 4) : Fibers.mean (BinaryObservers.weight k) (cost j) ≤ 1 / 8 := by
    fin_cases j
    · change Fibers.mean _ (fun s => (1 / 8 : ℝ) * ‖X s‖) ≤ _
      rw [Fibers.mean_mul]
      have h := (primal_first_moment hp (n + 1) k v).trans hv
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans_eq (mul_one _)
    · change Fibers.mean _ (fun s => (1 / 8 : ℝ) * ‖F s‖) ≤ _
      rw [Fibers.mean_mul]
      have h := (dual_first_moment hp (n + 1) k φ).trans hφ
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans_eq (mul_one _)
    · change Fibers.mean _ (fun s => 8 * ‖e s‖) ≤ _
      rw [Fibers.mean_mul]
      have h := (primal_first_moment hp (n + 1) k (v - w)).trans hdiff
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by norm_num)
    · exact htest n k φ b hφ hb hbpair
  let good (s : BinaryObservers.Path k) := ∀ j, cost j s < 1
  have hm : 1 / 2 ≤ Fibers.mass (BinaryObservers.weight k) good :=
    Fibers.good_mass _ cost (fun s => (BinaryObservers.weight_pos k s).le) (BinaryObservers.weight_sum k) hnonneg hmean
  apply lift_good_pairings hp (n + 1) k v φ hv hφ _ (margin_pos hp n _) (floor_le_previous_margin hp n) good hm
  intro s hs
  have hX : ‖X s‖ ≤ 8 := by
    have h : (1 / 8 : ℝ) * ‖X s‖ < 1 := hs 0
    linarith
  have hF : ‖F s‖ ≤ 8 := by
    have h : (1 / 8 : ℝ) * ‖F s‖ < 1 := hs 1
    linarith
  have he : 8 * ‖e s‖ < 1 := hs 2
  have hbad : ¬bad s := by
    intro h
    have h' : (if bad s then (1 : ℝ) else 0) < 1 := hs 3
    simp [h] at h'
  have hw : BinaryObservers.project V (down hp) (n + 1) k w s =
      BinaryObservers.join V (up hp) n a a :=
    project_reassemble_constant hp (n + 1) k _ s
  have hproj : e s = X s - BinaryObservers.join V (up hp) n a a := by
    dsimp only [e, X]
    rw [project_sub hp, hw]
  have hdown : down hp n false (e s) = down hp n false (X s) - a := by
    rw [hproj, map_sub, down_join_duplicate]
  have hbnd := down_norm_bound hp n false (e s)
  rw [hdown] at hbnd
  have hl : 1 / 2 ≤ ‖down hp n false (X s)‖ := by
    have htri := norm_sub_norm_le a (down hp n false (X s))
    rw [norm_sub_rev] at htri
    linarith
  exact leaf_reach hp n (X s) (F s) b hX hF hb hl (lt_of_not_ge hbad).le

end KomorebiLp.TowerSelection
