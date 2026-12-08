import KomorebiLp.PositivePathPairing
import KomorebiLp.PositiveSchedule

/-! The same finite pairing lower bound for all primal and dual exponents. -/

namespace KomorebiLp.PositiveSeparation

open PositiveCompanion PositiveMatrixTower PositiveReach PositivePathPairing PositivePathSplit
  WeightedSuccessor
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] PositiveCompanion.dim

noncomputable def extend (n : ℕ) (x : K (dim n)) : K (dim (n + 1)) :=
  WithLp.toLp 2 fun i => ((slotIndex (dim n)).symm i).elim (fun j => x j.1) (fun _ => 0)

@[simp] theorem extend_copy (n : ℕ) (x : K (dim n)) (i : Fin (dim n)) (b : Bool) :
    extend n x (slotIndex (dim n) (.inl (i, b))) = x i := by
  change (Sum.elim _ _ ((slotIndex (dim n)).symm (slotIndex (dim n) (.inl (i, b))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem extend_fresh (n : ℕ) (x : K (dim n)) (i : FreshSlot (dim n)) :
    extend n x (slotIndex (dim n) (.inr i)) = 0 := by
  change (Sum.elim _ _ ((slotIndex (dim n)).symm (slotIndex (dim n) (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem pull_extend (n : ℕ) (b : Bool) (x : K (dim n)) :
    pull n b (extend n x) = x := by
  ext i
  simp only [pull_apply, extend_copy]

noncomputable def extendPath (n : ℕ) (x : K (dim n)) : (k : ℕ) → K (dim (n + k))
  | 0 => x
  | k + 1 => extend (n + k) (extendPath n x k)

@[simp] theorem pull_extendPath (n : ℕ) (x : K (dim n)) (k : ℕ) (s : Path k) :
    pullPath n k s (extendPath n x k) = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (pullPath n k (Fin.tail s)) (pull_extend _ _ _)).trans (ih _)

@[simp] theorem pull_sub (n : ℕ) (b : Bool) (x y : K (dim (n + 1))) :
    pull n b (x - y) = pull n b x - pull n b y := by
  ext i
  simp only [pull_apply, PiLp.sub_apply]

@[simp] theorem pullPath_sub (n k : ℕ) (s : Path k) (x y : K (dim (n + k))) :
    pullPath n k s (x - y) = pullPath n k s x - pullPath n k s y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (pullPath n k (Fin.tail s)) (pull_sub (n + k) (s 0) x y)).trans (ih _ _ _)

@[simp] theorem mass_extend (n : ℕ) (x : K (dim n)) :
    mass (weights (n + 1)) (extend n x) = mass (weights n) x := by
  have hw (i : Fin (dim n)) (b : Bool) :
      weights (n + 1) (slotIndex (dim n) (.inl (i, b))) = weights n i / 2 :=
    cell_copy_length n i b
  unfold mass
  rw [← (slotIndex (dim n)).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [extend_copy, extend_fresh, norm_zero, mul_zero, Finset.sum_const_zero, add_zero,
    hw, Fintype.sum_bool]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem mass_error {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (x a : K d) :
    mass w x ≤ mass w a + mass w (x - a) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, PiLp.sub_apply]
  exact mul_le_mul_of_nonneg_left (norm_le_insert' (x i) (a i)) (hw i)

private theorem endpoint_error (n : ℕ) (b : Bool) (x a : K (dim (n + 1))) :
    endpointMass n b a ≤ endpointMass n b x + mass (weights (n + 1)) (x - a) := by
  have hem := mass_error (weights n) (fun i => (cell_length_pos n i).le) (pull n b a) (pull n b x)
  have hs (i : Fin (dim n)) : ‖(pull n b a - pull n b x) i‖ = ‖(pull n b (x - a)) i‖ := by
    simp only [PiLp.sub_apply, pull_apply]
    exact norm_sub_rev _ _
  have he : mass (weights n) (pull n b a - pull n b x) = mass (weights n) (pull n b (x - a)) := by
    simp only [mass, hs]
  rw [he] at hem
  have he' : mass (weights n) (pull n b (x - a)) / 2 ≤ mass (weights (n + 1)) (x - a) := by
    have hm := mean_pull_mass_le n (x - a)
    have hpos (c : Bool) : 0 ≤ mass (weights n) (pull n c (x - a)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (cell_length_pos n i).le (norm_nonneg _)
    cases b <;> linarith only [hm, hpos false, hpos true]
  rw [endpointMass_eq, endpointMass_eq]
  linarith only [hem, he']

/-- Compact reach on good paths and a Markov bound on the discarded paths. -/
theorem exists_large_pair (n k : ℕ) (a b : K (dim n))
    (ha : mass (weights n) a ≤ 1) (hb : mass (weights n) b ≤ 1)
    (hal : 3 / 4 ≤ mass (weights n) a) (hbl : 3 / 4 ≤ mass (weights n) b)
    (x y : K (dim (n + 1 + k)))
    (hx : mass (weights (n + 1 + k)) (x - extendPath (n + 1) (extend n a) k) ≤ 1 / 64)
    (hy : mass (weights (n + 1 + k)) (y - extendPath (n + 1) (extend n b) k) ≤ 1 / 64) :
    ∃ leaf : Path k → MatrixOp (dim (n + 1)),
      (∀ s, leaf s ∈ squareIdeal (PositiveSchedule.stage (n + 1)).op ∧
        Bound (weights (n + 1)) (leaf s) 1) ∧
      PositiveSchedule.margin (n + 1) (PositiveSchedule.stage (n + 1)) / 2 ≤
        (pair (weights (n + 1 + k)) (assemble (n + 1) k leaf x) y).re := by
  classical
  let m := PositiveSchedule.margin (n + 1) (PositiveSchedule.stage (n + 1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..
  let v s := pullPath (n + 1) k s x
  let w s := pullPath (n + 1) k s y
  let ex s := mass (weights (n + 1)) (v s - extend n a)
  let ey s := mass (weights (n + 1)) (w s - extend n b)
  let Good s := ex s ≤ 1 / 8 ∧ ey s ≤ 1 / 8
  have hmx : mean k ex ≤ 1 / 64 := by
    simpa only [ex, v, pullPath_sub, pull_extendPath] using
      (mean_path_mass_le (n + 1) k (x - extendPath (n + 1) (extend n a) k)).trans hx
  have hmy : mean k ey ≤ 1 / 64 := by
    simpa only [ey, w, pullPath_sub, pull_extendPath] using
      (mean_path_mass_le (n + 1) k (y - extendPath (n + 1) (extend n b) k)).trans hy
  let bad s : ℝ := if Good s then 0 else 1
  have hbad (s : Path k) : bad s ≤ 8 * (ex s + ey s) := by
    have hn (u : K (dim (n + 1))) : 0 ≤ mass (weights (n + 1)) u :=
      Finset.sum_nonneg fun i _ => mul_nonneg (cell_length_pos (n + 1) i).le (norm_nonneg _)
    have he : 0 ≤ ex s := hn _
    have hf : 0 ≤ ey s := hn _
    by_cases hs : Good s
    · simp only [bad, ite_eq_left hs]
      linarith
    · simp only [bad, ite_eq_right hs]
      by_cases hx' : ex s ≤ 1 / 8
      · have hy' : ¬ ey s ≤ 1 / 8 := fun hy' => hs ⟨hx', hy'⟩
        linarith [lt_of_not_ge hy']
      · linarith [lt_of_not_ge hx']
  have hmb : mean k bad ≤ 1 / 4 := by
    have h := mean_mono k hbad
    rw [mean_mul, mean_add] at h
    linarith
  have hleaf (s : Path k) : ∃ A ∈ squareIdeal (PositiveSchedule.stage (n + 1)).op,
      Bound (weights (n + 1)) A 1 ∧ m + (-m) * bad s ≤ (pair (weights (n + 1)) (A (v s)) (w s)).re := by
    by_cases hs : Good s
    · have hv := mass_error (weights (n + 1)) (fun i => (cell_length_pos (n + 1) i).le) (v s) (extend n a)
      have hw := mass_error (weights (n + 1)) (fun i => (cell_length_pos (n + 1) i).le) (w s) (extend n b)
      have hva := endpoint_error n false (v s) (extend n a)
      have hwb := endpoint_error n true (w s) (extend n b)
      rw [endpointMass_eq n false (extend n a), pull_extend] at hva
      rw [endpointMass_eq n true (extend n b), pull_extend] at hwb
      change _ ≤ _ + ex s at hva
      change _ ≤ _ + ey s at hwb
      rw [mass_extend] at hv hw
      change _ ≤ _ + ex s at hv
      change _ ≤ _ + ey s at hw
      obtain ⟨A, hA, hB, hpair⟩ := PositiveSchedule.margin_spec n _ (v s) (w s)
        (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.1]) (by linarith [hs.2])
      exact ⟨A, hA, hB, by simpa [bad, hs, m] using hpair⟩
    · refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
      · exact (bound_zero _).mono (fun i => (cell_length_pos (n + 1) i).le) zero_le_one
      · simp [bad, hs, pair]
  choose leaf hI hB hpair using hleaf
  refine ⟨leaf, fun s => ⟨hI s, hB s⟩, ?_⟩
  rw [pair_assemble_re]
  have h := mean_mono k hpair
  rw [mean_add, mean_const, mean_mul] at h
  have hl := mul_le_mul_of_nonpos_left hmb (neg_nonpos.mpr hm.le)
  linarith

end KomorebiLp.PositiveSeparation
