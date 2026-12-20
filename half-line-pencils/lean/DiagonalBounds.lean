module
public import PrefixCancellation
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands.Krylov
open TQ.Jet
set_option maxHeartbeats 600000
variable {H L : ℕ}

variable {σ : ℕ → ℂ} {R B M : ℝ} {w : ℂ[X] → ℝ}

/-- Only the estimate on a single monomial after substitution is needed.
In particular the same proof applies to either endpoint operator norm. -/
structure Evaluation (w : ℂ[X] → ℝ) (R M : ℝ) : Prop where
  zero : w 0 = 0
  pos : 0 ≤ M
  bound : ∀ (a : ℂ) (k : ℕ), w (C a * X^k) ≤ ‖a‖ * M * (R/4)^k

def Both (F : Fin (H+1) → Fin (H+1) → ℝ) (b : ℝ) :=
  (∀ i, ∑ j, F i j ≤ b) ∧ (∀ j, ∑ i, F i j ≤ b)

def cost (c : ℝ) (l : ℕ) := c * (1/4:ℝ)^l * (4/3)

theorem geometric_sum {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) (k : ι → ℕ) (l : ℕ)
    (large : ∀ i, f i ≠ 0 → l ≤ k i)
    (inj : ∀ i j, f i ≠ 0 → f j ≠ 0 → k i = k j → i = j)
    (bd : ∀ i, f i ≠ 0 → f i ≤ c * (1/4:ℝ)^k i) :
    ∑ i, f i ≤ cost c l := by
  classical
  let S := Finset.univ.filter fun i => f i ≠ 0
  let t := fun i => k i - l
  have mem (i) (hi : i ∈ S) : f i ≠ 0 := (Finset.mem_filter.mp hi).2
  have h : Set.InjOn t S := by
    intro i hi j hj e
    have h1 := large i (mem i hi)
    have h2 := large j (mem j hj)
    exact inj i j (mem i hi) (mem j hj) (by unfold t at e;omega)
  have eq : ∑ i, f i = ∑ i ∈ S, f i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi ho
    exact of_not_not fun hn => ho (Finset.mem_filter.mpr ⟨hi,hn⟩)
  have q := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  rw [eq]
  calc
    _ ≤ ∑ i ∈ S, c * (1/4:ℝ)^l * (1/4:ℝ)^(t i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc,← pow_add,show l+t i = k i from Nat.add_sub_of_le (large i (mem i hi))]
      exact bd i (mem i hi)
    _ = c * (1/4:ℝ)^l * ∑ a ∈ S.image t, (1/4:ℝ)^a := by
      rw [Finset.sum_image h,Finset.mul_sum]
    _ ≤ c * (1/4:ℝ)^l * ∑' a : ℕ, (1/4:ℝ)^a :=
      mul_le_mul_of_nonneg_left (q.sum_le_tsum _ (by intros; positivity)) (by positivity)
    _ = _ := by
      rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num),cost]
      ring

theorem diagonals {c : ℝ} (hc : 0 ≤ c) (F : Fin (H+1) → Fin (H+1) → ℝ) (l : ℕ)
    (a : ∀ i j, F i j ≠ 0 → i.val+l ≤ j.val ∧ F i j ≤ c*(1/4:ℝ)^(j.val-i.val)) :
    Both F (cost c l) := by
  constructor
  · intro i
    apply geometric_sum hc _ (fun j => j.val-i.val)
    · intro j hj; have := (a i j hj).1; omega
    · intro j k hj hk eq
      have := (a i j hj).1
      have := (a i k hk).1
      omega
    · exact fun j hj => (a i j hj).2
  · intro j
    apply geometric_sum hc _ (fun i => j.val-i.val)
    · intro i hi; have := (a i j hi).1; omega
    · intro i k hi hk eq
      have := (a i j hi).1
      have := (a k j hk).1
      omega
    · exact fun i hi => (a i j hi).2

theorem entry (e : Evaluation w R M) (hR : 0 < R) {a : ℂ} {k : ℕ}
    (h : ‖a‖ ≤ B/R^k) : w (C a * X^k) ≤ B*M*(1/4:ℝ)^k := by
  refine (e.bound a k).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h e.pos)
    (by positivity : 0 ≤ (R/4)^k)).trans_eq ?_
  rw [div_pow,div_pow]
  field_simp
  rw [one_pow,mul_one]

theorem Control.nonneg (c : Control σ (H+1) R B) : 0 ≤ B := by
  have a := (c.coefficients 0 (Nat.zero_le _) 0).1
  rw [pow_zero,div_one] at a
  exact (norm_nonneg _).trans a

/-- Arbitrary masks at distance at least l include the two rectangular
restrictions used for separation. With l=0 they include the full matrices. -/
theorem diagonal_bounds (c : Control σ (H+1) R B) (e : Evaluation w R M)
    (mask : Fin (H+1) → Fin (H+1) → Prop) [DecidableRel mask]
    (l : ℕ) (far : ∀ i j, mask i j → i ≤ j → i.val+l ≤ j.val) :
    Both (fun i j => if mask i j then w (basis H σ i j) else 0) (cost (B*M) l) ∧
    Both (fun i j => if mask i j then w (inv (basis H σ) i j) else 0) (cost (B*M) l) := by
  have nn := mul_nonneg c.nonneg e.pos
  constructor
  · apply diagonals nn
    intro i j
    by_cases a : mask i j
    · simp only [ite_eq_left a]
      intro hn
      have ij : i ≤ j := le_of_not_gt (fun h => hn (by rw [(basis_upper H σ).1 _ _ h,e.zero]))
      refine ⟨far _ _ a ij,?_⟩
      rw [basis_formula σ i j ij]
      exact entry e c.radius (c.coefficients _ (by omega) _).2
    · simp [a]
  · apply diagonals nn
    intro i j
    by_cases a : mask i j
    · simp only [ite_eq_left a]
      intro hn
      have ij : i ≤ j := le_of_not_gt (fun h => hn (by
        rw [(inverse_upper (basis_upper H σ)).1 _ _ h,e.zero]))
      refine ⟨far _ _ a ij,?_⟩
      rw [inverse_formula σ i j ij]
      exact entry e c.radius (c.coefficients _ (by omega) _).1
    · simp [a]

/-- The normalized defect has a summable bound independent of H. -/
theorem defect_bound (c : Control σ (H+1) R B) (e : Evaluation w R M)
    (hf : flat σ (H+1) L) :
    Both (fun i j => w (A H σ i j - W H σ i j)) (cost (B*M) L) := by
  let f := fun (i j : Fin (H+1)) => w (A H σ i j - W H σ i j)
  have hj (i j) (hn : f i j ≠ 0) : j.val = H := by
    by_contra he
    exact hn (by unfold f; rw [defect_col,ite_eq_right he,e.zero])
  have large (i j) (hn : f i j ≠ 0) : L ≤ H+1-i.val := by
    exact le_of_not_gt fun h => hn (by unfold f;rw [defect_cancellation σ hf i j h,sub_self,e.zero])
  have bd (i j) (hn : f i j ≠ 0) : f i j ≤ B*M*(1/4:ℝ)^(H+1-i.val) := by
    unfold f
    rw [defect_col,ite_eq_left (hj i j hn),iterate_formula σ _ i (by omega)]
    exact entry e c.radius (c.coefficients _ (by omega) _).2
  have nn := mul_nonneg c.nonneg e.pos
  constructor
  · intro i
    exact geometric_sum nn (f i) (fun _ => H+1-i.val) L (large i)
      (fun j k h g _ => Fin.ext ((hj i j h).trans (hj i k g).symm)) (bd i)
  · intro j
    exact geometric_sum nn (fun i => f i j) (fun i => H+1-i.val) L
      (fun i => large i j) (fun i k _ _ he => by omega) (fun i => bd i j)

theorem cost_limit (c : ℝ) : Tendsto (cost c) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  unfold cost
  simpa using (h.const_mul c).mul_const (4/3)

/-- The two rectangular restrictions share a threshold. No bound
depends on the number of positions, provided H is at least 2L. -/
theorem tail_threshold {ε : ℝ} (hε : 0 < ε) (B M : ℝ) :
    ∀ᶠ l : ℕ in atTop, ∀ (N : ℕ) (s : ℕ → ℂ) (R : ℝ) (w : ℂ[X] → ℝ),
      l+l ≤ N → flat s (N+1) l → Control s (N+1) R B → Evaluation w R M →
      ∃ b t : ℝ, b*t < ε ∧ t < ε ∧
        Both (fun i j => w (basis N s i j)) b ∧
        Both (fun i j => w (inv (basis N s) i j)) b ∧
        Both (fun i j => if i.val = 0 ∧ l ≤ j.val then w (basis N s i j) else 0) t ∧
        Both (fun i j => if i.val ≤ l ∧ j.val = N then w (inv (basis N s) i j) else 0) t ∧
        Both (fun i j => w (A N s i j - W N s i j)) t := by
  have h := cost_limit (B*M)
  have ht := h.const_mul (cost (B*M) 0)
  rw [mul_zero] at ht
  filter_upwards [h.eventually (gt_mem_nhds hε),ht.eventually (gt_mem_nhds hε)]
    with l hl hp
  intro N s r v hN hf hc he
  have full := diagonal_bounds hc he (fun _ _ => True) 0 (by intros;omega)
  simp only [ite_true] at full
  refine ⟨_,_,hp,hl,full.1,full.2,?_,?_,defect_bound hc he hf⟩
  · exact (diagonal_bounds hc he (fun i j => i.val = 0 ∧ l ≤ j.val) l
      (by intro i j h _; omega)).1
  · exact (diagonal_bounds hc he (fun i j => i.val ≤ l ∧ j.val = N) l
      (by intro i j h _; omega)).2

end TQ.Bands.Krylov
end
