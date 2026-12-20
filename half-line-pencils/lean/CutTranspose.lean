module
public import CutPowers
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
variable {l : ℕ → ℝ} {p : ℕ} {q r : ℝ}


/-- The bilinear transpose uses the same coefficients without conjugation. -/
def flip (d : ℕ) (A : Op Space) : Op Space :=
  ∑ j ∈ Finset.range d,
    (∑ i ∈ Finset.range d, A (atom j) i • atRow i).smulRight (atom j)

theorem flip_eval (d : ℕ) (A : Op Space) (x : Space) (j : ℕ) :
    flip d A x j =
      if j < d then ∑ i ∈ Finset.range d, A (atom j) i * x i else 0 := by
  change atRow j (flip d A x) = _
  simp only [flip,sum_apply,map_sum,ContinuousLinearMap.smulRight_apply,
    smul_apply,map_smul,smul_eq_mul,show ∀ i, atRow j (atom i) = spike i j from fun _ => rfl]
  simp [spike,mul_ite,atRow]

theorem flip_sub (d : ℕ) (A B : Op Space) : flip d A - flip d B = flip d (A-B) := by
  apply ContinuousLinearMap.ext
  intro x
  ext j
  simp only [sub_apply,BoundedContinuousFunction.sub_apply,flip_eval]
  split <;> simp [sub_mul,Finset.sum_sub_distrib]

theorem flip_norm {d : ℕ} {A : Op Space} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, ∑ i ∈ Finset.range d, ‖A (atom j) i‖ ≤ M) :
    ‖flip d A‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro j
  rw [flip_eval]
  split
  · refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h j) (norm_nonneg x))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (norm_nonneg _)
  · rw [norm_zero];positivity

theorem finite_expand {x : Space} {d : ℕ} (h : ∀ i ≥ d, x i = 0) :
    x = ∑ i ∈ Finset.range d, x i • atom i := by
  ext j
  change x j = atRow j (∑ i ∈ Finset.range d, x i • atom i)
  simp only [map_sum,map_smul,smul_eq_mul,
    show ∀ i, atRow j (atom i) = spike i j from fun _ => rfl,spike,mul_ite]
  simp
  exact fun e => h j (by omega)

theorem flip_comp (d : ℕ) (A B : Op Space)
    (h : ∀ x : Space, ∀ i ≥ d, B x i = 0) :
    flip d B * flip d A = flip d (A*B) := by
  apply ContinuousLinearMap.ext
  intro x
  ext j
  rw [mul_apply_eq_comp,flip_eval,flip_eval]
  split
  · have exp (k) : (A*B) (atom j) k =
      ∑ i ∈ Finset.range d, B (atom j) i * A (atom i) k := by
      change atRow k (A (B (atom j))) = _
      conv_lhs => rw [finite_expand (h (atom j)),map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,map_smul]
      rfl
    simp_rw [exp,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range d) (t := Finset.range d)
      (f := fun k i => B (atom j) i * A (atom i) k * x k)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [flip_eval,ite_eq_left (Finset.mem_range.mp hi),Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  · rfl

theorem flip_power {d : ℕ} {A : Op Space}
    (h : ∀ x : Space, ∀ i ≥ d, A x i = 0) {n : ℕ} (hn : 0 < n) :
    flip d A ^ n = flip d (A ^ n) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n _ ih => rw [pow_succ',ih,flip_comp _ _ _ h,← pow_succ]

namespace Cut
variable (c : Cut) {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ}

theorem dual_change (hd : c.m < d) :
    ‖flip d ((c.basis hρ).step d) - flip d ((c.basis hρ).step c.m)‖ ≤ ρ := by
  rw [flip_sub]
  exact flip_norm hρ.le (c.col_change hρ hd d)

theorem support_old (hm : c.massAt = Orbit.mass l p 0) (hd : c.m ≤ d)
    (x : Space) (i : ℕ) (hi : d ≤ i) : (c.basis hρ).step c.m x i = 0 := by
  rw [c.compression hρ hm,ite_eq_right (by omega)]

theorem old_powers (hl : ∀ i, 0 < l i) (hm : c.massAt = Orbit.mass l p 0)
    (hd : c.m ≤ d) (hr : 0 < r) {M : ℝ} (hM : 0 < M)
    (hg : ∀ i k, gain l p k i ≤ M*r^k) (n : ℕ) :
    let a := (c.basis hρ).step c.m
    let C := max 1 (c.P.cap * (M*c.U.cap))
    ‖a^n‖ ≤ C*r^n ∧ ‖flip d a ^ n‖ ≤ C*r^n := by
  dsimp only
  by_cases hn : n = 0
  · have h1 : ‖(1:Op Space)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [one_mul];exact le_rfl)
    rw [hn,pow_zero,pow_zero,pow_zero,mul_one]
    exact ⟨h1.trans (le_max_left _ _),h1.trans (le_max_left _ _)⟩
  have pos : 0 < n := by omega
  have h : c.P.cap * (M*r^n * c.U.cap) ≤ max 1 (c.P.cap * (M*c.U.cap)) * r^n := by
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (le_max_right (1:ℝ) (c.P.cap*(M*c.U.cap))) (by positivity : 0 ≤ r^n))
  refine ⟨(c.power_sup hρ hl hm n pos (by positivity : 0 ≤ M*r^n) (fun i => hg i n)).trans h,?_⟩
  rw [flip_power (c.support_old hρ hm hd) pos]
  have hu := c.U.pos
  have hp := c.P.pos
  exact (flip_norm (by positivity) (c.power_col hρ hl hm n pos
    (by positivity : 0 ≤ M*r^n) (fun i => hg i n) d)).trans h

end Cut

/-- One constant works for all admissible cuts and both endpoint
orientations, including the zero power. -/
theorem old_bound {Ω : ℂ → ℂ} (o : Old Ω) (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ (c : Cut), c.P = o.P → c.U = o.U →
      c.massAt = mass o.l o.p 0 → ∀ {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ}, c.m ≤ d →
      ∀ n : ℕ, let a := (c.basis hρ).step c.m
               ‖a^n‖ ≤ M*r^n ∧ ‖flip d a ^ n‖ ≤ M*r^n := by
  obtain ⟨B,hB,h⟩ := gains_uniform o.pos o.hp o.zero hr
  refine ⟨max 1 (o.P.cap*(B*o.U.cap)),one_pos.trans_le (le_max_left _ _),?_⟩
  intro c hP hU hm ρ hρ d hd n
  simpa only [hP,hU] using c.old_powers hρ o.pos hm hd hr hB h n

end TQ.Bands
end
