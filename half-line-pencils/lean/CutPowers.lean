module
public import PrefixBounds
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
variable {l : ℕ → ℝ} {p : ℕ} {q r : ℝ}


theorem gain_step (hl : ∀ i, 0 < l i) (p k i : ℕ) :
    gain l p (k+1) i = gamma l p i * gain l p k (i+1) := by
  have hi := pre_pos hl p 0 (i+1)
  simp only [gain,gamma,show mass l p i (k+1) = mass l p 0 (i+1+k) by
    simp [mass,Nat.add_comm,Nat.add_left_comm],
    show mass l p (i+1) k = mass l p 0 (i+1+k) by simp [mass],
    show mass l p (i+1) 0 = mass l p 0 (i+1) by simp [mass],
    show mass l p i 0 = mass l p 0 i by simp [mass]]
  field_simp

/-- Absorb a finite initial segment of arbitrary positive weights into
the constant, without changing the geometric rate. -/
theorem gain_start (hl : ∀ i, 0 < l i) (hq : 0 < q) (b : ℕ)
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ i ≥ b, ∀ k, gain l p k i ≤ M*q^k) :
    ∃ M : ℝ, 0 < M ∧ ∀ i k, gain l p k i ≤ M*q^k := by
  induction b with
  | zero =>
    obtain ⟨M,hM,h⟩ := hb
    exact ⟨M,hM,fun i => h i (Nat.zero_le _)⟩
  | succ b ih =>
    apply ih
    obtain ⟨M,hM,h⟩ := hb
    let a := max M (max 1 (gamma l p b * M / q))
    have hu : M ≤ a := le_max_left _ _
    refine ⟨a,hM.trans_le hu,?_⟩
    intro i hi k
    rcases hi.eq_or_lt with rfl|hi
    · cases k with
      | zero =>
        rw [gain,div_self (pre_pos hl _ _ _).ne',pow_zero,mul_one]
        exact (le_max_left _ _).trans (le_max_right _ _)
      | succ k =>
        have hg : 0 < gamma l p b := div_pos (pre_pos hl _ _ _) (pre_pos hl _ _ _)
        rw [gain_step hl]
        refine (mul_le_mul_of_nonneg_left (h (b+1) le_rfl k) hg.le).trans ?_
        have e : gamma l p b * M / q ≤ a :=
          (le_max_right _ _).trans (le_max_right _ _)
        rw [← mul_assoc,pow_succ',← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp e) (by positivity)
    · exact (h i hi k).trans (mul_le_mul_of_nonneg_right hu (by positivity))

theorem gains_uniform (hl : ∀ i, 0 < l i) (hp : 0 < p)
    (hz : Tendsto l atTop (𝓝 0)) (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ i k, gain l p k i ≤ M*r^k := by
  let q := min r 1
  have hq : 0 < q := lt_min hr one_pos
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds (pow_pos hq p)))
  have h : ∃ M : ℝ, 0 < M ∧ ∀ i ≥ b*p, ∀ k, gain l p k i ≤ M*q^k := by
    refine ⟨(q^p)⁻¹,by positivity,?_⟩
    intro i hi k
    have he : b ≤ i/p := (Nat.le_div_iff_mul_le hp).mpr hi
    have ht := late_gain hl hp hq (min_le_right _ _) i (fun j hj => (hb j (he.trans hj)).le) k
    rw [gain,div_le_iff₀ (pre_pos hl _ _ _),inv_mul_eq_div,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    simpa only [mass,zero_add,Nat.add_zero,mul_comm,mul_left_comm,mul_assoc] using ht
  obtain ⟨M,hM,h'⟩ := gain_start hl hq _ h
  exact ⟨M,hM,fun i k => (h' i k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le (min_le_left _ _) k) hM.le)⟩

theorem column_bound (P : Rows) (n j : ℕ) :
    ∑ i ∈ Finset.range n, ‖P.A i j‖ ≤ P.cap := by
  let m := n + j + 1
  let k : Fin m := ⟨j,by unfold m;omega⟩
  have h : (∑ i : Fin m, ‖P.A i.val j‖) ≤ P.cap := P.cols m k
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖P.A i j‖)] at h
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by unfold m;omega : n ≤ m)) (fun _ _ _ => norm_nonneg _)) h

theorem Frame.expand (F : Frame) (d n : ℕ) (hn : 0 < n) (x : Space) :
    (F.step d ^ n) x = ∑ j ∈ Finset.range (d-n), F.r j x • F.x (j+n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ,mul_apply_eq_comp]
  have e : F.step d x = ∑ j ∈ Finset.range (d-1), F.r j x • F.x (j+1) := by
    rw [Frame.step,sum_apply]
    rfl
  rw [e,map_sum]
  symm
  trans ∑ j ∈ Finset.range (d-(n+1)), (F.step d ^ n) (F.r j x • F.x (j+1))
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_smul,F.power_on _ _ _ (by omega),ite_eq_left (by omega),
      show i+1+n = i+(n+1) by omega]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj ho
    simp only [Finset.mem_range] at hj ho
    rw [map_smul,F.power_on _ _ _ (by omega),ite_eq_right (by omega),smul_zero]

namespace Cut
variable (c : Cut) {ρ : ℝ} (hρ : 0 < ρ)

theorem power_entry (hm : c.massAt = Orbit.mass l p 0)
    (n : ℕ) (hn : 0 < n) (x : Space) (i : ℕ) :
    ((c.basis hρ).step c.m ^ n) x i =
      ∑ j ∈ Finset.range (c.m-n), c.P.A i (j+n) *
        ((gain l p n j:ℂ) * c.U.apply x j) := by
  change atRow i (((c.basis hρ).step c.m ^ n) x) = _
  rw [Frame.expand _ _ _ hn,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [map_smul,smul_eq_mul]
  change c.dualRow ρ (c.factor ρ) j x * c.primal ρ (c.factor ρ) (j+n) i = _
  simp only [dualRow,primal,scale,ite_eq_left (by omega : j < c.m),
    ite_eq_left (by omega : j+n < c.m),smul_apply,smul_eq_mul,extract_eval]
  change _ * ((c.massAt (j+n):ℂ)*c.P.A i (j+n)) = _
  rw [hm,gain,show mass l p j n = mass l p 0 (j+n) by simp [mass],
    show mass l p j 0 = mass l p 0 j by simp [mass],Complex.ofReal_div]
  ring

theorem shifted_row (P : Rows) (i m n : ℕ) :
    ∑ j ∈ Finset.range m, ‖P.A i (j+n)‖ ≤ P.cap := by
  have h := P.row_bound i (n+m)
  rw [Finset.sum_range_add] at h
  simp_rw [Nat.add_comm n] at h
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans h

variable {M : ℝ}

theorem power_sup (hl : ∀ i, 0 < l i) (hm : c.massAt = Orbit.mass l p 0)
    (n : ℕ) (hn : 0 < n) (hM : 0 ≤ M) (hg : ∀ j, gain l p n j ≤ M) :
    ‖(c.basis hρ).step c.m ^ n‖ ≤ c.P.cap * (M * c.U.cap) := by
  have hp := c.P.pos
  have hu := c.U.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  rw [c.power_entry hρ hm _ hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (c.m-n), ‖c.P.A i (j+n)‖ * (M * (c.U.cap * ‖x‖)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gain_pos hl _ _ _)]
      have e := (extract c.U j).le_opNorm x
      rw [extract_eval] at e
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hg j)
        (e.trans (mul_le_mul_of_nonneg_right (extract_norm _ _) (norm_nonneg _)))
        (norm_nonneg _) hM) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_assoc,mul_assoc M]
      exact mul_le_mul_of_nonneg_right (shifted_row _ _ _ _) (by positivity)

theorem power_col (hl : ∀ i, 0 < l i) (hm : c.massAt = Orbit.mass l p 0)
    (n : ℕ) (hn : 0 < n) (hM : 0 ≤ M) (hg : ∀ j, gain l p n j ≤ M)
    (N b : ℕ) :
    ∑ i ∈ Finset.range N, ‖((c.basis hρ).step c.m ^ n) (atom b) i‖ ≤
      c.P.cap * (M * c.U.cap) := by
  have hp := c.P.pos
  have hu := c.U.pos
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (c.m-n),
        ‖c.P.A i (j+n)‖ * (M * ‖c.U.A j b‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [c.power_entry hρ hm _ hn]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gain_pos hl _ _ _),
          show c.U.apply (atom b) j = c.U.A j b from c.U.spike_eq _ _]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hg j) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (c.m-n), c.P.cap * (M * ‖c.U.A j b‖) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (column_bound _ _ _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (column_bound _ _ _) hM) hp.le

end Cut

end TQ.Bands
end
