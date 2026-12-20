module
public import ComparisonIdentity
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
variable {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H : ℕ} {σ : ℕ → ℂ}


variable {a d J : ℕ} {w : ℕ → ℝ} {F : Frame} {p : Two} {f : ℂ → ℂ}
  {R K M B D κ : ℝ}

theorem comparison_estimate (hp : graded a p) (hβ : 0 < β)
    (hr : 0 < R) (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hD : 0 < D)
    (hrow : ‖chi F f d‖ ≤ D)
    (pow : ∀ k : ℕ, ‖F.step d ^ k‖ ≤ M*(R/2)^k)
    (hw : ∀ i, 0 < w i) (loss : ∀ j, 1 / product w j ≤ K / β^j)
    (coeff : ∀ j k, ‖array p (j,k)‖ ≤ B * (β/2)^j / R^k) (j : ℕ) :
    ‖compareRow F f p a d w j‖ ≤ (D*(B*M*2)*K)*(1/2:ℝ)^j := by
  have eval : ‖aeval (F.step d) (row Complex.exp p j)‖ ≤ B*(β/2)^j*M*2 := by
    rw [aeval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    generalize (row Complex.exp p j).natDegree + 1 = n
    calc
      _ ≤ ∑ k ∈ Finset.range n, B*(β/2)^j*M*(1/2:ℝ)^k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul]
        refine (mul_le_mul (coeff j k) (pow k) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [div_pow R,div_pow (1:ℝ),one_pow]
        field_simp
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (summable_geometric_two.sum_le_tsum _ (by intros; positivity)).trans ?_
        rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
        norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [comparison F hp,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (product_pos hw j)]
  have le := (chi F f d).le_opNorm ((aeval (F.step d) (row Complex.exp p j)) x)
  have h := (aeval (F.step d) (row Complex.exp p j)).le_opNorm x
  have lb := le.trans (mul_le_mul hrow
    (h.trans (mul_le_mul_of_nonneg_right eval (norm_nonneg _))) (norm_nonneg _) hD.le)
  rw [← mul_one_div]
  refine (mul_le_mul lb (loss j) (by have := product_pos hw j; positivity) (by positivity)).trans_eq ?_
  rw [div_pow,div_pow]
  field_simp
  ring

def rem (A : ℝ) (J j : ℕ) := if j ≤ J then 0 else A*(1/2:ℝ)^j

theorem rem_small {A : ℝ} (hA : 0 ≤ A) :
    (∀ J, Summable (rem A J)) ∧ Tendsto (fun J => ∑' j, rem A J j) atTop (𝓝 0) := by
  have h (J j) : ‖rem A J j‖ ≤ A*(1/2:ℝ)^j := by
    rw [rem]
    split
    · rw [norm_zero];positivity
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have s := summable_geometric_two.mul_left A
  refine ⟨fun J => Summable.of_norm_bounded s (h J),?_⟩
  have pt (j) : Tendsto (fun J => rem A J j) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with J hJ
    rw [rem,ite_eq_left hJ]
  simpa using (tendsto_tsum_of_dominated_convergence (f := rem A)
    (g := fun _ => (0:ℝ)) s pt (Eventually.of_forall h))

def CloseRows (g v : ℕ → Functional) (r : ℝ) :=
  Summable (fun j => ‖g j-v j‖) ∧ (∑' j, ‖g j-v j‖) < r

theorem CloseRows.add {g v u : ℕ → Functional} {r t : ℝ}
    (a : CloseRows g v r) (b : CloseRows v u t) : CloseRows g u (r+t) := by
  have hn (j) : ‖g j-u j‖ ≤ ‖g j-v j‖ + ‖v j-u j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h := a.1.add b.1
  have s := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hn h
  refine ⟨s,(s.tsum_le_tsum hn h).trans_lt ?_⟩
  rw [a.1.tsum_add b.1]
  exact add_lt_add a.2 b.2

theorem leading_tail (hH : 0 < H) (hβ : 0 < β)
    (early : ∀ i < H, w i = β/32) (hJ : H ≤ J)
    (hg : ∀ j, ‖compareRow F f (interpolant H β σ J)
      (maxOrder (coupling H β σ) H) d w j‖ ≤ D*(1/2:ℝ)^j)
    (sm : Summable (rem D J)) (lt : (∑' j, rem D J j) < κ) :
    CloseRows (compareRow F f (interpolant H β σ J)
      (maxOrder (coupling H β σ) H) d w) (leading F f d H σ) κ := by
  let v := compareRow F f (interpolant H β σ J) (maxOrder (coupling H β σ) H) d w
  have le (j) : ‖v j-leading F f d H σ j‖ ≤ rem D J j := by
    rw [rem]
    split
    next hj =>
      unfold v
      rw [leading_eq hH hJ hβ early F hj,sub_self,norm_zero]
    next hj =>
      rw [leading,dite_eq_right (by omega : ¬j ≤ H),sub_zero]
      exact hg j
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le sm
  exact ⟨s,(s.tsum_le_tsum le sm).trans_lt lt⟩

/-- A single truncation choice works for every sufficiently small
prolongation parameter, cut and block length. -/
theorem late_rows (o : Old Ω) (σ : ℕ → ℂ) (hH : 0 < H) (hβ : 0 < β)
    (hw : ∀ i, 0 < w i) (early : ∀ i < H, w i = β/32)
    (late : ∀ᶠ i in atTop, w i = β) (hk : 0 < κ) (hD : 0 < D) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ J : ℕ in atTop, ∀ (d : ℕ) (F : Frame) (f : ℂ → ℂ),
      Near o s d (F.step d) → ‖chi F f d‖ ≤ D →
      CloseRows (compareRow F f (interpolant H β σ J)
        (maxOrder (coupling H β σ) H) d w) (leading F f d H σ) κ := by
  have hz := constant_zero (coupling H β σ) H
  have hs := kernel_slice (at_zero H β σ) hH
  obtain ⟨R,B,hr,hB,he⟩ := uniform hβ hz (slice hβ hs).2
  obtain ⟨s,M,h1,hM,h2⟩ := uniform_powers o (show 0 < R/2 by positivity)
  obtain ⟨K,hK,h3⟩ := Correction.provisional_product hβ hw late
  have hn : 0 ≤ D*(B*M*2)*K := by positivity
  obtain ⟨sm,lim⟩ := rem_small hn
  refine ⟨s,h1,?_⟩
  filter_upwards [eventually_ge_atTop H,lim.eventually (gt_mem_nhds hk)] with J hJ lt
  intro d F f hF hd
  exact leading_tail hH hβ early hJ
    (comparison_estimate (shape σ H β J) hβ hr hB hM hK hD hd (h2 _ _ hF) hw h3 (he J)) (sm J) lt

end Krylov
end TQ.Bands
end
