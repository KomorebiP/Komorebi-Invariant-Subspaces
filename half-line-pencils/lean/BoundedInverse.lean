module
public import InverseFormula
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
variable {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H : ℕ} {σ : ℕ → ℂ}


/-- One near-cut hypothesis for either orientation. -/
def Near (o : Old Ω) (s : ℝ) (d : ℕ) (t : Op Space) : Prop :=
  ∃ c : Cut, c.P = o.P ∧ c.U = o.U ∧ c.massAt = mass o.l o.p 0 ∧ c.m < d ∧
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ ≤ s ∧
      (t = (c.basis hρ).step d ∨ t = flip d ((c.basis hρ).step d))

theorem Near.mono {s b : ℝ} {o : Old Ω} {d : ℕ} {t : Op Space}
    (h : Near o s d t) (he : s ≤ b) : Near o b d t := by
  obtain ⟨c,e,u,m,l,r,q,hr,g⟩ := h
  exact ⟨c,e,u,m,l,r,q,hr.trans he,g⟩

theorem uniform_powers (o : Old Ω) {r : ℝ} (hr : 0 < r) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧
      ∀ d t, Near o s d t → ∀ k : ℕ, ‖t^k‖ ≤ M*r^k := by
  obtain ⟨M,hM,h⟩ := old_bound o (by positivity : 0 < r/2)
  refine ⟨r/(2*M),M,by positivity,hM,?_⟩
  rintro d t ⟨c,hp,hu,hm,hd,ρ,hρ,hs,he⟩ k
  have hh := h c hp hu hm hρ hd.le
  rcases he with rfl|rfl
  · simpa using mixed_powers hr hM (fun i => (hh i).1)
      ((c.sup_change hρ hd).trans hs) k 0
  · simpa using mixed_powers hr hM (fun i => (hh i).2)
      ((c.dual_change hρ hd).trans hs) k 0

def weightSum (M : ℝ) (f : ℂ[X]) :=
  ∑ k ∈ Finset.range (f.natDegree+1), ‖f.coeff k‖ * M

theorem eval_weight {t : Op Space} {M : ℝ} (h : ∀ k : ℕ, ‖t^k‖ ≤ M*1^k)
    (f : ℂ[X]) : ‖aeval t f‖ ≤ weightSum M f := by
  rw [aeval_eq_sum_range,weightSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa using h i) (norm_nonneg _)

theorem small_aux (t : Op Space) (n : ℕ) : ‖t^n‖ ≤ ‖t‖^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul];exact le_rfl)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- Uniform reciprocal bound from a possibly large perturbation after
factoring out one power of X. No small norm assumption on t is made. -/
theorem bounded_series (o : Old Ω) (p : ℂ[X]) (hp : p.eval 0 = 1) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      ∀ d t, Near o s d t → ‖aeval t (inverseSeries p d)‖ ≤ C := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr (show (1-p).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_one,hp,sub_self])
  obtain ⟨a,A,ha,hA,h⟩ := uniform_powers o zero_lt_one
  let K := max 1 (weightSum A u)
  have hk : 0 < K := one_pos.trans_le (le_max_left _ _)
  let r := 1/(2*K)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨b,B,hb,hB,g⟩ := uniform_powers o hr
  refine ⟨min a b,2*B,lt_min ha hb,by positivity,?_⟩
  intro d t ht
  have U : ‖aeval t u‖ ≤ K := (eval_weight (h d t (ht.mono (min_le_left _ _))) u).trans
    (le_max_right _ _)
  have ht' := g d t (ht.mono (min_le_right _ _))
  have step (k : ℕ) : ‖aeval t ((1-p)^k)‖ ≤ B*(1/2:ℝ)^k := by
    rw [hu,mul_pow,map_mul,map_pow,aeval_X,map_pow]
    refine (norm_mul_le _ _).trans ((mul_le_mul (ht' k)
      ((small_aux _ _).trans (pow_le_pow_left₀ (norm_nonneg _) U k))
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_assoc,← mul_pow,show r*K = 1/2 by unfold r;field_simp]
  rw [inverseSeries,map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => step i)).trans ?_)
  rw [← Finset.mul_sum]
  have s := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (s.sum_le_tsum _ (by intros;positivity)) hB.le).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

theorem both_of_pointwise {a b : ℝ} {F : Fin (H+1) → Fin (H+1) → ℝ}
    (he : ∀ i j, F i j ≤ a) (hc : ((H+1:ℕ):ℝ)*a ≤ b) : Both F b := by
  have h : ∑ _ : Fin (H+1), a ≤ b := by simpa using hc
  exact ⟨fun i => (Finset.sum_le_sum fun j _ => he i j).trans h,
    fun j => (Finset.sum_le_sum fun i _ => he i j).trans h⟩

/-- The full comparison matrices are uniformly bounded on both sides.
The diagonal and H may be fixed first. The bounds are independent of
the old cut and the dimension of the prolongation. -/
theorem uniform_V (o : Old Ω) (hH : 0 < H) (σ : ℕ → ℂ) :
    ∃ s C : ℝ, 0 < s ∧ 1 ≤ C ∧
      ∀ d t, Near o s d t → Near o s d (flip d t) →
        Both (fun i j => joint d t (V H σ i j)) C ∧
        Both (fun i j => joint d t (back H σ d i j)) C := by
  obtain ⟨a,A,ha,_,h⟩ := uniform_powers o zero_lt_one
  obtain ⟨b,B,hb,hB,g⟩ := bounded_series o _ (den_zero σ hH)
  let val (i j : Fin (H+1)) := max (weightSum A (V H σ i j))
    (B * weightSum A (candidate H σ i j))
  obtain ⟨K,hK⟩ := (Set.finite_range (fun p : Fin (H+1) × Fin (H+1) =>
    val p.1 p.2)).bddAbove
  have e (i j) : val i j ≤ K := hK (Set.mem_range_self (i,j))
  let D := ((H+1:ℕ):ℝ)*K
  refine ⟨min a b,max 1 D,lt_min ha hb,le_max_left _ _,?_⟩
  intro d t ht hv
  have f (u) (hu : Near o (min a b) d u) (i j) :
      evaluated u (V H σ i j) ≤ K ∧ evaluated u (back H σ d i j) ≤ K := by
    have p := h d u (hu.mono (min_le_left _ _))
    have q := g d u (hu.mono (min_le_right _ _))
    refine ⟨(eval_weight p _).trans ((le_max_left _ _).trans (e i j)),?_⟩
    rw [evaluated,back,scalar,Matrix.scalar_apply,Matrix.diagonal_mul,map_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul q (eval_weight p _) (norm_nonneg _) hB.le).trans
      ((le_max_right _ _).trans (e i j)))
  exact ⟨both_of_pointwise (fun i j => max_le (f t ht i j).1 (f _ hv i j).1) (le_max_right _ D),
    both_of_pointwise (fun i j => max_le (f t ht i j).2 (f _ hv i j).2) (le_max_right _ D)⟩

end Krylov
end TQ.Bands
end
