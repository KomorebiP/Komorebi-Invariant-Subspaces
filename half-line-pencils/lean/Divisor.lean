module
public import Placement
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

/- A canonical product for an admissible list. Zero entries are placeholders
for finite or empty lists. Nonzero repetitions encode multiplicity. -/
namespace Divisor

def term (a : ℂ) (i : ℕ) (z : ℂ) :=
  (1 + -(a*z)) * Complex.exp (-Complex.logTaylor (i+1) (-(a*z)))

def ell (a : ℂ) (i : ℕ) (z : ℂ) :=
  Complex.log (1 + -(a*z)) - Complex.logTaylor (i+1) (-(a*z))

def headProd (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := ∏ i ∈ Finset.range n, term (a i) i z
def factor (a : ℕ → ℂ) (z : ℂ) := limUnder atTop (fun n => headProd a n z)

def tailLog (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := ∑' i : ℕ, ell (a (n+i)) (n+i) z

variable {a : ℕ → ℂ} {z : ℂ}

theorem ell_bound (b : ℂ) (i : ℕ) (hz : ‖b*z‖ ≤ 1/2) :
    ‖ell b i z‖ ≤ (1/2:ℝ)^i := by
  have h : ‖-(b*z)‖ < 1 := by rw [norm_neg]; linarith
  refine (Complex.norm_log_sub_logTaylor_le i h).trans ?_
  rw [norm_neg]
  have h1 : 0 < 1-‖b*z‖ := by linarith
  apply le_trans (div_le_self (by positivity)
    (by simp : 1 ≤ (i:ℝ)+1))
  have hi : (1-‖b*z‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  calc
    _ ≤ (1/2:ℝ)^(i+1) * 2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
      hi (by positivity) (by positivity)
    _ = _ := by rw [pow_succ];ring

theorem exp_ell (b : ℂ) (i : ℕ) (hz : ‖b*z‖ ≤ 1/2) :
    term b i z = Complex.exp (ell b i z) := by
  have h : -(b*z) ∈ Placement.disk := by simpa [Placement.disk] using hz
  rw [ell,sub_eq_add_neg,Complex.exp_add,
    Complex.exp_log (Complex.slitPlane_ne_zero (Placement.slit h))]
  rfl

theorem dtaylor (i : ℕ) (b : ℂ) :
    Differentiable ℂ (fun z => Complex.logTaylor (i+1) (-(b*z))) := by
  intro z
  exact (Complex.hasDerivAt_logTaylor i _).differentiableAt.comp z
    (show DifferentiableAt ℂ (fun x : ℂ => -(b*x)) z by fun_prop)

theorem dterm (i : ℕ) (b : ℂ) : Differentiable ℂ (term b i) :=
  (show Differentiable ℂ (fun z : ℂ => 1 + -(b*z)) by fun_prop).mul (dtaylor i b).neg.cexp

theorem dhead (a : ℕ → ℂ) (n : ℕ) : Differentiable ℂ (headProd a n) :=
  Differentiable.fun_finsetProd (f := fun i => term (a i) i) (fun _ _ => dterm _ _)

def safe (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := ∀ i, ‖a (n+i)*z‖ ≤ 1/2

theorem log_bound {n : ℕ} (h : safe a n z) (i : ℕ) :
    ‖ell (a (n+i)) (n+i) z‖ ≤ (1/2:ℝ)^i :=
  (ell_bound _ _ (h i)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _))

theorem factorization {n : ℕ} (h : safe a n z) :
    factor a z = headProd a n z * Complex.exp (tailLog a n z) := by
  have hs : Summable (fun i => ell (a (n+i)) (n+i) z) :=
    Summable.of_norm_bounded summable_geometric_two (log_bound h)
  apply Tendsto.limUnder_eq
  apply (tendsto_add_atTop_iff_nat n).mp
  apply ((hs.hasSum.tendsto_sum_nat.cexp).const_mul (headProd a n z)).congr'
  refine Eventually.of_forall fun m => ?_
  dsimp only [headProd]
  rw [add_comm m,Finset.prod_range_add,Complex.exp_sum]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (exp_ell _ _ (h i)).symm)

theorem uniform (ha : Tendsto a atTop (𝓝 0)) (z : ℂ) :
    ∀ᶠ n in atTop, ∀ w ∈ ball z 1, safe a n w := by
  have lim := ha.norm.mul_const (‖z‖+1)
  rw [norm_zero,zero_mul] at lim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_ge_atTop N] with n hn w hw i
  rw [mem_ball,dist_eq_norm] at hw
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (by linarith [norm_le_norm_sub_add w z])
    (norm_nonneg _)).trans (hN _ (by omega : N ≤ n+i)).le

theorem tail_analytic {n : ℕ} (h : ∀ w ∈ ball z 1, safe a n w) :
    AnalyticAt ℂ (tailLog a n) z := by
  have diff (i : ℕ) : DifferentiableOn ℂ (ell (a (n+i)) (n+i)) (ball z 1) := by
    have sl (w : ℂ) (hw : w ∈ ball z 1) : 1 + -(a (n+i)*w) ∈ Complex.slitPlane :=
      Placement.slit (by simpa [Placement.disk] using h w hw i)
    exact ((show DifferentiableOn ℂ (fun w : ℂ => 1 + -(a (n+i)*w)) (ball z 1)
      by fun_prop).clog sl).sub (dtaylor _ _).differentiableOn
  exact (Complex.differentiableOn_tsum_of_summable_norm summable_geometric_two diff
    isOpen_ball (fun i w hw => log_bound (h w hw) i)).analyticAt (ball_mem_nhds _ one_pos)

theorem entire (ha : Tendsto a atTop (𝓝 0)) : Differentiable ℂ (factor a) := by
  intro z
  obtain ⟨n,h⟩ := (uniform ha z).exists
  apply AnalyticAt.differentiableAt
  apply (((dhead a n).analyticAt z).mul (tail_analytic h).cexp).congr
  filter_upwards [ball_mem_nhds z one_pos] with w hw using (factorization (h w hw)).symm

theorem normalized (a : ℕ → ℂ) : factor a 0 = 1 := by
  have h : safe a 0 0 := by intro i; simp
  rw [factorization h]
  simp [headProd,tailLog,ell,Complex.logTaylor_at_zero]

/-- Multiplicity in the first n entries. -/
def occurrences (a : ℕ → ℂ) (w : ℂ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if a i = w then 1 else 0

variable {w : ℂ}

theorem term_order (hw : w ≠ 0) (b : ℂ) (i : ℕ) :
    analyticOrderAt (term b i) w⁻¹ = ↑(if b = w then 1 else 0 : ℕ) := by
  let f := fun t : ℂ => 1 + -(b*t)
  let g := fun t : ℂ => Complex.exp (-Complex.logTaylor (i+1) (-(b*t)))
  have hf : AnalyticAt ℂ f w⁻¹ := (show Differentiable ℂ f by dsimp [f];fun_prop).analyticAt _
  have hg : AnalyticAt ℂ g w⁻¹ := ((dtaylor i b).neg.cexp).analyticAt _
  have gn : g w⁻¹ ≠ 0 := Complex.exp_ne_zero _
  change analyticOrderAt (f*g) w⁻¹ = _
  rw [analyticOrderAt_mul hf hg,analyticOrderAt_eq_zero.mpr (.inr gn),add_zero]
  by_cases h : b = w
  · subst b
    simp only [ite_true,Nat.cast_one]
    have der : HasDerivAt f (-w) w⁻¹ := by
      simpa [f] using (((hasDerivAt_id' w⁻¹).const_mul w).neg.const_add (1:ℂ))
    exact hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [f,hw]) (by rw [der.deriv];exact neg_ne_zero.mpr hw)
  · rw [ite_eq_right h,Nat.cast_zero]
    apply analyticOrderAt_eq_zero.mpr
    right
    change 1 + -(b*w⁻¹) ≠ 0
    rw [← sub_eq_add_neg,sub_ne_zero,← div_eq_mul_inv,ne_comm]
    exact fun e => h ((div_eq_iff hw).mp e |>.trans (one_mul w))

theorem head_order (hw : w ≠ 0) (a : ℕ → ℂ) (n : ℕ) :
    analyticOrderAt (headProd a n) w⁻¹ = ↑(occurrences a w n) := by
  induction n with
  | zero =>
    rw [show headProd a 0 = fun _ => 1 by funext; simp [headProd]]
    have h0 : occurrences a w 0 = 0 := by simp [occurrences]
    rw [h0,Nat.cast_zero]
    exact analyticOrderAt_eq_zero.mpr (.inr one_ne_zero)
  | succ n ih =>
    have e : headProd a (n+1) = headProd a n * term (a n) n := by
      funext
      simp only [headProd,Pi.mul_apply,Finset.prod_range_succ]
    rw [e,analyticOrderAt_mul ((dhead a n).analyticAt _) ((dterm n _).analyticAt _),
      ih,term_order hw]
    simp only [occurrences,Finset.sum_range_succ,Nat.cast_add]

theorem order (ha : Tendsto a atTop (𝓝 0)) (hw : w ≠ 0) :
    ∀ᶠ n in atTop, analyticOrderAt (factor a) w⁻¹ = ↑(occurrences a w n) := by
  filter_upwards [uniform ha w⁻¹] with n hn
  have he : factor a =ᶠ[𝓝 w⁻¹] headProd a n * (Complex.exp ∘ tailLog a n) := by
    filter_upwards [ball_mem_nhds w⁻¹ one_pos] with t ht using factorization (hn t ht)
  rw [analyticOrderAt_congr he,analyticOrderAt_mul ((dhead a n).analyticAt _)
    (tail_analytic hn).cexp,head_order hw,
    analyticOrderAt_eq_zero.mpr (.inr (show (Complex.exp ∘ tailLog a n) w⁻¹ ≠ 0 from
      Complex.exp_ne_zero _)),add_zero]

/-- A multiplicity function for a locally finite nonzero spectrum. -/
def Admissible (μ : ℂ → ℕ) :=
  μ 0 = 0 ∧ ∀ ε : ℝ, 0 < ε → {w : ℂ | μ w ≠ 0 ∧ ε ≤ ‖w‖}.Finite

def copies (μ : ℂ → ℕ) : Set (ℂ × ℕ) := {p | p.2 < μ p.1}

variable {μ : ℂ → ℕ}

theorem copy_bound (hm : Admissible μ) (ε : ℝ) (he : 0 < ε) :
    {p : ℂ × ℕ | p ∈ copies μ ∧ ε ≤ ‖p.1‖}.Finite := by
  apply Set.Finite.subset ((hm.2 ε he).biUnion
    (t := fun w => (fun k : ℕ => (w,k)) '' Set.Iio (μ w))
    (fun w _ => (Set.finite_Iio _).image _))
  rintro ⟨w,k⟩ ⟨hk,hw⟩
  change k < μ w at hk
  exact Set.mem_iUnion₂.mpr ⟨w,⟨(Nat.zero_le k).trans_lt hk |>.ne',hw⟩,k,hk,rfl⟩

theorem countable (hm : Admissible μ) : (copies μ).Countable := by
  apply Set.Countable.mono _ (Set.countable_iUnion (fun i : ℕ =>
    (copy_bound hm (1/((i:ℝ)+1)) (by positivity)).countable))
  intro p hp
  have ne : p.1 ≠ 0 := by
    intro h
    change p.2 < μ p.1 at hp
    rw [h,hm.1] at hp
    exact (Nat.not_lt_zero _ hp)
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr ne)
  exact Set.mem_iUnion.mpr ⟨i,hp,hi.le⟩

theorem enumerate (hm : Admissible μ) :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 0) ∧
      ∀ w : ℂ, w ≠ 0 → ∀ᶠ n in atTop, occurrences a w n = μ w := by
  classical
  let _ : Countable (copies μ) := (countable hm).to_subtype
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat (copies μ)
  let seq := fun i : ℕ => if h : ∃ p, code p = i then h.choose.val.1 else (0:ℂ)
  have recover (p : copies μ) : seq (code p) = p.val.1 := by
    dsimp only [seq]
    have h : ∃ q, code q = code p := ⟨p,rfl⟩
    rw [dite_eq_left h,hcode h.choose_spec]
  have read (i : ℕ) (hi : seq i ≠ 0) : ∃ p, code p = i := by
    by_contra h
    exact hi (dite_eq_right h)
  refine ⟨seq,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    have finite : {p : copies μ | ε ≤ ‖p.val.1‖}.Finite :=
      ((copy_bound hm ε he).preimage (f := Subtype.val) Set.injOn_subtype_val).subset
        (fun p hp => ⟨p.property,hp⟩)
    obtain ⟨N,hN⟩ := (finite.image code).bddAbove
    filter_upwards [eventually_gt_atTop N] with i hi
    rw [dist_zero_right]
    by_contra! hn
    obtain ⟨p,rfl⟩ := read i (norm_pos_iff.mp (he.trans_le hn))
    rw [recover] at hn
    exact hi.not_ge (hN ⟨p,hn,rfl⟩)
  · intro w hw
    let tag : Fin (μ w) → copies μ := fun k => ⟨(w,k.val),k.isLt⟩
    obtain ⟨N,hN⟩ := (Set.finite_range (fun k => code (tag k))).bddAbove
    filter_upwards [eventually_gt_atTop N] with n hn
    rw [occurrences,← Finset.card_filter]
    symm
    conv_lhs => rw [← Fintype.card_fin (μ w),← Finset.card_univ]
    apply Finset.card_bij (fun k _ => code (tag k))
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt
        (hN (Set.mem_range_self k)) hn),(recover (tag k))⟩
    · intro k _ l _ h
      exact Fin.ext (congrArg (fun p : copies μ => p.val.2) (hcode h))
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      obtain ⟨p,rfl⟩ := read i (h ▸ hw)
      rw [recover] at h
      have hk : p.val.2 < μ w := by rw [← h];exact p.property
      refine ⟨⟨p.val.2,hk⟩,Finset.mem_univ _,congrArg code ?_⟩
      exact Subtype.ext (Prod.ext h.symm rfl)

/-- Every admissible multiset, including the empty one, has a
normalized entire zero factor with exactly the requested orders. -/
theorem realize (hm : Admissible μ) :
    ∃ Ω : ℂ → ℂ, Differentiable ℂ Ω ∧ Ω 0 = 1 ∧ ∀ w : ℂ, w ≠ 0 →
      analyticOrderAt Ω w⁻¹ = ↑(μ w) ∧ (Ω w⁻¹ = 0 ↔ μ w ≠ 0) := by
  obtain ⟨a,ha,lim⟩ := enumerate hm
  refine ⟨factor a,entire ha,normalized a,fun w hw => ?_⟩
  obtain ⟨n,hn,he⟩ := ((order ha hw).and (lim w hw)).exists
  rw [he] at hn
  refine ⟨hn,?_⟩
  have eq : analyticOrderAt (factor a) w⁻¹ = 0 ↔ factor a w⁻¹ ≠ 0 := by
    rw [analyticOrderAt_eq_zero]
    simp only [((entire ha).analyticAt _),not_true_eq_false,false_or]
  rw [hn,Nat.cast_eq_zero] at eq
  simpa only [not_not] using eq.symm.not

end Divisor
end TQ
end
