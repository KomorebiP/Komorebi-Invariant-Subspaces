module
public import Scalar
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Shift
/-- The first model of Section 4. This development uses the shift only
as a model on bounded sequences. Its invariant coordinate tails are not
the cyclicity conclusion for the assembled operator. -/

def root (m : ℕ → ℂ) (n : ℕ) :=
  Real.sqrt (‖m n‖ ^ (n:ℝ)⁻¹)

theorem root_eq (m : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    (root m n)^n * (root m n)^n = ‖m n‖ := by
  rw [← mul_pow,root,Real.mul_self_sqrt (by positivity),Real.rpow_inv_natCast_pow
    (norm_nonneg _) hn.ne']

theorem decay {m : ℕ → ℂ} (h : ∀ z : ℂ, Summable (fun k => z^(k+1)*m k)) :
    Tendsto (root m) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let z : ℂ := ((ε^2:ℝ):ℂ)⁻¹
  have hz : ‖z‖ = (ε^2)⁻¹ := by
    simp only [z,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ε^2)]
  have hz' : 0 < ‖z‖ := by rw [hz];positivity
  have slim := (h z).tendsto_atTop_zero.norm
  rw [norm_zero] at slim
  filter_upwards [slim.eventually_lt_const hz',eventually_gt_atTop 0] with n hh hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ root m n from Real.sqrt_nonneg _)]
  rw [norm_mul,norm_pow,pow_succ',mul_assoc,mul_lt_iff_lt_one_right hz',
    hz,inv_pow,inv_mul_lt_one₀ (by positivity),sq ε,mul_pow] at hh
  by_contra! hge
  have le := pow_le_pow_left₀ he.le hge n
  exact hh.not_ge ((mul_self_le_mul_self (by positivity) le).trans_eq (root_eq m hn))

def envelope (m : ℕ → ℂ) (n : ℕ) :=
  max (1/((n:ℝ)+1)) (sSup (root m '' Set.Ici n))

def weights (m : ℕ → ℂ) (n : ℕ) :=
  envelope m n * Real.exp (4 / ((n:ℝ)+1))

theorem positive (m : ℕ → ℂ) (n) : 0 < envelope m n :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem dominates {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) (n : ℕ) :
    root m n ≤ envelope m n :=
  (le_csSup (h.bddAbove_range.mono (Set.image_subset_range _ _)) ⟨n,Set.mem_Ici.mpr le_rfl,rfl⟩).trans
    (le_max_right _ _)

theorem decreasing {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) :
    Antitone (envelope m) := by
  intro i j hij
  unfold envelope
  apply max_le_max
  · gcongr
  · exact csSup_le_csSup (h.bddAbove_range.mono (Set.image_subset_range _ _))
      ((Set.nonempty_Ici).image _) (Set.image_mono (Set.Ici_subset_Ici.mpr hij))

theorem envelope_limit {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) :
    Tendsto (envelope m) atTop (𝓝 0) := by
  have h' : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const (half_pos he))
  filter_upwards [eventually_ge_atTop N,h'.eventually_lt_const he] with n hn hne
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (positive m n)]
  exact max_lt hne (lt_of_le_of_lt (csSup_le (Set.nonempty_Ici.image _)
    (by rintro _ ⟨k,hk,rfl⟩; exact (hN k (le_trans hn hk)).le)) (half_lt_self he))

theorem weights_limit {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) :
    Tendsto (weights m) atTop (𝓝 0) := by
  have h' : Tendsto (fun n : ℕ => 4 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  simpa [show weights m = fun n => envelope m n * Real.exp (4 / ((n:ℝ)+1)) from rfl] using (envelope_limit h).mul h'.rexp

theorem weight_ge (m : ℕ → ℂ) (n) : envelope m n ≤ weights m n :=
  le_mul_of_one_le_right (positive m n).le (Real.one_le_exp_iff.mpr (by positivity))

theorem wpos (m : ℕ → ℂ) (n) : 0 < weights m n := (positive m n).trans_le (weight_ge _ _)

def product (w : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, w i

def row (m : ℕ → ℂ) (k : ℕ) := m k / (product (weights m) k:ℂ)

theorem ppos (m : ℕ → ℂ) (n : ℕ) : 0 < product (weights m) n :=
  Finset.prod_pos (fun i _ => wpos m i)

theorem small_row {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) {n : ℕ} (hn : 0 < n) :
    ‖row m n‖ ≤ (root m n)^n := by
  have hr : 0 ≤ root m n := Real.sqrt_nonneg _
  have b : (root m n)^n ≤ product (weights m) n := by
    simpa [product] using Finset.prod_le_prod₀ (s := Finset.range n)
      (f := fun _ => root m n) (g := weights m) (fun _ _ => hr)
      (fun i hi => (dominates h n).trans
        ((decreasing h (Finset.mem_range.mp hi).le).trans (weight_ge m i)))
  rw [row,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ppos _ _),
    div_le_iff₀ (ppos _ _),← root_eq m hn]
  exact mul_le_mul_of_nonneg_left b (pow_nonneg hr _)

theorem summable_row {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) :
    Summable (fun n => ‖row m n‖) := by
  apply Summable.of_norm_bounded_eventually summable_geometric_two
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0,h.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)]
    with n hn he
  rw [norm_norm]
  exact (small_row h hn).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) he.le n)

abbrev Space := BoundedContinuousFunction ℕ ℂ

def embed (f : ℕ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) : Space :=
  BoundedContinuousFunction.mkOfBound ⟨f,continuous_of_discreteTopology⟩ (C+C)
    (fun i j => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (h i) (h j)))

def move (w : ℕ → ℝ) (x : Space) : ℕ → ℂ
  | 0 => 0
  | n+1 => (w n:ℂ) * x n

def IsShift (w : ℕ → ℝ) (T : Op Space) := ∀ x i, T x i = move w x i

theorem build {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (lim : Tendsto w atTop (𝓝 0)) :
    ∃ T : Op Space, IsShift w T := by
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  have hc (n) : w n ≤ C := hC (Set.mem_range_self n)
  have hc0 := (hw 0).trans_le (hc 0)
  have bd (x : Space) (n : ℕ) : ‖move w x n‖ ≤ C * ‖x‖ := by
    cases n with
    | zero => rw [move,norm_zero];positivity
    | succ i =>
      rw [move,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw i)]
      exact mul_le_mul (hc i) (x.norm_coe_le_norm i) (norm_nonneg _) hc0.le
  let A : Space →ₗ[ℂ] Space :=
    { toFun := fun x => embed _ _ (bd x)
      map_add' := by
        intro x y
        ext i
        change move w (x+y) i = move w x i + move w y i
        cases i <;> simp [move,mul_add]
      map_smul' := by
        intro a x
        ext i
        change move w (a • x) i = a * move w x i
        cases i <;> simp [move,mul_left_comm] }
  exact ⟨A.mkContinuous C (fun x => (BoundedContinuousFunction.norm_le
    (mul_nonneg hc0.le (norm_nonneg _))).mpr (bd x)),fun _ _ => rfl⟩

variable {w : ℕ → ℝ} {T : Op Space}

theorem injective (h : IsShift w T) (hw : ∀ i, 0 < w i) : Function.Injective T := by
  intro x y eq
  ext i
  have he := congrArg (fun u : Space => u (i+1)) eq
  rw [h,h,move,move] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne') he

theorem tail (h : IsShift w T) (x : Space) (k i : ℕ) (hi : i < k) :
    ((T^k) x) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ']
    change T ((T^k) x) i = _
    rw [h]
    cases i with
    | zero => rfl
    | succ i => rw [move,ih i (by omega),mul_zero]

theorem quasi (h : IsShift w T) (hw : ∀ n, 0 < w n) (lim : Tendsto w atTop (𝓝 0)) :
    spectralRadius ℂ T = 0 := by
  apply small_powers
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const (half_pos he))
  have bd (j : ℕ) : ‖T^(N+j)‖ ≤ ‖T^N‖ * (ε/2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ']
      apply opNorm_le_bound _ (by positivity)
      intro x
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro i
      change ‖T ((T^(N+j)) x) i‖ ≤ _
      rw [h]
      cases i with
      | zero => rw [move,norm_zero];positivity
      | succ i =>
        rw [move]
        by_cases hlt : i < N
        · rw [tail h x _ i (by omega),mul_zero,norm_zero];positivity
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw i)]
        calc
          _ ≤ ε/2 * (‖T^N‖ * (ε/2)^j * ‖x‖) :=
            mul_le_mul (hN _ (le_of_not_gt hlt)).le
              ((((T^(N+j)) x).norm_coe_le_norm i).trans
                (((T^(N+j)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))))
              (norm_nonneg _) (by positivity)
          _ = _ := by rw [pow_succ];ring
  have cv := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).const_mul ‖T^N‖
  rw [mul_zero] at cv
  obtain ⟨j,hj,hb⟩ := ((eventually_gt_atTop 0).and
    (cv.eventually_lt_const (pow_pos he N))).exists
  refine ⟨N+j,by omega,(bd j).trans ?_⟩
  rw [pow_add]
  calc
    _ = ‖T^N‖ * (1/2:ℝ)^j * ε^j := by rw [show ε/2 = 1/2*ε by ring,mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb.le (by positivity)

def first : Space :=
  embed (fun n => if n = 0 then 1 else 0) 1 (fun n => by split <;> simp)

theorem orbit (h : IsShift w T) (k i : ℕ) :
    ((T^k) first) i = if i = k then (product w k:ℂ) else 0 := by
  induction k generalizing i with
  | zero =>
    change (if i = 0 then (1:ℂ) else 0) = _
    simp [product]
  | succ k ih =>
    rw [pow_succ']
    change T ((T^k) first) i = _
    rw [h]
    cases i with
    | zero => simp [move]
    | succ i =>
      rw [move,ih]
      by_cases hik : i = k <;> simp [hik,product,Finset.prod_range_succ,mul_comm]

theorem functional {m : ℕ → ℂ} (h : IsShift (weights m) T)
    (hd : Tendsto (root m) atTop (𝓝 0)) :
    ∃ φ : Space →L[ℂ] ℂ, ∀ k, φ ((T^k) first) = m k := by
  let ev : ℕ → Space →L[ℂ] ℂ := fun i => BoundedContinuousFunction.evalCLM ℂ i
  have bd (i) : ‖ev i‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact x.norm_coe_le_norm i)
  have sum : Summable (fun i => row m i • ev i) :=
    Summable.of_norm_bounded (summable_row hd) (fun i => by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (bd _))
  refine ⟨∑' i, row m i • ev i,fun k => ?_⟩
  have hs := (ContinuousLinearMap.apply ℂ ℂ ((T^k) first)).hasSum sum.hasSum
  change HasSum (fun i => row m i * (((T^k) first) i)) _ at hs
  refine hs.unique ?_
  have hp : (product (weights m) k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ppos _ _).ne'
  have hs' := hasSum_ite_eq k (m k)
  apply hs'.congr_fun
  intro i
  rw [orbit h]
  by_cases hik : i = k
  · subst i; simp [row,hp]
  · simp [hik]

theorem realize {G : ℂ → ℂ} (hg : Differentiable ℂ G) (h0 : G 0 = 1) :
    ∃ (A : Op Space) (φ : Space →L[ℂ] ℂ),
      Function.Injective A ∧ spectralRadius ℂ A = 0 ∧ det A first φ = G ∧
      ∀ k, φ ((A^k) first) = Jet.coeffAt (fun z => 1-G z) (k+1) := by
  let m := fun k => Jet.coeffAt (fun z => 1-G z) (k+1)
  have he (z) : HasSum (fun k => z^(k+1) * m k) (1-G z) :=
    Jet.expansion (differentiable_const (1:ℂ) |>.sub hg) (by simp [h0]) z
  have hd := decay (fun z => (he z).summable)
  obtain ⟨A,hA⟩ := build (wpos m) (weights_limit hd)
  obtain ⟨φ,hm⟩ := functional hA hd
  have hq := quasi hA (wpos m) (weights_limit hd)
  refine ⟨A,φ,injective hA (wpos m),hq,?_,hm⟩
  funext z
  have hs := Transform.expansion A first φ hq z
  simp_rw [hm] at hs
  rw [det,hs.unique (he z),sub_sub_cancel]
end Shift
end TQ
end
