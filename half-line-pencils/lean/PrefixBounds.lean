module
public import DiskFactors
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands.Krylov
open TQ.Jet
set_option maxHeartbeats 600000
variable {L n : ℕ} {δ τ : ℝ}


theorem copy_norm (hd : 0 < δ) (hn : 2 ≤ n) (L : ℕ)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖(copyPoly δ n L).eval z - 1‖ ≤
      (4/(n:ℝ)) * ∑ k ∈ Finset.range L, (r/(3*δ/4))^k := by
  rw [copyPoly,eval_add,eval_one,add_sub_cancel_left,trunc,eval_finsetSum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow,div_pow]
  exact (mul_le_mul (root_coeff hd hn k) (pow_le_pow_left₀ (norm_nonneg _) hz k)
     (by positivity) (by positivity)).trans_eq (by ring)

theorem copy_small (hd : 0 < δ) (hn : 2 ≤ n) (L : ℕ) {z : ℂ} (hz : ‖z‖ ≤ δ/2) :
    ‖(copyPoly δ n L).eval z - 1‖ ≤ 12/(n:ℝ) := by
  refine (copy_norm hd hn L hz).trans ?_
  rw [show δ/2/(3*δ/4) = 2/3 by field_simp;ring]
  have s := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (s.sum_le_tsum (Finset.range L)
    (by intros;positivity)) (by positivity : 0 ≤ 4/(n:ℝ))).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)]
  ring

theorem many_copies (hd : 0 < δ) (ht : 0 < τ) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, 24 ≤ n ∧
      ∃ f : ℕ → ℂ, factors f L = copyPoly δ n L ∧ ∀ i < L, δ * ‖f i‖ ≤ τ := by
  let s := ∑ k ∈ Finset.range L, (δ/τ/(3*δ/4))^k
  filter_upwards [eventually_ge_atTop 24,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (4*s))] with n hn h
  refine ⟨hn,factor_disk hd ht _ (copy_degree _ _ _) (copy_zero _ _ _) ?_⟩
  intro z hz he
  have b := copy_norm hd (show 2 ≤ n by omega) L hz
  have h1 : (4/(n:ℝ))*s < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
    exact h
  rw [he,zero_sub,norm_neg,norm_one] at b
  exact (not_lt_of_ge b) h1

/-- A two-sided estimate, recorded on the logarithmic scale so that
concatenating blocks just adds the two bounds. -/
structure Guard (z : ℂ) (v : ℝ) : Prop where
  nz : z ≠ 0
  hi : ‖z‖ ≤ Real.exp v
  lo : ‖z⁻¹‖ ≤ Real.exp v

namespace Guard
variable {x y : ℂ} {a b : ℝ}

theorem one : Guard 1 0 := ⟨one_ne_zero,by simp,by simp⟩

theorem enlarge (g : Guard x a) (hab : a ≤ b) : Guard x b :=
  ⟨g.nz,g.hi.trans (Real.exp_le_exp.mpr hab),g.lo.trans (Real.exp_le_exp.mpr hab)⟩

theorem mul (g : Guard x a) (h : Guard y b) : Guard (x*y) (a+b) := by
  refine ⟨mul_ne_zero g.nz h.nz,?_,?_⟩
  · rw [norm_mul,Real.exp_add]
    exact mul_le_mul g.hi h.hi (norm_nonneg _) (Real.exp_pos _).le
  · rw [mul_inv,norm_mul,Real.exp_add]
    exact mul_le_mul g.lo h.lo (norm_nonneg _) (Real.exp_pos _).le

theorem pow (g : Guard x a) (k : ℕ) : Guard (x^k) (k*a) := by
  induction k with
  | zero => simpa using one
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul g

theorem near (hx : ‖x-1‖ ≤ a) (ha : a ≤ 1/2) : Guard x (2*a) := by
  have hu : ‖x‖ - 1 ≤ a := by simpa using (norm_sub_norm_le x 1).trans hx
  have hl : 1 - ‖x‖ ≤ a := by
    have u := norm_sub_norm_le (1:ℂ) x
    rw [norm_one,norm_sub_rev] at u
    exact u.trans hx
  have pos : 0 < ‖x‖ := by linarith
  have hn := (norm_nonneg _).trans hx
  refine ⟨norm_pos_iff.mp pos,le_trans (by linarith) (Real.add_one_le_exp _),?_⟩
  rw [norm_inv,inv_le_iff_one_le_mul₀ pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*a)) pos.le)
  nlinarith [mul_nonneg hn (show 0 ≤ ‖x‖-1/2 by linarith)]
end Guard

theorem complete_copy (hd : 0 < δ) (hn : 24 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ δ/2) :
    Guard ((copyPoly δ n L).eval z) (24/n) := by
  have h24 : (24:ℝ) ≤ n := by exact_mod_cast hn
  have h12 : 12/(n:ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (Guard.near (copy_small hd (by omega) L hz) h12).enlarge (le_of_eq (by ring))

theorem partial_copy (hl : 0 < L) (small : τ ≤ 1/(L:ℝ))
    {f : ℕ → ℂ} (hf : ∀ i < L, δ * ‖f i‖ ≤ τ)
    {z : ℂ} (hz : ‖z‖ ≤ δ/2) (i : ℕ) (hi : i ≤ L) :
    Guard ((factors f i).eval z) (i*(1/(L:ℝ))) := by
  induction i with
  | zero => simpa [factors] using Guard.one
  | succ i ih =>
    have he : ‖(1-f i*z) - 1‖ ≤ 1/(L:ℝ)/2 := by
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
      refine (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans ?_
      linarith [(hf i hi).trans small]
    have b : 1/(L:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hl)
    have u := (Guard.near he (by linarith)).enlarge (show 2*(1/(L:ℝ)/2) ≤ 1/(L:ℝ) by linarith)
    rw [fsucc,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X,Nat.cast_succ,add_mul,one_mul]
    exact (ih (by omega)).mul u

def repeatList (L : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun j => f (j % L)

theorem repeat_segment (L : ℕ) (f : ℕ → ℂ) (j i : ℕ) (hi : i ≤ L) :
    factors (repeatList L f) (j*L+i) =
      factors (repeatList L f) (j*L) * factors f i := by
  induction i with
  | zero => simp [factors]
  | succ i ih =>
    rw [← Nat.add_assoc,fsucc,ih (by omega),fsucc f,mul_assoc]
    have e : (j*L+i)%L = i := by
      rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    simp only [repeatList,e]

theorem repeat_full (L : ℕ) (f : ℕ → ℂ) (j : ℕ) :
    factors (repeatList L f) (j*L) = (factors f L)^j := by
  induction j with
  | zero => simp [factors]
  | succ j ih => rw [Nat.succ_mul,repeat_segment _ _ _ _ le_rfl,ih,pow_succ]

theorem repeat_guard (hd : 0 < δ) (hn : 24 ≤ n) (hl : 0 < L) (hm : τ ≤ 1/(L:ℝ))
    {f : ℕ → ℂ} (eq : factors f L = copyPoly δ n L) (hf : ∀ i < L, δ * ‖f i‖ ≤ τ)
    {z : ℂ} (hz : ‖z‖ ≤ δ/2) (k : ℕ) (hk : k ≤ n*L) :
    Guard ((factors (repeatList L f) k).eval z) 25 := by
  obtain ⟨j,i,hj,hi,rfl⟩ : ∃ j i, j ≤ n ∧ i < L ∧ k = j*L+i := by
    refine ⟨k/L,k%L,?_,Nat.mod_lt _ hl,by rw [Nat.mul_comm,Nat.div_add_mod]⟩
    exact (Nat.div_le_div_right hk).trans (by rw [Nat.mul_div_cancel _ hl])
  rw [repeat_segment _ _ _ _ hi.le,repeat_full,eq,eval_mul,eval_pow]
  refine (((complete_copy hd hn hz).pow j).mul
    (partial_copy hl hm hf hz i hi.le)).enlarge ?_
  have h1 : (j:ℝ)*(24/n) ≤ (n:ℝ)*(24/n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  have h2 : (i:ℝ)*(1/L) ≤ (L:ℝ)*(1/L) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at h1
  rw [mul_div_cancel₀ _ (by positivity)] at h2
  linarith

def ends (δ : ℝ) (n L : ℕ) (f : ℕ → ℂ) :=
  cons (-(δ:ℂ)⁻¹) (fun i => if i = n*L then (δ:ℂ)⁻¹ else repeatList L f i)

theorem ends_prefix (δ : ℝ) (n L : ℕ) (f : ℕ → ℂ) (k : ℕ) (hk : k ≤ n*L) :
    factors (ends δ n L f) (k+1) =
      (1-C (-(δ:ℂ)⁻¹)*X) * factors (repeatList L f) k := by
  rw [ends,cons_prod]
  congr 1
  unfold factors
  exact Finset.prod_congr rfl fun i hi => by
    simp only [ite_eq_right (show i ≠ n*L from (lt_of_lt_of_le (Finset.mem_range.mp hi) hk).ne)]

theorem last (δ : ℝ) (n L : ℕ) (f : ℕ → ℂ) :
    ends δ n L f (n*L+1) = (δ:ℂ)⁻¹ := by simp [ends]

theorem ends_full (δ : ℝ) (n L : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    (factors (ends δ n L f) (n*L+1+1)).eval z =
      edge δ z * ((factors f L).eval z)^n := by
  rw [fsucc,last,ends_prefix _ _ _ _ _ le_rfl,repeat_full]
  simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X,eval_pow,edge,div_eq_mul_inv]
  ring

theorem outside {z a : ℂ} (hd : 0 < δ) (hz : ‖z‖ ≤ δ/2)
    (ha : ‖a‖ = δ⁻¹) : Guard (1-a*z) 1 := by
  have h : ‖1-a*z-1‖ ≤ 1/2 := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,ha,inv_mul_eq_div,div_le_iff₀ hd]
    linarith
  exact (Guard.near h le_rfl).enlarge (by norm_num)

theorem guards (hd : 0 < δ) (hn : 24 ≤ n) (hl : 0 < L) (hm : τ ≤ 1/(L:ℝ))
    {f : ℕ → ℂ} (eq : factors f L = copyPoly δ n L) (hf : ∀ i < L, δ * ‖f i‖ ≤ τ)
    {z : ℂ} (hz : ‖z‖ ≤ δ/2) (k : ℕ) (hk : k ≤ n*L+1+1) :
    Guard ((factors (ends δ n L f) k).eval z) 27 := by
  have left (i : ℕ) (hi : i ≤ n*L) :
      Guard ((factors (ends δ n L f) (i+1)).eval z) 26 := by
    rw [ends_prefix _ _ _ _ _ hi,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    have h := outside (a := -(δ:ℂ)⁻¹) hd hz (by
      rw [norm_neg,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd])
    exact (h.mul (repeat_guard hd hn hl hm eq hf hz i hi)).enlarge (by norm_num)
  rcases k with _ | i
  · simpa [factors] using Guard.one.enlarge (by norm_num : (0:ℝ) ≤ 27)
  by_cases h : i ≤ n*L
  · exact (left i h).enlarge (by norm_num)
  rw [show i = n*L+1 by omega,fsucc,last,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  have hh := outside (a := (δ:ℂ)⁻¹) hd hz (by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd])
  exact ((left _ le_rfl).mul hh).enlarge (by norm_num)

/-- Quantitative diagonal choice with an absolute constant fixed
before L. Entries are in the normalized variable of Krylov.coupling. -/
structure Diagonal (δ τ : ℝ) (L H : ℕ) (σ : ℕ → ℂ) : Prop where
  length : 3*L+3 ≤ H+1
  first : σ 0 = -(δ:ℂ)⁻¹
  last : σ H = (δ:ℂ)⁻¹
  interior : ∀ i, 0 < i → i < H → δ * ‖σ i‖ ≤ τ
  cancel : flat σ (H+1) L
  bound : Control σ (H+1) (δ/2) (Real.exp 27)

theorem choose_diagonal (hd : 0 < δ) (ht : 0 < τ) (hL : 3 ≤ L)
    (hm : τ ≤ 1/(L:ℝ)) : ∃ H σ, Diagonal δ τ L H σ := by
  obtain ⟨n,hn,f,eq,hf⟩ := (many_copies hd ht L).exists
  have hl : 0 < L := by omega
  refine ⟨n*L+1,ends δ n L f,?_,cons_zero _ _,last _ _ _ _,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right L hn
    omega
  · rintro (_|i) hi hi'
    · omega
    rw [ends,cons_succ,ite_eq_right (by omega),repeatList]
    exact hf _ (Nat.mod_lt _ hl)
  · exact copy_flat hd (by omega : 0 < n) (L := L) _ (fun z => by rw [ends_full,eq])
  · have h (k) (hk : k ≤ n*L+1+1) (z) (hz : z ∈ closedBall (0:ℂ) (δ/2)) :=
      guards hd hn hl hm eq hf (by simpa [mem_closedBall] using hz : ‖z‖ ≤ δ/2) k hk
    exact ⟨by positivity,fun k hk z hz => (h k hk z hz).nz,
      fun k hk z hz => (h k hk z (sphere_subset_closedBall hz)).hi,
      fun k hk z hz => (h k hk z (sphere_subset_closedBall hz)).lo⟩

end TQ.Bands.Krylov
end
