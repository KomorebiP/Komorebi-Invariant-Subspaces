module
public import CutEstimates
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Shift MatchSpace Orbit
variable {l : ℕ → ℝ} {p : ℕ} {q ρ : ℝ}

/-- A late segment contains at least floor(k/p) block crossings. -/
theorem late_gain (hl : ∀ i, 0 < l i) (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1)
    (s : ℕ) (small : ∀ i ≥ s/p, l i ≤ q^p) (k : ℕ) :
    q^p * mass l p 0 (s+k) ≤ mass l p 0 s * q^k := by
  let r := steps s p k
  have hr : k/p ≤ r := by rcases step_cases s k hp with h|h <;> unfold r <;> omega
  have he : k ≤ p + p*r := by
    have hv := Nat.mod_lt k hp
    have ht := Nat.mod_add_div k p
    have := Nat.mul_le_mul_left p hr
    omega
  have ha : Orbit.segment l (s/p) r ≤ (q^p)^r := by
    suffices h : ∀ b : ℕ, Orbit.segment l (s/p) b ≤ (q^p)^b from h r
    intro b
    induction b with
    | zero => simp [Orbit.segment]
    | succ b ih =>
      rw [seg_succ,pow_succ]
      exact mul_le_mul ih (small _ (Nat.le_add_right _ _)) (hl _).le (by positivity)
  rw [mass_add,zero_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pre_pos hl p 0 s).le
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ q^p)).trans
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one hq.le hq' he

namespace Cut
variable (c : Cut) {d : ℕ} {f : ℂ → ℂ} {B : ℝ}

theorem tail_norm (hρ : 0 < ρ) (j : ℕ) :
    ‖(c.basis hρ).r (c.m+j)‖ ≤ ‖c.ell‖ / ρ^(j+1) := by
  change ‖c.dualRow ρ (c.factor ρ) (c.m+j)‖ ≤ _
  rw [dualRow,ite_eq_right (by omega),norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (c.scale_pos hρ (c.factor_pos hρ) _),c.tail_scale hρ _ (by omega),
    Nat.add_sub_cancel_left,inv_div]
  exact mul_le_of_le_one_right (by positivity) (atRow_norm _)

theorem ell_bound :
    ‖c.ell‖ ≤ c.U.cap / c.massAt (c.m-1) := by
  rw [ell,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (c.mass_pos _),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (extract_norm _ _) (c.mass_pos _).le

theorem row_error (hp : 0 < p) (hl : ∀ i, 0 < l i) (hm : c.massAt = mass l p 0)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) (small : ∀ i ≥ c.m/p, l i ≤ (ρ/2)^p)
    (hB : 0 ≤ B) (bd : ∀ n, ‖coeffAt f (n+1)‖ ≤ B * mass l p 0 n)
    (j : ℕ) :
    ‖coeffAt f (c.m+j+1) • (c.basis hρ).r (c.m+j)‖ ≤
      (B * c.U.cap / (ρ * (ρ/2)^p) * gamma l p (c.m-1)) * (1/2:ℝ)^j := by
  have hg := late_gain hl hp (by positivity : 0 < ρ/2) (by linarith) c.m small j
  have ht := (le_div_iff₀' (by positivity : 0 < (ρ/2)^p)).mpr hg
  have he := c.ell_bound
  rw [hm] at he
  have hm' := pre_pos hl p 0 (c.m-1)
  have hv := pre_pos hl p 0 c.m
  rw [norm_smul]
  refine (mul_le_mul ((bd _).trans (mul_le_mul_of_nonneg_left ht hB))
    ((c.tail_norm hρ j).trans (div_le_div_of_nonneg_right he (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [gamma,Nat.sub_add_cancel c.pos,pow_succ,show (ρ/2)^j = ρ^j * (1/2:ℝ)^j by
    rw [← mul_pow];congr 1;ring]
  field_simp

theorem chi_change (hp : 0 < p) (hl : ∀ i, 0 < l i) (hm : c.massAt = mass l p 0)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) (small : ∀ i ≥ c.m/p, l i ≤ (ρ/2)^p)
    (hB : 0 ≤ B) (bd : ∀ n, ‖coeffAt f (n+1)‖ ≤ B * mass l p 0 n)
    (hd : c.m ≤ d) :
    ‖chi (c.basis hρ) f d - chi (c.basis hρ) f c.m‖ ≤
      B * c.U.cap / (ρ * (ρ/2)^p) * gamma l p (c.m-1) * 2 := by
  have h : 0 < gamma l p (c.m-1) :=
    div_pos (pre_pos hl _ _ _) (pre_pos hl _ _ _)
  have hc := c.U.pos
  unfold chi Frame.fit
  rw [← Finset.sum_Ico_eq_sub _ hd,Finset.sum_Ico_eq_sum_range]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun j _ => c.row_error hp hl hm hρ hr small hB bd j).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

theorem old_row (hρ : 0 < ρ) (f : ℂ → ℂ) (ψ : Functional)
    (hs : OnHead c.m ψ) (h : ∀ i < c.m, ψ ((c.basis hρ).x i) = coeffAt f (i+1)) :
    chi (c.basis hρ) f c.m = ψ := by
  refine Eq.trans ?_ (c.represent hρ (c.factor_pos hρ) le_rfl ψ hs).symm
  unfold chi Frame.fit
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℂ => z • (c.basis hρ).r i) (h i (Finset.mem_range.mp hi)).symm

theorem crossing (hp : 0 < p) (hl : ∀ i, 0 < l i)
    {n : ℕ} (hm : c.m = p*(n+1)) : gamma l p (c.m-1) = l n := by
  have h : (c.m-1)/p = n := by
    rw [hm,Nat.mul_sub_div 0 p (n+1) (by positivity),Nat.zero_div,zero_add,Nat.add_sub_cancel]
  rw [gamma_eq hl hp,h,Nat.sub_add_cancel c.pos,hm,Nat.mul_div_cancel_left _ hp,
    ite_eq_right (by omega)]

/-- A single threshold controls the prolongation error for all admissible
cuts with bounded inverse and all subsequent block lengths. -/
theorem eventually_small (hp : 0 < p) (hl : ∀ i, 0 < l i)
    (ht : Tendsto l atTop (𝓝 0)) (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (hB : 0 ≤ B) (bd : ∀ n, ‖coeffAt f (n+1)‖ ≤ B * mass l p 0 n)
    (M : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ c : Cut, c.m = p*(n+1) → c.massAt = mass l p 0 → c.U.cap ≤ M →
      ∀ d ≥ c.m, ‖chi (c.basis hρ) f d - chi (c.basis hρ) f c.m‖ < ξ := by
  have h : Tendsto (fun n => B*M/(ρ*(ρ/2)^p) * l n * 2) atTop (𝓝 0) := by
    simpa using (ht.const_mul (B*M/(ρ*(ρ/2)^p))).mul_const 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (show 0 < (ρ/2)^p by positivity))
  filter_upwards [eventually_ge_atTop N,h.eventually_lt_const hξ] with n hn hs c hm he hu d hd
  have hi : ∀ i ≥ c.m/p, l i ≤ (ρ/2)^p := by
    rw [hm,Nat.mul_div_cancel_left _ hp]
    exact fun i ht => (hN i (by omega)).le
  apply (c.chi_change hp hl he hρ hr hi hB bd hd).trans_lt
  rw [c.crossing hp hl hm]
  apply lt_of_le_of_lt _ hs
  have hn' := hl n
  gcongr

theorem old_cut (hρ : 0 < ρ) (ψ : Functional)
    (h : ∀ i, ψ ((c.massAt i:ℂ) • columnVec c.P i) = coeffAt f (i+1)) (x : Space) :
    chi (c.basis hρ) f c.m x = ψ (project (c.basis hρ) c.m x) := by
  have e (i) (hi : i < c.m) : ψ ((c.basis hρ).x i) = coeffAt f (i+1) := by
    change ψ (c.primal ρ (c.factor ρ) i) = _
    rw [primal,scale,ite_eq_left hi,ite_eq_left hi,h]
  simp only [chi,Frame.fit,project,sum_apply,map_sum,smul_apply,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.mp hi),mul_comm]

/-- Uniformly over cuts in a single old model. The hypotheses on f
are exactly its moment identities on the old weighted orbit. -/
theorem cut_limit (hp : 0 < p) (hl : ∀ i, 0 < l i)
    (ht : Tendsto l atTop (𝓝 0)) (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (P U : Rows) (ψ : Functional)
    (h : ∀ i, ψ ((mass l p 0 i:ℂ) • columnVec P i) = coeffAt f (i+1))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ c : Cut, c.m = p*(n+1) → c.massAt = mass l p 0 →
      c.P = P → c.U = U → ∀ d ≥ c.m,
      ‖chi (c.basis hρ) f d - chi (c.basis hρ) f c.m‖ < ξ := by
  have bd (i : ℕ) : ‖coeffAt f (i+1)‖ ≤ ‖ψ‖ * P.cap * mass l p 0 i := by
    rw [← h i]
    have he : ‖columnVec P i‖ ≤ P.cap := by
      apply (BoundedContinuousFunction.norm_le P.pos.le).mpr
      intro j
      exact le_trans (Finset.single_le_sum (f := fun k => ‖P.A j k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))) (P.row_bound j (i+1))
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pre_pos hl _ _ _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((ψ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) (pre_pos hl _ _ _).le
  filter_upwards [eventually_small hp hl ht hρ hr (mul_nonneg (norm_nonneg _) P.pos.le) bd U.cap hξ]
    with n hn c hm he _hu hv d hd
  exact hn c hm he (le_of_eq (by rw [hv])) d hd

end Cut

end Bands
end TQ
end
