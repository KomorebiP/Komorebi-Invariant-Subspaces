module
public import Endpoint
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace TailWeights
open Shift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multipliers for the provisional weights. The first N weights are
unchanged, while the later ratios tend to zero. -/
def ratio (m : ℕ → ℂ) (N i : ℕ) : ℝ := if i < N then 1 else weights m i

def adjust (m : ℕ → ℂ) (N : ℕ) (f : ℕ → E) (i : ℕ) :=
  (product (ratio m N) i)⁻¹ • f i

variable {m : ℕ → ℂ} {N : ℕ} {f : ℕ → E}

theorem positive (m : ℕ → ℂ) (N i) : 0 < ratio m N i := by
  unfold ratio
  split
  · exact zero_lt_one
  · exact wpos _ _

theorem ppos (m : ℕ → ℂ) (N i) : 0 < product (ratio m N) i :=
  Finset.prod_pos fun k _ => positive m N k

theorem before (m : ℕ → ℂ) (f : ℕ → E) {i N : ℕ} (hi : i ≤ N) :
    adjust m N f i = f i := by
  have he : product (ratio m N) i = 1 :=
    Finset.prod_eq_one (fun k hk => ite_eq_left ((Finset.mem_range.mp hk).trans_le hi))
  rw [adjust,he,inv_one,one_smul]

theorem preserve (m : ℕ → ℂ) (N : ℕ) (w : ℕ → ℝ) (f : ℕ → E) (i) :
    product (fun k => w k * ratio m N k) i • adjust m N f i = product w i • f i := by
  have eq : product (fun k => w k * ratio m N k) i = product w i * product (ratio m N) i :=
    Finset.prod_mul_distrib
  rw [eq,adjust,smul_smul,mul_inv_cancel_right₀ (ppos _ _ _).ne']

theorem upper (h : ∀ i ≥ N, weights m i ≤ 1) (k : ℕ) : ratio m N k ≤ 1 := by
  unfold ratio
  split
  · exact le_rfl
  · exact h _ (by omega)

theorem bound (h : Tendsto (root m) atTop (𝓝 0)) (eq : ∀ k, ‖f k‖ = ‖m k‖)
    (hw : ∀ i ≥ N, weights m i ≤ 1/2) (n : ℕ) :
    ‖adjust m N f n - f n‖ ≤ (1/2:ℝ)^n := by
  by_cases e : n ≤ N
  · rw [before _ _ e,sub_self,norm_zero];positivity
  have hn : 0 < n := by omega
  have hr : 0 ≤ root m n := Real.sqrt_nonneg _
  have he : root m n ≤ 1/2 :=
    (dominates h n).trans ((weight_ge _ _).trans (hw n (by omega)))
  have hu : 1 ≤ (product (ratio m N) n)⁻¹ := by
    rw [one_le_inv₀ (ppos _ _ _)]
    calc
      _ ≤ ∏ _i ∈ Finset.range n, (1:ℝ) := Finset.prod_le_prod₀ (fun i _ => (positive m N i).le)
        (fun i _ => upper (fun i hi => (hw i hi).trans (by norm_num)) i)
      _ = _ := by simp
  have low : (root m n)^n ≤ product (ratio m N) n := by
    have hle (i : ℕ) (hi : i ∈ Finset.range n) : root m n ≤ ratio m N i := by
      unfold ratio
      split
      · exact he.trans (by norm_num)
      · exact (dominates h n).trans ((decreasing h (Finset.mem_range.mp hi).le).trans
          (weight_ge _ _))
    simpa [product] using Finset.prod_le_prod₀ (fun _ _ => hr) hle
  have step (t : ℝ) : t • f n - f n = (t-1) • f n := by rw [sub_smul,one_smul]
  rw [adjust,step,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu),eq]
  calc
    _ ≤ (product (ratio m N) n)⁻¹ * ‖m n‖ :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)
    _ ≤ (root m n)^n := by
      rw [inv_mul_le_iff₀ (ppos _ _ _),← root_eq m hn]
      exact mul_le_mul_of_nonneg_right low (pow_nonneg hr _)
    _ ≤ _ := pow_le_pow_left₀ hr he n

theorem small (h : Tendsto (root m) atTop (𝓝 0)) (eq : ∀ k, ‖f k‖ = ‖m k‖) :
    Tendsto (fun N => ∑' n, ‖adjust m N f n - f n‖) atTop (𝓝 0) := by
  have point (i : ℕ) : Tendsto (fun N => ‖adjust m N f i - f i‖) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with N hn
    rw [before _ _ hn,sub_self,norm_zero]
  have ev : ∀ᶠ N in atTop, ∀ n, ‖‖adjust m N f n - f n‖‖ ≤ (1/2:ℝ)^n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((weights_limit h).eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_ge_atTop N] with j hj n
    rw [norm_norm]
    exact bound h eq (fun i hi => (hN i (hj.trans hi)).le) n
  simpa using (tendsto_tsum_of_dominated_convergence
    (f := fun N n => ‖adjust m N f n - f n‖) (g := fun _ => (0:ℝ))
    summable_geometric_two point ev)

/-- For any provisional row sequence of superexponential decay, the final
weights preserve the weighted row coordinates exactly, while the total
change in row norm can be made as small as desired. -/
theorem replace (f : ℕ → E) (h : ∀ z : ℂ, Summable (fun k => z^(k+1)*(‖f k‖:ℂ)))
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) {β : ℝ} (hw' : ∀ᶠ k in atTop, w k = β)
    (D : ℕ) {κ : ℝ} (hk : 0 < κ) :
    ∃ N ≥ D, ∃ (u : ℕ → ℝ) (g : ℕ → E),
      Tendsto u atTop (𝓝 0) ∧ (∀ i, 0 < u i ∧ u i ≤ w i) ∧
      (∀ i < N, u i = w i ∧ g i = f i) ∧
      (∀ i ≥ N, u i = β * weights (fun k => (‖f k‖:ℂ)) i) ∧
      (∀ i, product u i • g i = product w i • f i) ∧
      Summable (fun i => ‖g i - f i‖) ∧ (∑' i, ‖g i-f i‖) < κ := by
  let m := fun k => (‖f k‖:ℂ)
  have he : ∀ k, ‖f k‖ = ‖m k‖ := by intro k; simp [m]
  have hd : Tendsto (root m) atTop (𝓝 0) := decay h
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hw'.and ((weights_limit hd).eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨N,hN,hD,hκ⟩ := ((eventually_ge_atTop n).and ((eventually_ge_atTop D).and
    ((small hd he).eventually_lt_const hk))).exists
  have late (i) (hi : N ≤ i) : w i = β ∧ weights m i ≤ 1/2 :=
    ⟨(hn i (hN.trans hi)).1,(hn i (hN.trans hi)).2.le⟩
  let u := fun i => w i * ratio m N i
  have form (i) (hi : N ≤ i) : u i = β * weights m i := by
    simp [u,ratio,(late i hi).1,not_lt.mpr hi]
  refine ⟨N,hD,u,adjust m N f,?_,?_,?_,form,preserve m N w f,?_,hκ⟩
  · have lim : Tendsto (fun i => β * weights m i) atTop (𝓝 0) := by
      simpa using (weights_limit hd).const_mul β
    exact lim.congr' (by filter_upwards [eventually_ge_atTop N] with i hi using (form i hi).symm)
  · intro i
    exact ⟨mul_pos (hw _) (positive _ _ _),mul_le_of_le_one_right (hw _).le
      (upper (fun j hj => (late j hj).2.trans (by norm_num)) i)⟩
  · intro i hi
    exact ⟨by simp [u,ratio,hi],before _ _ hi.le⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (bound hd he (fun i hi => (late i hi).2)) summable_geometric_two
end TailWeights
end TQ
end
