module
public import UniformTails
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands.Krylov
open TQ.Jet
set_option maxHeartbeats 600000
variable {L n : ℕ} {δ τ : ℝ}


/-- Add a factor at the left, retaining the order of all later factors. -/
def cons (a : ℂ) (f : ℕ → ℂ) : ℕ → ℂ := fun i => if i = 0 then a else f (i-1)

@[simp] theorem cons_zero (a : ℂ) (f : ℕ → ℂ) : cons a f 0 = a := by simp [cons]
@[simp] theorem cons_succ (a : ℂ) (f : ℕ → ℂ) (k : ℕ) : cons a f (k+1) = f k := by simp [cons]

theorem cons_prod (a : ℂ) (f : ℕ → ℂ) (k : ℕ) :
    factors (cons a f) (k+1) = (1 - C a * X) * factors f k := by
  induction k with
  | zero => simp [factors]
  | succ k ih => rw [fsucc,ih,cons_succ,fsucc f,mul_assoc]

/-- Factor a normalized polynomial with its zeros outside the chosen
disk. A short factorization is padded with zero entries. -/
theorem factor_disk (hd : 0 < δ) (ht : 0 < τ) (p : ℂ[X])
    (hp : p.natDegree ≤ L) (h0 : p.eval 0 = 1)
    (nz : ∀ z : ℂ, ‖z‖ ≤ δ/τ → p.eval z ≠ 0) :
    ∃ f : ℕ → ℂ, factors f L = p ∧ ∀ i < L, δ * ‖f i‖ ≤ τ := by
  induction L generalizing p with
  | zero =>
    refine ⟨fun _ => 0,?_,by simp⟩
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    rw [coeff_zero_eq_eval_zero,h0,map_one] at e
    simp [factors,e]
  | succ L ih =>
    by_cases ep : p.natDegree = 0
    · obtain ⟨f,ef,hf⟩ := ih p (by omega) h0 nz
      refine ⟨cons 0 f,by simp [cons_prod,ef],?_⟩
      rintro (_|i) hi
      · simpa using ht.le
      · simpa using hf i (by omega)
    have ne : p ≠ 0 := fun e => ep (by rw [e,natDegree_zero])
    have deg : 0 < p.degree := by rw [degree_eq_natDegree ne]; exact_mod_cast Nat.pos_of_ne_zero ep
    obtain ⟨z,hz⟩ := Complex.exists_root deg
    have hz' : δ/τ < ‖z‖ := lt_of_not_ge fun h => nz z h hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hz')
    obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr hz
    have hq : q ≠ 0 := fun e => ne (by rw [eq,e,mul_zero])
    have qdeg : q.natDegree ≤ L := by
      rw [eq,natDegree_mul (X_sub_C_ne_zero _) hq,natDegree_X_sub_C] at hp
      omega
    let r := C (-z)*q
    have er : p = (1-C z⁻¹ * X) * r := by
      rw [eq,show r = C (-z)*q from rfl,← mul_assoc]
      congr 1
      rw [mul_comm (C z⁻¹),sub_mul,one_mul,mul_assoc,← map_mul,mul_neg,inv_mul_cancel₀ hz0,map_neg,map_neg,map_one]
      ring
    have hr : r.eval 0 = 1 := by simpa [er] using h0
    have nr (x : ℂ) (hx : ‖x‖ ≤ δ/τ) : r.eval x ≠ 0 := by
      intro e
      exact nz x hx (by rw [er,eval_mul,e,mul_zero])
    obtain ⟨f,ef,hf⟩ := ih r ((natDegree_C_mul_le _ _).trans qdeg) hr nr
    refine ⟨cons z⁻¹ f,by rw [cons_prod,ef,← er],?_⟩
    rintro (_|i) hi
    · rw [cons_zero,norm_inv,← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr hz0),mul_comm]
      exact ((div_lt_iff₀ ht).mp hz').le
    · simpa using hf i (by omega)

def edge (δ : ℝ) (z : ℂ) := 1 - (z/(δ:ℂ))^2
def rootDiff (δ : ℝ) (n : ℕ) (z : ℂ) :=
  Complex.exp (-(Complex.log (edge δ z)) / (n:ℂ)) - 1
def copyPoly (δ : ℝ) (n L : ℕ) := 1 + trunc L (coeffAt (rootDiff δ n))

theorem edge_ok (hd : 0 < δ) {z : ℂ} (hz : ‖z‖ ≤ 3*δ/4) :
    edge δ z ∈ Complex.slitPlane ∧ ‖Complex.log (edge δ z)‖ ≤ 2 := by
  let a := -(z/(δ:ℂ))^2
  have ha : ‖a‖ ≤ 9/16 := by
    unfold a
    rw [norm_neg,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    have hw : ‖z‖ / δ ≤ 3/4 := (div_le_iff₀ hd).mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) hw 2).trans (by norm_num)
  have lt : ‖a‖ < 1 := by linarith
  rw [show edge δ z = 1+a from sub_eq_add_neg _ _]
  refine ⟨Complex.mem_slitPlane_of_norm_lt_one lt,(Complex.norm_log_one_add_le lt).trans ?_⟩
  have hh : (1-‖a‖)⁻¹ ≤ 16/7 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have b : ‖a‖^2 * (1-‖a‖)⁻¹ ≤ (9/16:ℝ)^2 * (16/7:ℝ) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hh
       (by exact inv_nonneg.mpr (by linarith)) (by norm_num)
  linarith

theorem root_hol (hd : 0 < δ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 3*δ/4) :
    DifferentiableAt ℂ (rootDiff δ n) z := by
  have hw : Differentiable ℂ (edge δ) := by unfold edge;fun_prop
  exact ((((hw z).clog (edge_ok hd hz).1).neg.div_const (n:ℂ)).cexp.sub_const 1)

theorem root_zero (δ : ℝ) (n : ℕ) : rootDiff δ n 0 = 0 := by
  simp [rootDiff,edge]

theorem root_coeff (hd : 0 < δ) (hn : 2 ≤ n) (k : ℕ) :
    ‖coeffAt (rootDiff δ n) k‖ ≤ (4/n)/(3*δ/4)^k := by
  apply Correction.cauchy (by positivity)
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (root_hol hd n (by simpa [mem_closedBall] using
      closure_ball_subset_closedBall hz)).differentiableWithinAt
  intro z hz
  have hr : ‖z‖ ≤ 3*δ/4 := by simpa [mem_closedBall] using sphere_subset_closedBall hz
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : ‖-(Complex.log (edge δ z)) / (n:ℂ)‖ ≤ 2/(n:ℝ) := by
    rw [norm_div,norm_neg,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (edge_ok hd hr).2 (by positivity)
  have a : 2 / (n:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h2
  exact (Complex.norm_exp_sub_one_le (h.trans a)).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem copy_degree (δ : ℝ) (n L : ℕ) : (copyPoly δ n L).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [copyPoly,coeff_add,coeff_one,coeff_trunc,ite_eq_right (by omega),ite_eq_right (by omega),zero_add]

theorem copy_zero (δ : ℝ) (n L : ℕ) : (copyPoly δ n L).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero,copyPoly,coeff_add,coeff_trunc]
  simp [coeffAt,root_zero]


theorem pow_germ {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), f z - g z = z^L * a z) (m : ℕ) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), f z ^ m - g z ^ m = z^L * a z := by
  obtain ⟨a,ha,ea⟩ := he
  induction m with
  | zero => exact ⟨fun _ => 0,analyticAt_const,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,eb⟩ := ih
    refine ⟨fun z => b z * f z + g z^m * a z,(hb.mul hf).add ((hg.pow m).mul ha),?_⟩
    filter_upwards [ea,eb] with z hz hw
    rw [pow_succ,pow_succ,mul_add,← mul_assoc,← hw,mul_left_comm (z^L),← hz]
    ring

/-- At the level of germs a complete copy is an exact inverse nth root. -/
theorem copy_flat (hd : 0 < δ) (hn : 0 < n)
    (q : ℂ[X]) (eq : ∀ z, q.eval z = edge δ z * (copyPoly δ n L).eval z ^ n) :
    ∀ k < L, q.coeff k = (1:ℂ[X]).coeff k := by
  let f := rootDiff δ n
  let p := copyPoly δ n L
  have ha : AnalyticAt ℂ f 0 := by
    apply DifferentiableOn.analyticAt (s := ball (0:ℂ) (3*δ/4))
    · intro z hz
      exact (root_hol hd n (by simpa [mem_closedBall] using
        (ball_subset_closedBall hz))).differentiableWithinAt
    · exact ball_mem_nhds _ (by positivity)
  obtain ⟨a,h1,h2⟩ := taylor_remainder ha L
  have h3 : ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), 1 + f z - p.eval z = z^L * b z := by
    refine ⟨a,h1,?_⟩
    filter_upwards [h2] with z hz
    rw [← hz]
    simp only [p,copyPoly,f,eval_add,eval_one,add_sub_add_left_eq_sub]
  obtain ⟨b,hb,eb⟩ := pow_germ (analyticAt_const.fun_add ha) (p.differentiable.analyticAt 0) h3 n
  have hw : Differentiable ℂ (edge δ) := by unfold edge;fun_prop
  have key : ∀ᶠ z in 𝓝 (0:ℂ), edge δ z * (1+f z)^n = 1 := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by positivity : 0 < 3*δ/4)] with z hz
    have nz := Complex.slitPlane_ne_zero (edge_ok hd (by
       simpa [mem_closedBall] using (ball_subset_closedBall hz) : ‖z‖ ≤ 3*δ/4)).1
    have cn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show 1 + f z = Complex.exp (-(Complex.log (edge δ z))/(n:ℂ)) from
          by unfold f rootDiff; ring,← Complex.exp_nat_mul,mul_div_cancel₀ _ cn,Complex.exp_neg,
          Complex.exp_log nz,mul_inv_cancel₀ nz]
  intro k hk
  rw [← poly_coeff,← poly_coeff]
  symm
  apply (vanish (n := L) ((1:ℂ[X]).differentiable.analyticAt 0) (q.differentiable.analyticAt 0)).mpr _ k hk
  refine ⟨fun z => edge δ z*b z,(hw.analyticAt 0).mul hb,?_⟩
  filter_upwards [key,eb] with z hz ez
  rw [eval_one,eq,← hz,mul_left_comm (z^L),← ez,mul_sub]

end TQ.Bands.Krylov
end
