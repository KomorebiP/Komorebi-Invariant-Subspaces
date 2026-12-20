module
public import Prolongation
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Correction Shift MatchSpace Separation
variable {p : Two} {ρ η β D : ℝ} {a d : ℕ} {w : ℕ → ℝ} {f : ℂ → ℂ}

def amp (η ρ : ℝ) (d : ℕ) := η*ρ^d

/-- Prescribed values of the provisional row on the orbit of x₀. -/
def datum (f : ℂ → ℂ) (p : Two) (η ρ : ℝ) (d : ℕ)
    (w : ℕ → ℝ) (j i : ℕ) :=
  coeffAt (newFun f p (amp η ρ d) d) (j*d+i+1) /
    (amp η ρ d : ℂ)^j / (product w j : ℂ)

def predicted (f : ℂ → ℂ) (p : Two) (a d : ℕ)
    (w : ℕ → ℝ) (j i : ℕ) :=
  (∑ k ∈ Finset.range (j*a+1), Correction.comp (array p) (coeffAt f) d j i k) /
    (product w j : ℂ)

def phi (F : Frame) (f : ℂ → ℂ) (p : Two) (η ρ : ℝ) (d : ℕ)
    (w : ℕ → ℝ) (j : ℕ) := F.fit d (datum f p η ρ d w j)

def compareRow (F : Frame) (f : ℂ → ℂ) (p : Two) (a d : ℕ)
    (w : ℕ → ℝ) (j : ℕ) := F.fit d (predicted f p a d w j)

def chi (F : Frame) (f : ℂ → ℂ) (d : ℕ) :=
  F.fit d (fun i => coeffAt f (i+1))

theorem predicted_on (F : Frame) (a : ℕ) (j : ℕ) {i : ℕ} (hi : i < d) :
    compareRow F f p a d w j (F.x i) =
      (∑ k ∈ Finset.range (j*a+1),
        array p (j,k) * chi F f d ((F.step d ^ k) (F.x i))) / (product w j : ℂ) := by
  rw [compareRow,F.fit_at _ hi,predicted]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [F.power_on d i k hi,Correction.comp]
  split
  · rw [chi,F.fit_at _ (by omega)]
  · simp

theorem fit_diff (F : Frame) (d : ℕ) (u v : ℕ → ℂ) :
    F.fit d u - F.fit d v = F.fit d (fun i => u i - v i) := by
  apply ContinuousLinearMap.ext
  intro x
  simp [Frame.fit,sub_mul,Finset.sum_sub_distrib]

theorem product_pos (hw : ∀ i, 0 < w i) (j : ℕ) :
    0 < product w j := Finset.prod_pos fun i _ => hw i

theorem err_bound (F : Frame) (bd : ∀ i, ‖F.r i‖ ≤ D/ρ^i)
    (hf : Differentiable ℂ f) (hp : graded a p) (hz : p.coeff 0 = 0)
    (hd : a < d) (hw : ∀ i, 0 < w i) (η : ℝ) (j : ℕ) :
    ‖phi F f p η ρ d w j - compareRow F f p a d w j‖ ≤
      D * ∑ i ∈ Finset.range d, ‖delta (array p) (coeffAt f) η ρ a d j i‖ / ρ^i / product w j := by
  rw [phi,compareRow,fit_diff]
  refine (F.fit_bound bd d _).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [datum,predicted,← sub_div,amp,discrepancy hf hp hz hd,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (product_pos hw j),div_right_comm]

theorem phi_bound (F : Frame) (bd : ∀ i, ‖F.r i‖ ≤ D/ρ^i)
    (hw : ∀ i, 0 < w i) (hη : 0 < η) (hρ : 0 < ρ) (d j : ℕ) :
    ‖phi F f p η ρ d w j‖ ≤ D * ∑ i ∈ Finset.range d,
      ‖coeffAt (newFun f p (amp η ρ d) d) (j*d+i+1)‖ / ρ^i / (amp η ρ d)^j / product w j := by
  refine (F.fit_bound bd d _).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [datum,norm_div,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (product_pos hw j),
    abs_of_pos (show 0 < amp η ρ d by unfold amp;positivity)]
  ring

/-- The same row vector realizes the updated moments after changing
the late weights. The identity is written without division. -/
theorem moments_of_preserve (F : Frame) (hw : ∀ i, 0 < w i)
    (hη : 0 < η) (hρ : 0 < ρ) (u : ℕ → ℝ) (g : ℕ → Functional)
    (pres : ∀ j, product u j • g j = product w j • phi F f p η ρ d w j)
    (j i : ℕ) (hi : i < d) :
    ((amp η ρ d : ℂ)^j * (product u j : ℂ)) * g j (F.x i) =
      coeffAt (newFun f p (amp η ρ d) d) (j*d+i+1) := by
  have e := DFunLike.congr_fun (pres j) (F.x i)
  rw [smul_apply,smul_apply,phi,F.fit_at _ hi,datum,Complex.real_smul,Complex.real_smul] at e
  have hn : (amp η ρ d : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < amp η ρ d by unfold amp; positivity).ne'
  have hp : (product w j : ℂ) ≠ 0 := by exact_mod_cast (product_pos hw j).ne'
  rw [mul_assoc,e,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ (pow_ne_zero _ hn)]

theorem shifted_term (F : Frame) (d j : ℕ) {i : ℕ} (hi : i < d)
    (hz : p.coeff 0 = 0) {J : ℕ} (hj : j ≤ J) :
    compareRow F f (xi p J) a d w j (F.x i) =
      (∑ k ∈ Finset.range (j*a+1),
        ((1+p).coeff j).coeff k * chi F f d ((F.step d ^ k) (F.x i))) / (product w j : ℂ) := by
  rw [predicted_on F _ _ hi]
  simp only [array,Bands.matching hz hj]

/-- Data produced for a fixed block size. The row space is the
continuous dual of bounded sequences. The rows will be supported on
the first d entries when the frame comes from an admissible cut. -/
structure Interpolation (F : Frame) (f : ℂ → ℂ) (p : Two) (a d : ℕ)
    (η ρ β κ : ℝ) (w : ℕ → ℝ) (start : ℕ) where
  u : ℕ → ℝ
  g : ℕ → Functional
  pos : ∀ i, 0 < u i ∧ u i ≤ w i
  early : ∀ i < start, u i = w i ∧ g i = phi F f p η ρ d w i
  late : ∃ m : ℕ → ℂ, Tendsto (root m) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, u i = β * weights m i
  pres : ∀ j, product u j • g j = product w j • phi F f p η ρ d w j
  moment : ∀ j i, i < d →
    ((amp η ρ d : ℂ)^j * (product u j : ℂ)) * g j (F.x i) =
      coeffAt (newFun f p (amp η ρ d) d) (j*d+i+1)
  finite : Summable (fun i => ‖g i‖)
  distance : Summable (fun i => ‖g i - compareRow F f p a d w i‖) ∧
    (∑' i, ‖g i - compareRow F f p a d w i‖) < 2*κ

theorem finish_rows (F : Frame) (bd : ∀ i, ‖F.r i‖ ≤ D/ρ^i) (hD : 0 < D)
    (hf : Differentiable ℂ f) (hp : graded a p) (hd : a < d)
    (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β)
    (hβ : 0 < β) (hη : 0 < η) (hρ : 0 < ρ) (start : ℕ) {κ : ℝ} (hk : 0 < κ)
    (err : Summable (fun j => ‖phi F f p η ρ d w j - compareRow F f p a d w j‖) ∧
      (∑' j, ‖phi F f p η ρ d w j - compareRow F f p a d w j‖) < κ) :
    Nonempty (Interpolation F f p a d η ρ β κ w start) := by
  have hε : 0 < amp η ρ d := by unfold amp;positivity
  have hd' : 0 < d := by omega
  let v := phi F f p η ρ d w
  have he := new_entire hf hp hd (amp η ρ d)
  have hr := phi_bound (f := f) (p := p) F bd hw hη hρ d
  obtain ⟨K,hK,hprod⟩ := provisional_product hβ hw ev
  have sm := entire_rows he hd' hβ hρ hε hD hK w hprod v hr
  obtain ⟨N,hN,u,g,_,pos,early,late,pres,sg,cost⟩ :=
    TailWeights.replace v sm w hw ev start hk
  refine ⟨⟨u,g,pos,fun i hi => early i (hi.trans_le hN),
    ⟨fun i => (‖v i‖:ℂ),decay sm,?_⟩,pres,moments_of_preserve F hw hη hρ u g pres,?_,?_⟩⟩
  · filter_upwards [eventually_ge_atTop N] using late
  · have sv : Summable (fun i => ‖v i‖) := by simpa using (sm 1).norm
    exact Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j =>
      by simpa using norm_sub_le (g j - v j) (-v j)) (sg.add sv)
  · let b := compareRow F f p a d w
    have le (i) : ‖g i - b i‖ ≤ ‖g i-v i‖ + ‖v i-b i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have S := sg.add err.1
    have A := Summable.of_nonneg_of_le (fun i => norm_nonneg (g i-b i)) le S
    refine ⟨A,(A.tsum_le_tsum le S).trans_lt ?_⟩
    rw [sg.tsum_add err.1,two_mul]
    exact add_lt_add cost err.2

/-- Starting from the constant slice of the coupling polynomial, one
radius works for every truncation. Fix the cut and ρ. Then η can be
chosen before d, uniformly in the truncation and the start of the
late adjustment. Only the adjustment itself depends on d. -/
theorem interpolate (hf : Differentiable ℂ f) (hp : graded a p) (hz : p.coeff 0 = 0)
    (hβ : 0 < β) (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β)
    {h : ℕ} (hs : ∀ v, fibre p 0 v = (((β/32:ℝ):ℂ)*v)^h / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ ≤ R/2 →
      ∀ c : Cut, ∀ κ η₀ : ℝ, 0 < κ → 0 < η₀ →
      ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
        ∀ᶠ d in atTop, a < d ∧ c.m < d ∧ ∀ J start : ℕ,
          Nonempty (Interpolation (c.prolong hρ (c.factor_pos hρ)) f (xi p J)
            a d η ρ β κ w start) := by
  obtain ⟨R,C₁,hR,hC,coef⟩ := uniform hβ hz (slice hβ hs).2
  refine ⟨R,hR,?_⟩
  intro ρ hρ hr c κ η₀ hk h0
  obtain ⟨D,hD,bd⟩ := c.uniform_bound hρ (c.factor_pos hρ)
  obtain ⟨K,hK,hprod⟩ := provisional_product hβ hw ev
  obtain ⟨η,hη,hη₀,hq,late⟩ := choose_rows hf hC.le hD hK hβ hρ hr hk h0 a
  refine ⟨η,hη,hη₀,hq,?_⟩
  filter_upwards [late,eventually_gt_atTop c.m] with d hd hm
  refine ⟨hd.1,hm,?_⟩
  intro J start
  let F := c.prolong hρ (c.factor_pos hρ)
  have H := hd.2 (array (xi p J)) (coef J) (product w) hprod
    (fun j => phi F f (xi p J) η ρ d w j - compareRow F f (xi p J) a d w j)
    (err_bound F bd hf (xi_graded hp J) (xi_zero p J) hd.1 hw η)
  exact finish_rows F bd hD hf (xi_graded hp J) hd.1 hw ev hβ hη hρ start hk H

theorem supported {c : Cut} (hρ : 0 < ρ) (hd : c.m ≤ d) {κ : ℝ} {start : ℕ}
    (I : Interpolation (c.prolong hρ (c.factor_pos hρ)) f p a d η ρ β κ w start)
    (j : ℕ) : Cut.OnHead d (I.g j) := by
  have hs : Cut.OnHead d (phi (c.prolong hρ (c.factor_pos hρ)) f p η ρ d w j) :=
    Cut.prolong_supported c hρ (c.factor_pos hρ) hd _
  intro x y e
  have eq := I.pres j
  have hx := DFunLike.congr_fun eq x
  have hy := DFunLike.congr_fun eq y
  simp only [smul_apply,Complex.real_smul,hs x y e] at hx hy
  have hn := product_pos (fun i => (I.pos i).1) j
  exact mul_left_cancel₀ (show (product I.u j : ℂ) ≠ 0 by exact_mod_cast hn.ne') (hx.trans hy.symm)

open scoped Polynomial

theorem Interpolation.tests {F : Frame} {κ : ℝ} {start : ℕ}
    (I : Interpolation F f p a d η ρ β κ w start) (hd : 0 < d)
    (hη : 0 < η) (hρ : 0 < ρ) (hβ : 0 < β)
    {b M : ℝ} {L : ℕ} {s t : Finset ℕ} (hM : 0 < M) (hb : 0 < b)
    (P U V : Rows) (hu : U.linear * P.linear = 1) (hV : ∀ i j, V.A i j = P.A j i)
    (front : Flag U (Set.Iio L)) (back : Flag V (Set.Ici (L+d)))
    (hfront : ∀ i ∈ s, front.leakage i * front.H.cap < b/(2*M))
    (hback : ∀ j ∈ t, back.leakage j * back.H.cap < b/(2*M)) :
    let S := model P U (fun i => amp η ρ d * I.u i) d
    ∃ (test : Finset ℂ[X]) (μ : ℝ), 0 < μ ∧
      (∀ q ∈ test, Polynomial.X^d ∣ q ∧
        Contractive (Polynomial.aeval S q) ∧ Endpoints (Polynomial.aeval S q)) ∧
      ∀ z ∈ admissible s t b M, ∃ q ∈ test,
        Summable (fun j => Polynomial.aeval S q z.1 j * z.2 j) ∧
        μ ≤ (bilinear (Polynomial.aeval S q z.1) z.2).re := by
  obtain ⟨m,hm,late⟩ := I.late
  have hε : 0 < amp η ρ d := by unfold amp; positivity
  have e : (fun i => amp η ρ d * I.u i) =ᶠ[atTop] Orbit.weight (envelope m) (amp η ρ d * β) := by
    filter_upwards [late] with i hi
    simp only [hi,weights,Orbit.weight,mul_assoc]
  exact separate_of_flags hd (Orbit.profile_envelope hm) (mul_pos hε hβ)
    (fun i => mul_pos hε (I.pos i).1) e hM hb P U V hu hV front back hfront hback

end Bands
end TQ
end
