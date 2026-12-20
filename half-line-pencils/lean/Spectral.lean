module
public import Resolvent
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

def det (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (z : ℂ) := 1 - Transform.F A x φ z

omit [CompleteSpace E] [Nontrivial E] in
theorem spectral_test (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)
    (ha : spectralRadius ℂ A = 0) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    w ∈ spectrum ℂ (A + s • φ.smulRight x) ↔ 1 - s + s * det A x φ w⁻¹ = 0 := by
  rw [Transform.roots A x φ ha hw s, det]
  constructor <;> intro h <;> linear_combination -h

theorem collapse (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)
    (ha : spectralRadius ℂ A = 0) (h : ∀ z, det A x φ z ≠ 0) :
    spectrum ℂ (A + φ.smulRight x) = {0} := by
  have sub : ∀ w ∈ spectrum ℂ (A + φ.smulRight x), w = 0 := by
    intro w hw
    by_contra hw'
    exact h w⁻¹ (by simpa using (spectral_test A x φ ha hw' 1).mp (by simpa using hw))
  obtain ⟨w,hw⟩ := spectrum.nonempty (A + φ.smulRight x)
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨(sub w hw) ▸ hw,sub⟩

omit [CompleteSpace E] [Nontrivial E] in
theorem rank_multiplication (x : E) (φ : E →L[ℂ] ℂ) :
    φ.smulRight x * φ.smulRight x = φ x • φ.smulRight x := by
  ext y
  change φ (φ y • x) • x = φ x • φ y • x
  rw [map_smul,smul_eq_mul,mul_comm,smul_smul]

theorem logarithmic_levels (w : ℂ) (hw : w ≠ 0) :
    Set.Infinite {z | Complex.exp z = w} := by
  let f := fun n : ℕ => Complex.log w + (n:ℂ) * (2 * Real.pi * Complex.I)
  have inj : Function.Injective f := by
    intro n k h
    have h' := mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (add_left_cancel h)
    exact_mod_cast h'
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  change Complex.exp (f n) = w
  rw [← Complex.exp_log hw]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  exact ⟨n,by simp [f]⟩

def Eigenvalues (A : Op E) : Set ℂ := {w | w ≠ 0 ∧ ∃ y : E, y ≠ 0 ∧ A y = w • y}

omit [CompleteSpace E] [Nontrivial E] in
theorem all_other (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)
    (ha : spectralRadius ℂ A = 0) (g : ℂ → ℂ) (hg : Function.Surjective g)
    (hd : ∀ z, det A x φ z = Complex.exp (g z)) (s : ℂ) (hs : s ≠ 0) (hne : s ≠ 1) :
    Set.Infinite (Eigenvalues (A + s • φ.smulRight x)) := by
  have inf := logarithmic_levels ((s-1)/s) (div_ne_zero (sub_ne_zero.mpr hne) hs)
  intro h
  apply inf
  apply (h.image (fun w => g w⁻¹)).subset
  intro z hz
  obtain ⟨u,rfl⟩ := hg z
  change Complex.exp (g u) = (s-1)/s at hz
  rw [← hd u] at hz
  have hu : u ≠ 0 := by
    rintro rfl
    simp [det,Transform.F] at hz
    have he := (eq_div_iff hs).mp hz
    apply one_ne_zero (α := ℂ)
    linear_combination he
  refine ⟨u⁻¹, ⟨inv_ne_zero hu,Transform.eigen A x φ ha (inv_ne_zero hu) ?_⟩,by simp⟩
  rw [spectral_test A x φ ha (inv_ne_zero hu),inv_inv,hz]
  field_simp
  ring
end TQ
end

open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

structure Data (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (Ω : ℂ → ℂ) where
  m : ℕ → ℕ → ℂ
  u : ℕ → ℂ → ℂ
  matchSeries : ∀ n z, HasSum (fun k => z^(k+1)*m n k) (1-Ω z*Complex.exp (u n z))
  coeff : ∀ k, Tendsto (fun n => m n k) atTop (𝓝 (φ ((A^k) x)))
  major : ∀ z : ℂ, ∃ b : ℕ → ℝ, Summable b ∧
      ∀ᶠ n in atTop, ∀ k, ‖z^(k+1)*m n k‖ ≤ b k
  entire : ∀ n, Differentiable ℂ (u n)
  normalized : ∀ n, u n 0 = 0
  radii : ℕ → ℝ
  grows : ∀ n : ℕ, (n:ℝ)+1 < radii n
  circle : ∀ (n : ℕ) (z : ℂ), ‖z‖ = radii n → (n:ℝ)+2 ≤ ‖u n z‖
  control : ∀ n j, n ≤ j → ∀ z, ‖z‖ ≤ radii n → ‖u j z - u n z‖ ≤ (1/2:ℝ)^n

end TQ
end
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem small_powers (A : Op E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ‖A^k‖ ≤ ε^k) :
    spectralRadius ℂ A = 0 := by
  have ht := ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnnorm (𝕜 := ℂ) A)
    ENNReal.coe_lt_top)
  by_contra h0
  have hp := ENNReal.toReal_pos h0 ht
  obtain ⟨k,hk,hh⟩ := h _ (half_pos hp)
  have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top
    ((spectrum.spectralRadius_pow_le (𝕜 := ℂ) A k hk.ne').trans
      (spectralRadius_le_nnnorm _))
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm] at h1
  exact (not_lt.mpr (h1.trans hh)) (pow_lt_pow_left₀ (half_lt_self hp) (half_pos hp).le hk.ne')

theorem controlled_det {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data A x φ Ω) (ha : spectralRadius ℂ A = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ Function.Surjective g ∧
      (∀ n z, ‖z‖ ≤ d.radii n → ‖g z - d.u n z‖ ≤ (1/2:ℝ)^n) ∧
      ∀ z, det A x φ z = Ω z * Complex.exp (g z) := by
  have halfSeq := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have grows (r : ℝ) : ∀ᶠ n in atTop, r ≤ d.radii n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
    exact le_trans hn ((le_add_of_nonneg_right zero_le_one).trans (d.grows n).le)
  have cv (z : ℂ) : ∃ a : ℂ, Tendsto (fun j => d.u j z) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n,hn,hn'⟩ := ((grows ‖z‖).and (halfSeq.eventually (gt_mem_nhds hε))).exists
    refine ⟨n,fun j hj => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (d.control n j hj z hn) hn'
  choose g cg using cv
  have bound (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ d.radii n) :
      ‖g z - d.u n z‖ ≤ (1/2:ℝ)^n := by
    apply le_of_tendsto (((cg z).sub_const (d.u n z)).norm)
    filter_upwards [eventually_ge_atTop n] with j hj using d.control n j hj z hz
  have diff : Differentiable ℂ g := by
    have hu : TendstoLocallyUniformlyOn d.u g atTop Set.univ := by
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
      intro K _ hK
      obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [grows C,halfSeq.eventually (gt_mem_nhds hε)] with n hn he
      intro z hz
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (bound n z ((hC z hz).trans hn)) he
    exact differentiableOn_univ.mp (hu.differentiableOn
      (Eventually.of_forall fun n => (d.entire n).differentiableOn) isOpen_univ)
  have zero : g 0 = 0 := tendsto_nhds_unique (cg 0)
    (by simpa only [d.normalized] using (tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ))))
  refine ⟨g,diff,zero,?_,bound,?_⟩
  · intro c
    obtain ⟨n,hn⟩ := exists_nat_gt (2*‖c‖)
    have hr := d.grows n
    obtain ⟨z,_,hz⟩ := hits_disk (c := c) (r := d.radii n) (by linarith [norm_nonneg c])
      diff zero (by
        intro z hz
        have hb := bound n z hz.le
        rw [norm_sub_rev] at hb
        have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith [norm_sub_norm_le (d.u n z) (g z),d.circle n z hz])
    exact ⟨z,hz⟩
  · intro z
    obtain ⟨b,hb,hb'⟩ := d.major z
    have cv1 := tendsto_tsum_of_dominated_convergence
      (f := fun n k => z^(k+1)*d.m n k) (g := fun k => z^(k+1)*φ ((A^k) x))
      hb (fun k => (d.coeff k).const_mul _) hb'
    simp_rw [(Transform.expansion A x φ ha z).tsum_eq,fun n => (d.matchSeries n z).tsum_eq] at cv1
    have cv2 := ((Complex.continuous_exp.continuousAt.tendsto.comp (cg z)).const_mul
      (Ω z)).const_sub (1:ℂ)
    rw [det, tendsto_nhds_unique cv1 cv2]
    ring

theorem limiting_det {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data A x φ Ω) (ha : spectralRadius ℂ A = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ Function.Surjective g ∧
      ∀ z, det A x φ z = Ω z * Complex.exp (g z) := by
  obtain ⟨g,hg,h0,hs,_,h⟩ := controlled_det d ha
  exact ⟨g,hg,h0,hs,h⟩
end TQ
end
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]

theorem majorant {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (A : ℕ → Op E) (m : ℕ → ℕ → ℂ)
    (bd : ∀ n, ‖A n‖ ≤ B) (mom : ∀ n k, ‖m n k‖ ≤ C * ‖A n ^ k‖)
    (sparse : ∀ r : ℝ, 0 < r → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ‖A n ^ k‖ ≤ r ^ k)
    (z : ℂ) : ∃ b : ℕ → ℝ, Summable b ∧
      ∀ᶠ n in atTop, ∀ k, ‖z^(k+1)*m n k‖ ≤ b k := by
  let r := 1/(1+‖z‖)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,hk,hh⟩ := sparse r hr
  let D := (1+B/r)^k
  have hd : 0 ≤ D := by unfold D; positivity
  have hz : ‖z‖*r < 1 := by
    unfold r
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨fun i => (‖z‖*C*D)*(‖z‖*r)^i,
    (summable_geometric_of_lt_one (by positivity) hz).mul_left _,?_⟩
  filter_upwards [hh] with n hn
  have powbd (i : ℕ) : ‖A n ^ i‖ ≤ D * r^i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases e : i < k
      · refine (norm_pow_le _ _).trans ?_
        have hs : ‖A n‖ ≤ (1+B/r)*r := by
          rw [add_mul,one_mul,div_mul_cancel₀ _ hr.ne']
          linarith [bd n]
        refine (pow_le_pow_left₀ (norm_nonneg _) hs i).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) e.le) (by positivity)
      · have eq := Nat.sub_add_cancel (le_of_not_gt e)
        have lt : i-k < i := by omega
        have aux := mul_le_mul (ih _ lt) hn (norm_nonneg _) (by positivity)
        rw [mul_assoc,← pow_add,eq] at aux
        have tmp := (norm_mul_le _ _).trans aux
        rwa [← pow_add,eq] at tmp
  intro i
  rw [norm_mul,norm_pow,pow_succ]
  have mm := (mom n i).trans (mul_le_mul_of_nonneg_left (powbd i) hc)
  refine (mul_le_mul_of_nonneg_left mm (by positivity : 0 ≤ ‖z‖^i*‖z‖)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem disk_control (u : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (hR : Monotone R)
    (hu : ∀ n z, ‖z‖ ≤ R n → ‖u (n+1) z - u n z‖ ≤ (1/2:ℝ)^(n+1)) :
    ∀ n j, n ≤ j → ∀ z, ‖z‖ ≤ R n → ‖u j z - u n z‖ ≤ (1/2:ℝ)^n := by
  intro n j hj z hz
  suffices ‖u j z - u n z‖ + (1/2:ℝ)^j ≤ (1/2:ℝ)^n from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h := hu j z (hz.trans (hR hj))
    have t := norm_sub_le_norm_sub_add_norm_sub (u (j+1) z) (u j z) (u n z)
    rw [pow_succ] at h ⊢
    linarith

omit [Nontrivial E] in
theorem fixed_moment {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data A x φ Ω) (k : ℕ) (c : ℂ) (h : ∀ᶠ n in atTop, d.m n k = c) :
    φ ((A^k) x) = c := tendsto_nhds_unique (d.coeff k) (EventuallyEq.tendsto h)
end TQ
end
