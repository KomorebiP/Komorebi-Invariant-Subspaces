module
public import Assembly
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace Placement

abbrev disk := closedBall (0:ℂ) (1/2)
abbrev runs := (atTop : Filter ℕ) ×ˢ Filter.principal disk

theorem throughout {p : ℕ × ℂ → Prop} (h : ∀ᶠ x in runs, p x) :
    ∀ᶠ d in atTop, ∀ t ∈ disk, p (d,t) := by
  obtain ⟨u,hu,v,hv,h⟩ := eventually_prod_iff.mp h
  filter_upwards [hu] with d hd
  exact fun _ ht => h hd (eventually_principal.mp hv _ ht)

theorem onDisk : ∀ᶠ a in runs, a.2 ∈ disk :=
  tendsto_snd.eventually (eventually_principal.mpr fun _ h => h)

theorem slit {t : ℂ} (ht : t ∈ disk) : 1+t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp only [Complex.add_re, Complex.one_re]
  rw [mem_closedBall,dist_zero_right] at ht
  linarith [Complex.abs_re_le_norm t,neg_le_abs t.re]

theorem pn : 0 < ‖period‖ := by
  apply norm_pos_iff.mpr
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def count (c : ℂ) := ⌈‖c‖ / ‖period‖⌉₊
def scale (c : ℂ) := (count c:ℂ) * period

theorem size (c : ℂ) : ‖c‖ ≤ ‖scale c‖ ∧ ‖scale c‖ < ‖c‖ + ‖period‖ := by
  rw [scale, norm_mul, Complex.norm_natCast]
  constructor
  · exact (div_le_iff₀ pn).mp (Nat.le_ceil _)
  · have he := (Nat.ceil_lt_add_one (div_nonneg (norm_nonneg c) pn.le))
    have h := mul_lt_mul_of_pos_right he pn
    rw [add_mul, div_mul_cancel₀ _ pn.ne', one_mul] at h
    exact h

def phase (c : ℂ) := Complex.log (scale c / c)

theorem phase_bound {c : ℂ} (h : ‖period‖ ≤ ‖c‖) :
    ‖phase c‖ ≤ Real.log 2 + Real.pi := by
  have hc : 0 < ‖c‖ := pn.trans_le h
  have lo : 1 ≤ ‖scale c / c‖ := by
    rw [norm_div,le_div_iff₀ hc,one_mul]
    exact (size c).1
  have hi : ‖scale c / c‖ ≤ 2 := by
    rw [norm_div,div_le_iff₀ hc]
    linarith [(size c).2]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [phase,Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg lo)]
  exact add_le_add (Real.log_le_log (by linarith) hi) (Complex.abs_arg_le_pi _)

def spin (c : ℂ) (n : ℕ) (t : ℂ) :=
  Complex.exp ((phase c + Complex.log (1+t)) / (n:ℂ))

theorem dSpin (c : ℂ) (n : ℕ) : DifferentiableOn ℂ (spin c n) disk := by
  have dl := (show DifferentiableOn ℂ (fun t : ℂ => 1+t) disk by
    fun_prop).clog (fun _ ht => slit ht)
  have a : DifferentiableOn ℂ (fun _ : ℂ => phase c) disk := by fun_prop
  exact ((a.add dl).div_const _).cexp

theorem turn {c : ℂ} {n : ℕ} (hc : 0 < ‖c‖) (hn : 0 < n) {t : ℂ} (ht : t ∈ disk) :
    c * spin c n t ^ n = scale c * (1+t) := by
  have hs := norm_pos_iff.mp (hc.trans_le (size c).1)
  have cn := norm_pos_iff.mp hc
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [spin,← Complex.exp_nat_mul,mul_div_cancel₀ _ nn,Complex.exp_add,
    phase,Complex.exp_log (div_ne_zero hs cn),Complex.exp_log (Complex.slitPlane_ne_zero (slit ht)),
    ← mul_assoc,mul_div_cancel₀ _ cn]

theorem centered {C : ℕ → ℂ} {N : ℕ → ℕ} (hc : Tendsto (fun d => ‖C d‖) atTop atTop)
    (hn : Tendsto N atTop atTop) :
    Tendsto (fun x : ℕ × ℂ => spin (C x.1) (N x.1) x.2) runs (𝓝 1) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    ((show DifferentiableOn ℂ (fun t : ℂ => 1+t) disk by
      fun_prop).clog (fun _ ht => slit ht)).continuousOn
  have grow : Tendsto (fun x : ℕ × ℂ => (N x.1:ℝ)) runs atTop :=
    tendsto_natCast_atTop_atTop.comp (hn.comp tendsto_fst)
  have small : Tendsto (fun x : ℕ × ℂ =>
      (phase (C x.1) + Complex.log (1+x.2)) / (N x.1:ℂ)) runs (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds (x := Real.log 2 + Real.pi + K) |>.div_atTop grow)
    filter_upwards [onDisk,tendsto_fst.eventually (hc.eventually_ge_atTop ‖period‖)] with x hx hc'
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (phase_bound hc') (hK _ hx))) (by positivity)
  simpa only [spin,Complex.exp_zero] using small.cexp

/-- The large parameter in the exponent and its top term at the center. -/
def v (η ρ : ℂ) (d : ℕ) (z : ℂ) := η * (ρ*z)^d
def topTerm (η ρ ζ b : ℂ) (J d : ℕ) := b * (v η ρ d ζ)^J
def zed (η ρ ζ b : ℂ) (J d : ℕ) (t : ℂ) :=
  ζ * spin (topTerm η ρ ζ b J d) (d*J) t

variable {η ρ ζ b : ℂ} {J : ℕ}

theorem vgrows (hη : η ≠ 0) (hρ : 1 < ‖ρ*ζ‖)
    {z : ℕ × ℂ → ℂ} (hz : Tendsto z runs (𝓝 ζ)) :
    Tendsto (fun x => ‖v η ρ x.1 (z x)‖) runs atTop := by
  obtain ⟨r,hr,hrr⟩ := exists_between hρ
  have h := ((tendsto_pow_atTop_atTop_of_one_lt hr).comp
    (show Tendsto Prod.fst runs atTop from tendsto_fst)).const_mul_atTop (norm_pos_iff.mpr hη)
  apply tendsto_atTop_mono' runs _ h
  filter_upwards [((hz.const_mul ρ).norm).eventually (lt_mem_nhds hrr)] with x hx
  rw [v,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx.le _) (norm_nonneg _)

theorem topgrows (hη : η ≠ 0) (hρ : 1 < ‖ρ*ζ‖) (hb : b ≠ 0) (hj : 0 < J) :
    Tendsto (fun d => ‖topTerm η ρ ζ b J d‖) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop (norm_pos_iff.mpr hη)
  apply tendsto_atTop_mono' atTop _ (h.const_mul_atTop (norm_pos_iff.mpr hb))
  filter_upwards [h.eventually_ge_atTop 1] with d hd
  rw [topTerm,v,norm_mul b,norm_pow,norm_mul η,norm_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hd hj.ne') (norm_nonneg _)

theorem zlim (hη : η ≠ 0) (hρ : 1 < ‖ρ*ζ‖) (hb : b ≠ 0) (hj : 0 < J) :
    Tendsto (fun x : ℕ × ℂ => zed η ρ ζ b J x.1 x.2) runs (𝓝 ζ) := by
  have growth : Tendsto (fun d : ℕ => d*J) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hj) tendsto_id
  simpa only [zed,mul_one] using ((centered (topgrows hη hρ hb hj) growth).const_mul ζ)

theorem turn_top {d : ℕ} (hc : 0 < ‖topTerm η ρ ζ b J d‖)
    (hn : 0 < d * J) {t : ℂ} (ht : t ∈ disk) :
    b * (v η ρ d (zed η ρ ζ b J d t))^J = scale (topTerm η ρ ζ b J d) * (1+t) := by
  rw [← turn hc hn ht,zed,v,← mul_assoc ρ ζ,mul_pow (ρ*ζ),← mul_assoc η,mul_pow ((η * (ρ * ζ) ^ d)),← mul_assoc b,← pow_mul]
  rfl

theorem univalent {d : ℕ} (hc : 0 < ‖topTerm η ρ ζ b J d‖)
    (hn : 0 < d * J) : Set.InjOn (zed η ρ ζ b J d) disk := by
  intro s hs t ht h
  have e := turn_top hc hn hs
  rw [h,turn_top hc hn ht] at e
  exact (add_left_cancel (mul_left_cancel₀ (norm_pos_iff.mp (hc.trans_le (size _).1)) e)).symm

theorem dZed (η ρ ζ b : ℂ) (J d : ℕ) :
    DifferentiableOn ℂ (zed η ρ ζ b J d) disk := (dSpin _ _).const_mul _

/-- Xi with the highest nonzero coefficient separated. The coefficient at
index zero can be taken to be zero. -/
def bump (B : ℕ → ℂ → ℂ) (J : ℕ) (η ρ : ℂ) (d : ℕ) (z : ℂ) :=
  (∑ j ∈ Finset.range J, B j z⁻¹ * (v η ρ d z)^j) + B J z⁻¹ * (v η ρ d z)^J

def localLog (Ω : ℂ → ℂ) (ζ z : ℂ) :=
  Complex.log (Ω z / Ω ζ) + Complex.log (Ω ζ)

def level (Ω u : ℂ → ℂ) (B : ℕ → ℂ → ℂ) (J : ℕ) (η ρ ζ : ℂ) (d : ℕ) (z : ℂ) :=
  localLog Ω ζ z + (u z + bump B J η ρ d z)

variable {Ω u : ℂ → ℂ} {B : ℕ → ℂ → ℂ}

theorem tiny {g f : ℕ × ℂ → ℂ} {w : ℂ} (hg : Tendsto (fun x => ‖g x‖) runs atTop)
    (hf : Tendsto f runs (𝓝 w)) {j : ℕ} (hlt : j < J) :
    Tendsto (fun x => f x * g x ^ j / g x ^ J) runs (𝓝 0) := by
  have hi : Tendsto (fun x => (g x)⁻¹) runs (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv,Pi.inv_apply] using! hg.inv_tendsto_atTop
  have hy := hf.mul (hi.pow (J-j))
  rw [zero_pow (Nat.sub_pos_of_lt hlt).ne',mul_zero] at hy
  apply hy.congr'
  filter_upwards [hg.eventually_gt_atTop 0] with x hx
  have ne := norm_pos_iff.mp hx
  rw [inv_pow,← div_eq_mul_inv,div_eq_div_iff (pow_ne_zero _ ne) (pow_ne_zero _ ne),
    mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le]

theorem ratio (hη : η ≠ 0) (hρ : 1 < ‖ρ*ζ‖) (hζ : ζ ≠ 0)
    (hΩ : Differentiable ℂ Ω) (hΩζ : Ω ζ ≠ 0) (hu : Differentiable ℂ u)
    (hB : ∀ j, Differentiable ℂ (B j)) (hj : 0 < J)
    {z : ℕ × ℂ → ℂ} (hz : Tendsto z runs (𝓝 ζ)) :
    Tendsto (fun x => level Ω u B J η ρ ζ x.1 (z x) / (v η ρ x.1 (z x))^J)
      runs (𝓝 (B J ζ⁻¹)) := by
  let g := fun x : ℕ × ℂ => v η ρ x.1 (z x)
  have hg : Tendsto (fun x => ‖g x‖) runs atTop := vgrows hη hρ hz
  have hl : ContinuousAt (localLog Ω ζ) ζ := by
    have hc := ((hΩ ζ).continuousAt.div_const (Ω ζ)).clog (by
      simpa only [div_self hΩζ] using Complex.one_mem_slitPlane)
    exact hc.add continuousAt_const
  have h0 : Tendsto (fun x => (localLog Ω ζ (z x) + u (z x)) / (g x)^J)
      runs (𝓝 0) := by
    simpa only [pow_zero,mul_one,Function.comp_apply,Pi.add_apply] using tiny hg
      ((hl.add (hu ζ).continuousAt).tendsto.comp hz) hj
  have he (j : ℕ) := (hB j ζ⁻¹).continuousAt.tendsto.comp (hz.inv₀ hζ)
  have hh : Tendsto (fun x => ∑ j ∈ Finset.range J, B j (z x)⁻¹ * g x ^ j / g x ^ J)
      runs (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (a := fun _ => (0:ℂ))
        (f := fun j x => B j (z x)⁻¹ * g x ^ j / g x ^ J) (Finset.range J)
        (fun j h => tiny hg (he j) (Finset.mem_range.mp h)))
  have comb := (h0.add hh).add (he J)
  rw [zero_add,zero_add] at comb
  apply comb.congr'
  filter_upwards [hg.eventually_gt_atTop 0] with x hx
  have ne := pow_ne_zero J (norm_pos_iff.mp hx)
  change (localLog Ω ζ (z x) + u (z x)) / g x ^ J + _ + B J (z x)⁻¹ =
    (localLog Ω ζ (z x) + (u (z x) + ((∑ j ∈ Finset.range J,
      B j (z x)⁻¹ * g x ^ j) + B J (z x)⁻¹ * g x ^ J))) / g x ^ J
  simp only [add_div,Finset.sum_div,mul_div_cancel_right₀ _ ne,add_assoc]

theorem smooth_level (hΩ : Differentiable ℂ Ω) (hu : Differentiable ℂ u)
    (hB : ∀ j, Differentiable ℂ (B j)) (η ρ ζ : ℂ) (J d : ℕ)
    {z : ℂ → ℂ} (hz : DifferentiableOn ℂ z disk) (hn : ∀ t ∈ disk, z t ≠ 0)
    (hs : ∀ t ∈ disk, Ω (z t) / Ω ζ ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (fun t => level Ω u B J η ρ ζ d (z t)) disk := by
  have hl := (((hΩ.comp_differentiableOn hz).div_const (Ω ζ)).clog hs).add_const (Complex.log (Ω ζ))
  have hval : DifferentiableOn ℂ (fun t => v η ρ d (z t)) disk :=
    ((hz.const_mul ρ).fun_pow d).const_mul η
  have ha (j : ℕ) : DifferentiableOn ℂ
      (fun t => B j (z t)⁻¹ * (v η ρ d (z t))^j) disk :=
    ((hB j).comp_differentiableOn (hz.inv hn)).mul (hval.fun_pow j)
  exact hl.add ((hu.comp_differentiableOn hz).add
    ((DifferentiableOn.fun_sum (u := Finset.range J)
       (A := fun j t => B j (z t)⁻¹ * (v η ρ d (z t))^j) (fun i _ => ha i)).add (ha J)))

theorem relative {l w a b t : ℂ} (hw : w ≠ 0) (hb : b ≠ 0)
    (he : b * w = a * (1+t)) (ht : ‖t‖ ≤ 1/2) (hr : ‖l / w / b - 1‖ < 1/128) :
    ‖l - a * (1+t)‖ ≤ ‖a‖ / 64 := by
  have eq : l - a * (1+t) = (l / w / b - 1) * (a * (1+t)) := by
    rw [← he]
    field_simp
  rw [eq,norm_mul,norm_mul]
  have hi : ‖1+t‖ ≤ 2 := by
    have h := norm_add_le (1:ℂ) t
    rw [norm_one] at h
    linarith
  calc
    _ ≤ (1/128:ℝ) * (‖a‖ * 2) :=
      mul_le_mul hr.le (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) (by positivity) (by norm_num)
    _ = _ := by ring

/-- An initial chart before enlarging the next control radius. -/
structure Patch (Ω w : ℂ → ℂ) (U : Set ℂ) where
  z : ℂ → ℂ
  H : ℂ → ℂ
  m : ℕ
  large : 64 ≤ ‖(m:ℂ)*period‖
  initial : ∀ t ∈ disk, ‖H t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/64
  inside : ∀ t ∈ disk, (z t)⁻¹ ∈ U
  logdet : ∀ t ∈ disk, Ω (z t) * Complex.exp (w (z t)) = Complex.exp (H t)
  analytic : DifferentiableOn ℂ H disk
  chart : DifferentiableOn ℂ z disk
  inj : Set.InjOn z disk

/-- The chart estimates of Lemma 5.1 are uniform for all sufficiently
large block lengths. The leading coefficient need only be nonzero at
the center, and the prescribed zero factor need only be nonzero there. -/
theorem at_center (hη : η ≠ 0) (hρ : 1 < ‖ρ*ζ‖) (hζ : ζ ≠ 0)
    (hΩ : Differentiable ℂ Ω) (hΩζ : Ω ζ ≠ 0) (hu : Differentiable ℂ u)
    (hB : ∀ j, Differentiable ℂ (B j)) (hb : B J ζ⁻¹ ≠ 0) (hj : 0 < J)
    {U : Set ℂ} (hU : IsOpen U) (hin : ζ⁻¹ ∈ U) (M : ℝ) :
    ∀ᶠ d in atTop, ∃ p : Patch Ω (fun z => u z + bump B J η ρ d z) U,
      M ≤ ‖(p.m:ℂ)*period‖ := by
  let b := B J ζ⁻¹
  let z := zed η ρ ζ b J
  let c := topTerm η ρ ζ b J
  have hz : Tendsto (fun x : ℕ × ℂ => z x.1 x.2) runs (𝓝 ζ) := zlim hη hρ hb hj
  have hc : Tendsto (fun d => ‖c d‖) atTop atTop := topgrows hη hρ hb hj
  have hratio := (ratio hη hρ hζ hΩ hΩζ hu hB hj hz).div_const b
  rw [show B J ζ⁻¹ / b = 1 from div_self hb] at hratio
  have acc := Metric.tendsto_nhds.mp hratio (1/128) (by norm_num)
  have hlog := ((hΩ ζ).continuousAt.tendsto.comp hz).div_const (Ω ζ)
  rw [div_self hΩζ] at hlog
  have sl := hlog.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have loc := (hz.inv₀ hζ).eventually (hU.mem_nhds hin)
  have nz := (vgrows hη hρ hz).eventually_gt_atTop 0
  filter_upwards [throughout acc,throughout sl,throughout loc,throughout nz,
    throughout (hz.eventually_ne hζ),hc.eventually_ge_atTop 64,hc.eventually_ge_atTop M,
    eventually_gt_atTop 0] with d ha hs hl hv hn h64 hM hd
  have pos : 0 < ‖c d‖ := by linarith
  have dj := Nat.mul_pos hd hj
  let H := fun t => level Ω u B J η ρ ζ d (z d t)
  have hi (t : ℂ) (ht : t ∈ disk) :
      ‖H t - scale (c d)*(1+t)‖ ≤ ‖scale (c d)‖/64 := by
    apply relative (pow_ne_zero J (norm_pos_iff.mp (hv _ ht))) hb (turn_top pos dj ht)
      (by simpa only [mem_closedBall,dist_zero_right] using ht)
    simpa only [dist_eq_norm] using! ha _ ht
  have he (t : ℂ) (ht : t ∈ disk) :
      Ω (z d t) * Complex.exp (u (z d t) + bump B J η ρ d (z d t)) = Complex.exp (H t) := by
    have he' : Ω (z d t) / Ω ζ ≠ 0 := Complex.slitPlane_ne_zero (hs _ ht)
    dsimp only [H,level,localLog]
    rw [Complex.exp_add (Complex.log _ + _),Complex.exp_add (Complex.log _),
      Complex.exp_log he',Complex.exp_log hΩζ,div_mul_cancel₀ _ hΩζ]
  exact ⟨⟨z d,H,count (c d),h64.trans (size _).1,hi,hl,he,
    smooth_level hΩ hu hB η ρ ζ J d (dZed _ _ _ _ _ _) hn hs,
    dZed _ _ _ _ _ _,univalent pos dj⟩,hM.trans (size _).1⟩

theorem find_nonzero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ p, f p ≠ 0) {z : ℂ} {P : ℂ → Prop}
    (h : ∀ᶠ w in 𝓝 z, P w) : ∃ w, P w ∧ f w ≠ 0 := by
  by_contra! h0
  have est : f =ᶠ[𝓝 z] (fun _ => 0) := h.mono h0
  have eq : f = (fun _ => 0) := AnalyticOnNhd.eq_of_eventuallyEq
    (fun x _ => hf.analyticAt x) (fun _ _ => analyticAt_const) est
  obtain ⟨p,hp⟩ := hne
  exact hp (congrFun eq p)

/-- Any requested open set avoiding zero and contained strictly inside
the prescribed scale works. No logarithm on the entire set is needed. -/
theorem place (hη : η ≠ 0) (hΩ : Differentiable ℂ Ω) (hΩ0 : Ω 0 = 1)
    (hu : Differentiable ℂ u) (hB : ∀ j, Differentiable ℂ (B j))
    (hb : ∃ w, B J w ≠ 0) (hj : 0 < J)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hsmall : ∀ w ∈ U, w ≠ 0 ∧ ‖w‖ < ‖ρ‖) (M : ℝ) :
    ∀ᶠ d in atTop, ∃ p : Patch Ω (fun z => u z + bump B J η ρ d z) U,
      M ≤ ‖(p.m:ℂ)*period‖ := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨w,hw,hbw⟩ := find_nonzero (hB J) hb (hU.mem_nhds ha)
  have hw0 := (hsmall _ hw).1
  have near : ∀ᶠ z : ℂ in 𝓝 w⁻¹, z ≠ 0 ∧ z⁻¹ ∈ U ∧ B J z⁻¹ ≠ 0 := by
    have hi : Tendsto (fun z : ℂ => z⁻¹) (𝓝 w⁻¹) (𝓝 w) := by
      simpa using (show Tendsto (fun z : ℂ => z) (𝓝 w⁻¹) (𝓝 w⁻¹) from tendsto_id).inv₀ (inv_ne_zero hw0)
    exact (eventually_ne_nhds (inv_ne_zero hw0)).and
      ((hi.eventually (hU.mem_nhds hw)).and (((hB J w).continuousAt.tendsto.comp hi).eventually_ne hbw))
  obtain ⟨ζ,⟨hz,hin,hb'⟩,hΩζ⟩ := find_nonzero hΩ ⟨0,by rw [hΩ0]; norm_num⟩ near
  have hr : 1 < ‖ρ * ζ‖ := by
    have h := (hsmall _ hin).2
    rw [norm_inv,inv_eq_one_div,div_lt_iff₀ (norm_pos_iff.mpr hz)] at h
    rwa [norm_mul]
  exact at_center hη hr hz hΩ hΩζ hu hB hb' hj hU hin M

/-- An increment is the product of a specified power of X and a
polynomial, with a given error bound on the old control disk. -/
def Small (N : ℕ) (R ε : ℝ) (f : ℂ → ℂ) :=
  (∃ p : ℂ[X], ∀ z : ℂ, f z = z^N * p.eval z) ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ ε

def Vanishes (N : ℕ) (R : ℝ) (f : ℕ → ℂ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, Small N R ε (f d)

variable {N : ℕ} {R : ℝ}

theorem Vanishes.add {f g : ℕ → ℂ → ℂ} (hf : Vanishes N R f) (hg : Vanishes N R g) :
    Vanishes N R (fun d z => f d z + g d z) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with d h₁ h₂
  obtain ⟨⟨p,hp⟩,ha⟩ := h₁
  obtain ⟨⟨q,hq⟩,hb⟩ := h₂
  refine ⟨⟨p+q,fun z => by dsimp only; rw [hp,hq,Polynomial.eval_add,mul_add]⟩,?_⟩
  intro z hz
  exact (norm_add_le _ _).trans (by linarith [ha z hz,hb z hz])

theorem finite_sum {ι : Type*} {f : ι → ℕ → ℂ → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Vanishes N R (f i)) :
    Vanishes N R (fun d z => ∑ i ∈ s, f i d z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact Eventually.of_forall fun d =>
      ⟨⟨0,fun _ => by simp⟩,fun z _ => by simpa using he.le⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem monomial (N : ℕ) (hR : 0 < R) (hρ : ‖ρ‖ * R < 1)
    (a η : ℂ) (k j : ℕ) (hj : 0 < j) :
    Vanishes N R (fun d z => a * (z⁻¹)^k * (v η ρ d z)^j) := by
  have grow : Tendsto (fun d : ℕ => d*j) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hj) tendsto_id
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) hρ).comp grow).const_mul (‖a‖ * ‖η‖^j / R^k)
  rw [mul_zero] at lim
  intro ε he
  filter_upwards [lim.eventually_lt_const he,grow.eventually_gt_atTop (N+k)] with d hd hn
  have eq (z : ℂ) : a * (z⁻¹)^k * (v η ρ d z)^j =
      a * η^j * ρ^(d*j) * z^(d*j-k) := by
    by_cases hz : z = 0
    · have h : 0 < d*j-k := by omega
      have hd' : 0 < d := Nat.pos_of_ne_zero (by intro he'; simp [he'] at hn)
      simp [hz,v,zero_pow h.ne',zero_pow hd'.ne',zero_pow hj.ne']
    · rw [v,mul_pow,← pow_mul,mul_pow (ρ:ℂ),pow_sub₀ z hz (by omega),inv_pow]
      ring
  constructor
  · refine ⟨Polynomial.C (a * η^j * ρ^(d*j)) * Polynomial.X^(d*j-k-N),fun z => ?_⟩
    dsimp only
    rw [eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X_pow,mul_left_comm,
      ← pow_add,Nat.add_sub_of_le (by omega : N ≤ d*j-k)]
  · intro z hz
    dsimp only
    rw [eq,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (by positivity : 0 ≤ ‖a‖ * ‖η‖^j * ‖ρ‖^(d*j))).trans ?_
    change ‖a‖ * ‖η‖^j / R^k * (‖ρ‖ * R)^(d*j) < ε at hd
    rw [pow_sub₀ R hR.ne' (by omega)]
    rw [mul_pow] at hd
    exact le_trans (le_of_eq (by ring)) hd.le

def polys (B : ℕ → ℂ[X]) (j : ℕ) (w : ℂ) := (B j).eval w

theorem vanishes (N : ℕ) (hR : 0 < R) (hρ : ‖ρ‖ * R < 1)
    (B : ℕ → ℂ[X]) (h0 : B 0 = 0) (J : ℕ) (η : ℂ) :
    Vanishes N R (bump (polys B) J η ρ) := by
  have group (j : ℕ) : Vanishes N R
      (fun d z => polys B j z⁻¹ * (v η ρ d z)^j) := by
    by_cases h : j = 0
    · subst j
      intro ε he
      exact Eventually.of_forall fun d =>
        ⟨⟨0,fun _ => by simp [polys,h0]⟩,fun _ _ => by simpa [polys,h0] using he.le⟩
    · simp_rw [polys,Polynomial.eval_eq_sum_range,Finset.sum_mul]
      exact finite_sum (f := fun k d z => (B j).coeff k * (z⁻¹)^k * (v η ρ d z)^j)
        _ (fun k _ => monomial N hR hρ _ _ k j (Nat.pos_of_ne_zero h))
  exact (finite_sum (f := fun j d z => polys B j z⁻¹ * (v η ρ d z)^j)
    (Finset.range J) (fun j _ => group j)).add (group J)

/-- One step for the exponent. The degree and disk tolerances, the target
index and the requested multiplicity budget all precede the block length. -/
theorem step (N : ℕ) (hR : 0 < R) (hρ : ‖ρ‖ * R < 1)
    (B : ℕ → ℂ[X]) (h0 : B 0 = 0) (hb : B J ≠ 0) (hj : 0 < J)
    (hη : η ≠ 0) (hΩ : Differentiable ℂ Ω) (hΩ0 : Ω 0 = 1)
    (p : ℂ[X]) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hsmall : ∀ w ∈ U, w ≠ 0 ∧ ‖w‖ < ‖ρ‖) (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∃ r : ℂ[X],
      (∀ z, (Polynomial.X^N*r).eval z = bump (polys B) J η ρ d z) ∧
      (∀ z : ℂ, ‖z‖ ≤ R → ‖(Polynomial.X^N*r).eval z‖ ≤ ε) ∧
      ∃ c : Patch Ω (fun z => (p + Polynomial.X^N*r).eval z) U, M ≤ ‖(c.m:ℂ)*period‖ := by
  have hw : ∃ w, polys B J w ≠ 0 := by
    by_contra! hn
    exact hb (Polynomial.funext fun z => by rw [Polynomial.eval_zero]; exact hn z)
  filter_upwards [vanishes N hR hρ B h0 J η ε he,
    place hη hΩ hΩ0 p.differentiable (fun i => (B i).differentiable) hw hj hU hne hsmall M]
    with d hs hp
  obtain ⟨⟨r,hr⟩,hs⟩ := hs
  have eq (z) : (Polynomial.X^N*r).eval z = bump (polys B) J η ρ d z := by
    rw [Polynomial.eval_mul,Polynomial.eval_X_pow,hr]
  refine ⟨r,eq,fun z hz => by rw [eq]; exact hs z hz,?_⟩
  have fn : (fun z => (p + Polynomial.X^N*r).eval z) =
      (fun z => p.eval z + bump (polys B) J η ρ d z) := by
    funext z
    rw [Polynomial.eval_add,eq]
  rw [fn]
  exact hp

end Placement
end TQ
end
