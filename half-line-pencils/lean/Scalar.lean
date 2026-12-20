module
public import Jets
public import Divisor
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

open Schedule
namespace Scalar

theorem close_exponents {u : ℕ → ℂ → ℂ} {R : ℕ → ℝ}
    (entire : ∀ n, Differentiable ℂ (u n)) (normalized : ∀ n, u n 0 = 0)
    (growsR : ∀ n : ℕ, (n:ℝ)+1 < R n)
    (circle : ∀ n z, ‖z‖ = R n → (n:ℝ)+2 ≤ ‖u n z‖)
    (ordered : Monotone R)
    (step : ∀ n z, ‖z‖ ≤ R n → ‖u (n+1) z - u n z‖ ≤ (1/2:ℝ)^(n+1)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ Function.Surjective g ∧
      (∀ n z, ‖z‖ ≤ R n → ‖g z - u n z‖ ≤ (1/2:ℝ)^n) ∧
      TendstoLocallyUniformlyOn u g atTop Set.univ := by
  have ctl := disk_control u R ordered step
  have halfSeq := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have grows (r : ℝ) : ∀ᶠ n in atTop, r ≤ R n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
    exact le_trans hn ((le_add_of_nonneg_right zero_le_one).trans (growsR n).le)
  have cv (z : ℂ) : ∃ a : ℂ, Tendsto (fun j => u j z) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n,hn,hn'⟩ := ((grows ‖z‖).and (halfSeq.eventually (gt_mem_nhds hε))).exists
    refine ⟨n,fun j hj => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (ctl n j hj z hn) hn'
  choose g cg using cv
  have bound (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R n) :
      ‖g z - u n z‖ ≤ (1/2:ℝ)^n := by
    apply le_of_tendsto (((cg z).sub_const (u n z)).norm)
    filter_upwards [eventually_ge_atTop n] with j hj using ctl n j hj z hz
  have hu : TendstoLocallyUniformlyOn u g atTop Set.univ := by
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
      intro K _ hK
      obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [grows C,halfSeq.eventually (gt_mem_nhds hε)] with n hn he
      intro z hz
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (bound n z ((hC z hz).trans hn)) he
  have diff : Differentiable ℂ g := differentiableOn_univ.mp (hu.differentiableOn
      (Eventually.of_forall fun n => (entire n).differentiableOn) isOpen_univ)
  have zero : g 0 = 0 := tendsto_nhds_unique (cg 0)
    (by simpa only [normalized] using (tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ))))
  refine ⟨g,diff,zero,?_,bound,hu⟩
  · intro c
    obtain ⟨n,hn⟩ := exists_nat_gt (2*‖c‖)
    have hr := growsR n
    obtain ⟨z,_,hz⟩ := hits_disk (c := c) (r := R n) (by linarith [norm_nonneg c])
      diff zero (by
        intro z hz
        have hb := bound n z hz.le
        rw [norm_sub_rev] at hb
        have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith [norm_sub_norm_le (u n z) (g z),circle n z hz])
    exact ⟨z,hz⟩

theorem coeff_limit {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (h : ∀ n, Differentiable ℂ (u n))
    (hu : TendstoLocallyUniformlyOn u g atTop Set.univ) (i : ℕ) :
    Tendsto (fun n => Jet.coeffAt (u n) i) atTop (𝓝 (Jet.coeffAt g i)) := by
  have dh (k : ℕ) : ∀ n, Differentiable ℂ (iteratedDeriv k (u n)) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro n
      rw [iteratedDeriv_succ]
      exact fun z => ((ih n).analyticAt z).deriv.differentiableAt
  have cv (k : ℕ) : TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (u n))
      (iteratedDeriv k g) atTop Set.univ := by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      simp_rw [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall (fun n => (dh k n).differentiableOn)) isOpen_univ
  exact ((cv i).tendsto_at (Set.mem_univ 0)).div_const _

def Counts (G : ℂ → ℂ) (req : Requests) :=
  ∀ l, ∃ j : ℕ → ℕ, StrictMono j ∧
    ∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, s ≠ 0 ∧ s ≠ 1) →
      ∀ᶠ n in atTop, ∀ s ∈ K, ∃ f : Fin (req.q l (j n)) → ℂ,
        Function.Injective f ∧ ∀ i, f i ∈ req.U l (j n) ∧
          G (f i)⁻¹ = (s-1)/s ∧ deriv G (f i)⁻¹ ≠ 0

theorem hit {G : ℂ → ℂ} (hG : Differentiable ℂ G) (U : Set ℂ) (z H : ℂ → ℂ) (m q : ℕ)
    (hp : 0 < ‖(m:ℂ) * period‖)
    (hd : DifferentiableOn ℂ H (closedBall (0:ℂ) (1/2)))
    (h : ∀ t : ℂ, ‖t‖ ≤ 1/2 →
      ‖H t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/32)
    (hz : ∀ t : ℂ, ‖t‖ ≤ 1/2 → (z t)⁻¹ ∈ U ∧ G (z t) = Complex.exp (H t))
    (dz : DifferentiableOn ℂ z (closedBall 0 (1/2)))
    (hi : Set.InjOn z (closedBall (0:ℂ) (1/2)))
    (s : ℂ) (hs : s ≠ 0) (hne : s ≠ 1)
    (hq : ‖Complex.log ((s-1)/s)‖ + (q:ℝ)*‖period‖ ≤ ‖(m:ℂ)*period‖/8) :
    ∃ f : Fin q → ℂ, Function.Injective f ∧ ∀ i, f i ∈ U ∧
      G (f i)⁻¹ = (s-1)/s ∧ deriv G (f i)⁻¹ ≠ 0 := by
  let w := (s-1)/s
  have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hs
  let y := fun k : Fin q => Complex.log w + (k.val:ℂ) * period + (m:ℂ)*period
  have size (k : Fin q) : ‖y k - (m:ℂ)*period‖ ≤ ‖(m:ℂ)*period‖/8 := by
    dsimp [y]
    rw [add_sub_cancel_right]
    refine (norm_add_le _ _).trans (le_trans ?_ hq)
    rw [norm_mul, Complex.norm_natCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (norm_nonneg _))
  choose t ht he using fun k => affine_cover hp hd h (size k)
  refine ⟨fun k => (z (t k))⁻¹,?_,?_⟩
  · intro i j hij
    have eq := hi (show t i ∈ closedBall (0:ℂ) (1/2) by simpa using ht i)
      (show t j ∈ closedBall (0:ℂ) (1/2) by simpa using ht j) (inv_injective hij)
    have heq := (he i).symm.trans ((congrArg H eq).trans (he j))
    have hn := (mul_ne_zero_iff.mp (norm_pos_iff.mp hp)).2
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ hn (add_left_cancel (add_right_cancel heq))
  · intro k
    obtain ⟨hu,hd'⟩ := hz _ (ht k)
    simp only [inv_inv]
    refine ⟨hu,?_,?_⟩
    · rw [hd',he]
      simp [y,period,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log hw,w]
    · obtain ⟨hin,hder⟩ := chart_deriv hp hd h (size k) (ht k) (he k)
      have nb : closedBall (0:ℂ) (1/2) ∈ 𝓝 (t k) := by
        apply closedBall_mem_nhds_of_mem
        rw [mem_ball,dist_zero_right]
        linarith
      have hg := (hG (z (t k))).hasDerivAt.comp (t k) (dz.differentiableAt nb).hasDerivAt
      have eq : G ∘ z =ᶠ[𝓝 (t k)] (fun t => Complex.exp (H t)) := by
        filter_upwards [nb] with v hv using (hz v (by simpa using hv)).2
      have equal := hg.unique ((hd.differentiableAt nb).hasDerivAt.cexp.congr_of_eventuallyEq eq)
      intro hzero
      rw [hzero,zero_mul] at equal
      exact (mul_ne_zero (Complex.exp_ne_zero _) hder) equal.symm

theorem counts {Ω g : ℂ → ℂ} {u : ℕ → ℂ → ℂ} {R : ℕ → ℝ} {req : Requests}
    (hΩ : Differentiable ℂ Ω) (hg : Differentiable ℂ g) (entire : ∀ n, Differentiable ℂ (u n))
    (bound : ∀ n z, ‖z‖ ≤ R n → ‖g z - u n z‖ ≤ (1/2:ℝ)^n)
    (supply : ∀ l, StageSupply u R Ω (req.U l) (req.q l)) :
    Counts (fun z => Ω z * Complex.exp (g z)) req := by
  intro l
  have h := supply l
  unfold StageSupply at h
  choose next succ using h
  let j := fun n => Nat.rec (motive := fun _ => ℕ) (next 0 0) (fun i prev => next prev (i+1)) n
  have mono : StrictMono j := strictMono_nat_of_lt_succ (fun n => (succ (j n) (n+1)).1)
  refine ⟨j,mono,?_⟩
  intro K hc hr
  obtain ⟨M,hm⟩ := compact_logs hc hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with n hn
  intro s hs
  have ex : ∃ d : StageChart u R Ω (req.U l (j n)),
      (n:ℝ) + (req.q l (j n) : ℝ)*‖period‖ ≤ ‖(d.m:ℂ)*period‖/8 := by
    cases n with
    | zero => exact (succ 0 0).2
    | succ k => exact (succ (j k) (k+1)).2
  obtain ⟨d,hd⟩ := ex
  let H := fun t => d.H₀ t + (g (d.z t) - u d.n (d.z t))
  have diff : DifferentiableOn ℂ H (closedBall 0 (1/2)) :=
    d.analytic.add ((hg.comp_differentiableOn d.chart).sub
      ((entire d.n).comp_differentiableOn d.chart))
  refine hit (hΩ.mul hg.cexp) _ d.z H d.m _ (by linarith [d.large]) diff ?_ ?_
    d.chart d.inj s (hr _ hs).1 (hr _ hs).2
    ((add_le_add ((hm _ hs).trans hn) le_rfl).trans hd)
  · intro t ht
    have small : ‖H t - d.H₀ t‖ ≤ 1 := by
      dsimp only [H]
      rw [add_sub_cancel_left]
      exact (bound _ _ (d.radius _ ht)).trans (pow_le_one₀ (by norm_num) (by norm_num))
    linarith [d.initial t ht,d.large,
      norm_sub_le_norm_sub_add_norm_sub (H t) (d.H₀ t) ((d.m:ℂ)*period*(1+t))]
  · intro t ht
    refine ⟨d.inside t ht,?_⟩
    dsimp only [H,Function.comp_apply,Pi.mul_apply]
    rw [Complex.exp_add,← d.logdet t ht,Complex.exp_sub]
    field_simp

/-- Scalar conclusion for the reciprocal spectral variable. -/
structure Prescription (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ) (req : Requests) (G : ℂ → ℂ) :
    Prop where
  entire : Differentiable ℂ G
  normalized : G 0 = 1
  order : ∀ w : ℂ, w ≠ 0 → analyticOrderAt G w⁻¹ = ↑(μ w)
  zeros : ∀ w : ℂ, w ≠ 0 → (G w⁻¹ = 0 ↔ μ w ≠ 0)
  moments : ∀ i ≤ K, Jet.coeffAt (fun z => 1-G z) (i+1) = c i
  extra : Jet.coeffAt (fun z => 1-G z) (K+1+1) = 1
  clusters : Counts G req

/-- Unconditional simultaneous scalar prescription for the data of
Theorems 1.1 and 1.2. No operator or stage data are inputs. -/
theorem prescribe {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ)
    (c : ℕ → ℂ) (req : Requests) : ∃ G, Prescription μ K c req G := by
  obtain ⟨Ω,hΩ,h0,hdiv⟩ := Divisor.realize hm
  obtain ⟨p,R,_,hjet,zero,ordered,grows,circle,step,supply⟩ :=
    polynomial_schedule hΩ h0 req (Jet.seed Ω c K) (Jet.seed_zero h0) (N := K+3)
      (by omega) (by rw [Jet.seed_mark]; norm_num)
  let u := fun n z => (p n).eval z
  have hd (n) : Differentiable ℂ (u n) := (p n).differentiable
  obtain ⟨g,hg,hg0,_,bound,cv⟩ :=
    close_exponents hd zero grows circle ordered step
  have eq (i : ℕ) (hi : i < K+3) : Jet.coeffAt g i = Jet.coeffAt (Jet.germ Ω c K) i := by
    apply tendsto_nhds_unique (coeff_limit hd cv i)
    have he : ∀ n, Jet.coeffAt (u n) i = Jet.coeffAt (Jet.germ Ω c K) i := by
      intro n
      unfold u
      rw [Jet.poly_coeff,hjet n i hi.le,Jet.seed,Polynomial.coeff_add,Jet.coeff_trunc,
        ite_eq_left hi,Polynomial.coeff_X_pow,ite_eq_right hi.ne,add_zero]
    simp_rw [he]
    exact tendsto_const_nhds
  have fixed := Jet.of_germ hΩ h0 (hg.analyticAt 0) eq
  refine ⟨fun z => Ω z * Complex.exp (g z),hΩ.mul hg.cexp,by simp [h0,hg0],
    ?_,?_,?_,?_,counts hΩ hg hd bound supply⟩
  · intro w hw
    change analyticOrderAt (Ω * (Complex.exp ∘ g)) w⁻¹ = _
    rw [analyticOrderAt_mul (hΩ.analyticAt _) (hg.analyticAt _).cexp,
      analyticOrderAt_eq_zero.mpr (.inr (show (Complex.exp ∘ g) w⁻¹ ≠ 0 from
        Complex.exp_ne_zero _)),add_zero]
    exact (hdiv w hw).1
  · intro w hw
    simpa only [mul_eq_zero,Complex.exp_ne_zero,or_false] using (hdiv w hw).2
  · intro i hi
    exact (fixed (i+1) (by omega)).trans (by rw [Jet.target,ite_eq_right (by omega)])
  · exact (fixed (K+1+1) (by omega)).trans (by rw [Jet.target,ite_eq_left rfl])
end Scalar
end TQ
end
