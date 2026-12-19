import RapidProof
import WorkedExamples
open KomorebiLp MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder
noncomputable section
open Beyond Set ContinuousLinearMap TopologicalSpace
open Beyond.Rearrange
namespace Paper
set_option maxHeartbeats 1600000

/- Examples A and I. Use the actual faster endpoint and its L¹ pairing. -/
def endpoint : Scale Hi where
  j := incl
  inj := fun x y h => Lp.ext <| (down_eq x).symm.trans <| by
    change incl x =ᵐ[μ] y
    rw [h]
    exact down_eq y
  i := ContinuousLinearMap.id ℂ Hi
  represent := down_eq
  exactness := by
    intro A V link _ _ hv
    exact ⟨V,fun x => Lp.ext ((down_eq _).trans (link _ x (down_eq x)).symm),hv⟩

theorem acts : endpoint.Acts common.lo common.hi :=
  fun x => Lp.ext ((down_eq _).trans (common.link _ x (down_eq x)).symm)

theorem tests : Tests common.hi B := by
  apply endpoint.tests (W := common) acts
  apply endpoint.integral_model B (ContinuousLinearMap.id ℂ Lo) (fun _ _ h => h)
  intro y x
  have h : Integrable (fun t => x t * y t) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp x) (Lp.memLp y))
  have e : (fun t => endpoint.j x t * y t) =ᵐ[μ] (fun t => x t * y t) :=
    (down_eq x).mul (EventuallyEq.rfl)
  exact ⟨h.congr e.symm,by
    change B x y = ∫ t, endpoint.j x t * y t ∂μ
    rw [integral_congr_ae e, B,WeakEndpoint.integralPairing_apply]⟩

theorem fastResponse : Growth.Response common.hi B := by
  let := space_nontrivial ∞
  exact Growth.all_directions (Decay.spectralRadius_eq_zero _ (endpoint.decay (W := common) acts))
    tests (endpoint.rapid (W := common) acts)

def mark (p : ℝ≥0∞) (s : Set ℝ) (hs : MeasurableSet s) : Lp ℂ p μ :=
  indicatorConstLp p hs (measure_ne_top μ s) 1

def bar (p : ℝ≥0∞) (t : ℝ) : Lp ℂ p μ := mark p (Ioo 0 t) measurableSet_Ioo

theorem bar_ae (p : ℝ≥0∞) (t : ℝ) :
    bar p t =ᵐ[μ] (Ioo 0 t).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn (hs := measurableSet_Ioo) (hμs := measure_ne_top μ _)

theorem length {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hlt : a < b) :
    μ.real (Ioo a b) = b-a := by
  rw [Example.window,measureReal_restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha hb),Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hlt.le)]

theorem pos_measure {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hlt : a < b) :
    μ (Ioo a b) ≠ 0 := by
  have h := length ha hb hlt
  intro hz
  rw [Measure.real,hz,ENNReal.toReal_zero] at h
  linarith

theorem bar_norm (p : ℝ≥0∞) (hp : p ≠ 0) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖bar p t‖ = t ^ (1 / p.toReal) := by
  unfold bar mark
  rw [norm_indicatorConstLp' hp (pos_measure le_rfl ht.2 ht.1),
    length le_rfl ht.2 ht.1,sub_zero,norm_one,one_mul]

def width (j : ℕ) : ℝ := (1/2:ℝ)^j
theorem width_mem (j : ℕ) : width j ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem heights (j : ℕ) :
    ‖bar 1 (width j)‖ = width j ∧ ‖bar 2 (width j)‖ = Real.sqrt (width j) ∧
    ‖bar ∞ (width j)‖ = 1 := by
  rw [bar_norm _ one_ne_zero (width_mem j),bar_norm 2 (by norm_num) (width_mem j),
    bar_norm _ ENNReal.top_ne_zero (width_mem j), Real.sqrt_eq_rpow]
  norm_num

theorem all_finite (p : ℝ≥0∞) (hp : p ≠ 0) (hf : p ≠ ∞) :
    Tendsto (fun j => ‖bar p (width j)‖) atTop (𝓝 0) := by
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have he : 0 < 1/p.toReal := one_div_pos.mpr (ENNReal.toReal_pos hp hf)
  simp_rw [bar_norm p hp (width_mem _),width]
  simpa only [Real.zero_rpow he.ne'] using hv.rpow_const (p := 1/p.toReal) (Or.inr he.le)

theorem pair_bar (g : Lo) (t : ℝ) :
    B (bar ∞ t) g = ∫ x in Ioo 0 t, g x ∂μ := by
  rw [B,WeakEndpoint.integralPairing_apply, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [bar_ae ∞ t] with x hx
  by_cases h : x ∈ Ioo (0:ℝ) t <;> simp [hx,h]

theorem weak_zero (g : Lo) :
    Tendsto (fun j => B (bar ∞ (width j)) g) atTop (𝓝 0) := by
  simp_rw [pair_bar, ← integral_indicator measurableSet_Ioo]
  have hi := memLp_one_iff_integrable.mp (Lp.memLp g)
  have hw : Tendsto width atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [show (0:ℂ) = ∫ _ : ℝ, (0:ℂ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun j => (hi.indicator (show MeasurableSet (Ioo (0:ℝ) (width j)) from measurableSet_Ioo)).aestronglyMeasurable) hi.norm ?_ ?_
  swap
  · filter_upwards [show ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 by rw [Example.window]; exact ae_restrict_mem measurableSet_Ioo] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (gt_mem_nhds hx.1)] with j hj
    exact (indicator_of_notMem (fun h : x ∈ Ioo 0 (width j) => not_lt.mpr hj.le h.2) g).symm
  · intro j
    filter_upwards with x
    by_cases h : x ∈ Ioo 0 (width j) <;> simp [h]

abbrev left := bar ∞ (1/2)
abbrev right := mark ∞ (Ioo (1/2) 1) measurableSet_Ioo

theorem left_ne : left ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [left,bar_norm _ ENNReal.top_ne_zero (by constructor <;> norm_num)]
  simp

theorem later (k : ℕ) : (common.hi^k) left ≠ 0 := by
  induction k with
  | zero => simpa using left_ne
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact square_ne_zero (φ := B.flip (incl left)) (tests _ ih _ (fun e =>
      left_ne (endpoint.inj (e.trans (map_zero incl).symm))))

theorem finite_tests (y : Hi) (G : Finset Lo) {η : ℝ} (hη : 0 < η) :
    ∃ q : ℂ[X], ∀ g ∈ G, ‖B (aeval common.hi q ((common.hi^5) left)) g - B y g‖ < η := by
  classical
  let W := WeakBilin (WeakEndpoint.linearPairing B)
  let U (g : Lo) := {z : W | ‖WeakEndpoint.linearPairing B z g - B y g‖ < η}
  have ho : IsOpen (⋂ g ∈ G, U g) := by
    apply isOpen_biInter_finset
    intro g _
    exact isOpen_lt ((WeakBilin.eval_continuous (WeakEndpoint.linearPairing B) g).sub
      continuous_const).norm continuous_const
  have hn : (⋂ g ∈ G, U g).Nonempty := by
    refine ⟨y,mem_iInter₂.mpr ?_⟩
    intro g _
    change ‖B y g - B y g‖ < η
    simpa using hη
  obtain ⟨_,⟨q,rfl⟩,hz⟩ := (tests.tail left left_ne 5).exists_mem_open ho hn
  refine ⟨q,fun g hg => ?_⟩
  have hh := mem_iInter₂.mp hz g hg
  exact hh

theorem fifth_L2 {η : ℝ} (hη : 0 < η) :
    ∃ A : Op (Space 2), Tendsto (normLimitData 2).op atTop (𝓝 A) ∧
      ∃ q : ℂ[X], ‖aeval A q ((A^5) (bar 2 (1/2))) -
        mark 2 (Ioo (1/2) 1) measurableSet_Ioo‖ < η := by
  let := space_nontrivial 2
  obtain ⟨T,hT,link⟩ := exists_common_norm_limit
  have e := tendsto_nhds_unique (hT ∞).1 common.hhi
  have he (k : ℕ) : (T 2 ^ k) (bar 2 (1/2)) =ᵐ[μ] (common.hi ^ k) left := by
    induction k with
    | zero => simpa [left] using (bar_ae 2 (1/2)).trans (bar_ae ∞ (1/2)).symm
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      have e' := link 2 ∞ _ _ ih
      rw [e] at e'
      exact e'
  have hn : (T 2 ^ 5) (bar 2 (1/2)) ≠ 0 := by
    intro hz
    have h := he 5
    rw [hz] at h
    exact later 5 (Lp.ext (h.symm.trans ((Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm)))
  have hd := Limit.dense_orbit_of_noInvariant _ (PositiveFiniteOrbit.noInvariant
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) _ (hT 2).1 (hT 2).2.1) _ hn
  obtain ⟨q,hq⟩ := hd.exists_dist_lt (mark 2 (Ioo (1/2) 1) measurableSet_Ioo) hη
  exact ⟨_,(hT 2).1,q,by rw [dist_comm,dist_eq_norm] at hq;exact hq⟩

theorem simultaneous_halves {η : ℝ} (hη : 0 < η) :
    ∃ q : ℂ[X], let v := aeval common.hi q ((common.hi^5) left)
                ‖∫ t in Ioo (0:ℝ) (1/2), v t ∂μ‖ < η ∧
                  ‖(∫ t in Ioo (1/2:ℝ) 1, v t ∂μ) - 1/2‖ < η := by
  classical
  let d := Ioo (0:ℝ) (1/2)
  let e := Ioo (1/2:ℝ) 1
  have eval (s : Set ℝ) (hs : MeasurableSet s) (x : Hi) :
      B x (mark 1 s hs) = ∫ t in s, x t ∂μ := by
    rw [B,WeakEndpoint.integralPairing_apply,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs)
      (hμs := measure_ne_top μ s) (c := (1:ℂ))] with t h
    unfold mark
    by_cases ht : t ∈ s <;> simp [h,ht]
  have hr : right =ᵐ[μ] e.indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn (hs := measurableSet_Ioo) (hμs := measure_ne_top μ _)
  have hd : (∫ t in d, right t ∂μ) = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [hr] with t h ht
    exact h.trans (indicator_of_notMem (fun he : t ∈ e => not_lt.mpr ht.2.le he.1) _)
  have he : (∫ t in e, right t ∂μ) = 1/2 := by
    have h : right =ᵐ[μ.restrict e] (fun _ => (1:ℂ)) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet e from measurableSet_Ioo),
        ae_restrict_of_ae hr] with t ht h
      exact h.trans (indicator_of_mem ht _)
    rw [integral_congr_ae h,setIntegral_const,
      show μ.real e = 1/2 from (length (by norm_num) le_rfl (by norm_num)).trans (by norm_num)]
    norm_num [Complex.real_smul]
  obtain ⟨q,h⟩ := finite_tests right {mark 1 d measurableSet_Ioo,mark 1 e measurableSet_Ioo} hη
  have a := h (mark 1 d measurableSet_Ioo) (by simp)
  have b := h (mark 1 e measurableSet_Ioo) (by simp)
  rw [eval,eval,hd,sub_zero] at a
  rw [eval,eval,he] at b
  exact ⟨q,a,b⟩

theorem distance {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hab : a < b) : dist (bar ∞ b) (bar ∞ a) = 1 := by
  let s := Ioo (0:ℝ) b \ Ioo 0 a
  have hm : MeasurableSet s := measurableSet_Ioo.diff measurableSet_Ioo
  have hn : μ s ≠ 0 := fun hz => pos_measure ha.1.le hb.2.le hab
    (measure_mono_null (show Ioo a b ⊆ s from fun _ hx => ⟨⟨ha.1.trans hx.1,hx.2⟩,fun h => (not_lt.mpr hx.1.le) h.2⟩) hz)
  have eq : bar ∞ b - bar ∞ a = mark ∞ s hm := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (bar ∞ b) (bar ∞ a),bar_ae ∞ b,bar_ae ∞ a,
      indicatorConstLp_coeFn (p := ∞) (hs := hm) (hμs := measure_ne_top μ s)
        (c := (1:ℂ))] with x hx h₁ h₂ h₃
    rw [hx,Pi.sub_apply,h₁,h₂,mark,h₃]
    by_cases he : x ∈ Ioo (0:ℝ) a
    · have hg : x ∈ Ioo (0:ℝ) b := Ioo_subset_Ioo_right hab.le he
      simp [s,he,hg]
    · by_cases hg : x ∈ Ioo (0:ℝ) b <;> simp [s,he,hg]
  rw [dist_eq_norm,eq,mark,norm_indicatorConstLp_top hn,norm_one]

theorem nonseparable : ¬ SeparableSpace Hi := by
  intro hs
  let U := fun t => Metric.ball (bar ∞ t) (1/2)
  have hd : (Ioo (0:ℝ) 1).PairwiseDisjoint U := by
    rw [Set.pairwiseDisjoint_iff]
    rintro a ha b hb ⟨x,hx,hy⟩
    have ha' := Metric.mem_ball.mp hx
    have hb' := Metric.mem_ball.mp hy
    rcases lt_trichotomy a b with h|h|h
    · exfalso
      linarith [distance ha hb h,dist_triangle_left (bar ∞ b) (bar ∞ a) x]
    · exact h
    · exfalso
      linarith [distance hb ha h,dist_triangle_left (bar ∞ a) (bar ∞ b) x]
  have hz := (hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun _ _ => Metric.nonempty_ball.mpr (by positivity))).measure_zero volume
  simp [Real.volume_Ioo] at hz

def orbit := (Limit.orbitMap common.hi left).range
def M := orbit.topologicalClosure

theorem powers_in (k : ℕ) : (common.hi^k) left ∈ orbit :=
  ⟨X^k,by change aeval common.hi (X^k) left = _;rw [map_pow,aeval_X]⟩

theorem orbit_subspace : left ∈ M ∧ IsClosed (M : Set Hi) ∧
    MapsTo common.hi (M : Set Hi) M ∧ IsSeparable (M : Set Hi) ∧ M ≠ ⊤ ∧
    Dense (Set.range (WeakEndpoint.weakOrbit B common.hi left)) := by
  have hm : MapsTo common.hi (orbit : Set Hi) orbit := by
    rintro _ ⟨p,rfl⟩
    exact ⟨X*p,by change aeval common.hi (X*p) left = common.hi (aeval common.hi p left)
                  rw [map_mul,aeval_X,mul_apply_eq_comp]⟩
  let L := Submodule.span ℂ (range (fun k : ℕ => (common.hi^k) left))
  have hs : IsSeparable (L : Set Hi) := (Set.countable_range _).isSeparable.span
  have hsub : (orbit : Set Hi) ⊆ L := by
    rintro _ ⟨p,rfl⟩
    change aeval common.hi p left ∈ L
    rw [aeval_eq_sum_range,sum_apply]
    exact L.sum_mem fun i _ => by
      rw [smul_apply]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have sep : IsSeparable (M : Set Hi) := (hs.mono hsub).closure
  refine ⟨orbit.le_topologicalClosure (by simpa using powers_in 0),
    orbit.isClosed_topologicalClosure,hm.closure common.hi.continuous,sep,?_,
    PositiveOrbit.endpoint_dense_orbit _ common.hhi common.nhi left left_ne⟩
  intro e
  exact nonseparable ((show Dense (M : Set Hi) by simp [e]).isSeparable_iff.mp sep)

theorem integral_contrast (g : Lo) (hg : g ≠ 0) :
    (∀ n : ℕ, ∃ k ≥ n, B ((common.hi^k) left) g ≠ 0) ∧
    ∀ ε : ℂ, ε ≠ 0 →
       (Growth.Eigenvalues (Growth.perturbC common.hi left (B.flip g) ε)).Infinite :=
  ⟨tests.moments _ left_ne _ hg,fun _ he => ((fastResponse _ left_ne g hg).1 _ he).1⟩

theorem missed (h : Hi) (hh : h ∉ M) :
    ∃ l : Hi →L[ℂ] ℂ, l h = 1 ∧ (∀ v ∈ M, l v = 0) ∧
      (∀ k : ℕ, l ((common.hi^k) left) = 0) ∧
      (∀ g : Lo, l ≠ B.flip g) ∧
      (∀ z : ℂ, Transform.F common.hi left l z = 0) ∧
      ∀ ε z : ℂ, z ≠ 0 → z ∉ spectrum ℂ (Growth.perturbC common.hi left l ε) := by
  let := space_nontrivial ∞
  let : IsClosed (M : Set Hi) := orbit_subspace.2.1
  have hz : M.mkQL h ≠ 0 := by simpa [Submodule.mkQL_apply] using hh
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ (M.mkQL h) (norm_ne_zero_iff.mpr hz)
  let r := (‖M.mkQL h‖ : ℂ)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast norm_ne_zero_iff.mpr hz
  let l := r⁻¹ • g.comp M.mkQL
  have hl : l h = 1 := by
    change r⁻¹ * g (M.mkQL h) = 1
    rw [hg]; exact inv_mul_cancel₀ hr
  have zero (v : Hi) (hv : v ∈ M) : l v = 0 := by
    have q : M.mkQL v = 0 := by simpa [Submodule.mkQL_apply] using hv
    change r⁻¹ * g (M.mkQL v) = 0
    rw [q,map_zero,mul_zero]
  have moments (k : ℕ) := zero _ (orbit.le_topologicalClosure (powers_in k))
  have spec : spectralRadius ℂ common.hi = 0 := Decay.spectralRadius_eq_zero _ (endpoint.decay (W := common) acts)
  refine ⟨l,hl,zero,moments,?_,?_,fun ε _ hne => Growth.invisible spec _ l moments ε hne⟩
  · intro y hly
    rw [hly] at hl moments
    by_cases hy : y = 0
    · simp [hy] at hl
    obtain ⟨k,_,hnev⟩ := (integral_contrast y hy).1 0
    exact hnev (moments k)
  · intro z
    have e := Transform.expansion common.hi left l spec z
    simp only [moments,mul_zero] at e
    exact e.unique hasSum_zero

namespace LogPair
open Rearrange.Example Real

theorem truncated {η : ℝ} (hη : η ∈ Ioc (0:ℝ) 1) :
    (∫ t in Ioc 0 η, f t * g t) = 2 / √(L η) := by
  have hc : ContinuousOn primitive (Icc 0 η) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x
      apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
      apply continuousWithinAt_Ioi_iff_Ici.mp
      have he := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp growthL)
      rw [ContinuousWithinAt,show primitive 0 = 0 by simp [primitive]]
      exact he.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht;exact (ite_eq_left ht).symm)
    exact (derivP ⟨e,hx.2.trans hη.2⟩).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) η) := derivP ⟨hx.1,hx.2.le.trans hη.2⟩
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (by
    intro x hx
    have hl := Lpos ⟨hx.1,hx.2.le.trans hη.2⟩
    have hp := hx.1
    unfold f g
    positivity)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hη.1.le).mpr hi
  rw [← intervalIntegral.integral_of_le hη.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.1.le hc hd hi']
  simp [primitive,hη.1]

theorem cutoff {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ioc 0 (exp (-r)), f t * g t) = 2 / √(2+r) := by
  rw [truncated ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩,L,log_exp,sub_neg_eq_add]

theorem values :
    (∫ t in Ioc 0 (exp (-14)), f t * g t) = 1/2 ∧
    (∫ t in Ioc 0 (exp (-62)), f t * g t) = 1/4 := by
  rw [cutoff (by norm_num : (0:ℝ) ≤ 14),cutoff (by norm_num : (0:ℝ) ≤ 62),
      show (2+14:ℝ) = 4^2 by norm_num,show (2+62:ℝ) = 8^2 by norm_num,
      sqrt_sq (by norm_num : (0:ℝ) ≤ 4),sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]
  norm_num

theorem no_exponents (p q : ℝ≥0∞) [p.HolderConjugate q] :
    ¬ (MemLp (asLo fi : ℝ → ℂ) p μ ∧ MemLp (asLo gi : ℝ → ℂ) q μ) := by
  rintro ⟨hf,hg⟩
  by_cases hp : 2 ≤ p
  · exact not_square (hf.mono_exponent hp)
  have he : p⁻¹ + q⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
  have hq : 2 < q := by
    by_contra! hq
    have hlt : (2:ℝ≥0∞)⁻¹ + 2⁻¹ < p⁻¹ + q⁻¹ := calc
      _ < p⁻¹ + 2⁻¹ := (ENNReal.add_lt_add_iff_right (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ∞)).mpr
        (ENNReal.inv_lt_inv.mpr (lt_of_not_ge hp))
      _ ≤ _ := add_le_add le_rfl (ENNReal.inv_le_inv.mpr hq)
    rw [he,ENNReal.inv_two_add_inv_two] at hlt
    exact lt_irrefl _ hlt
  by_cases hi : q = ∞
  · exact above (q := 3) (by norm_num) (hg.mono_exponent (by rw [hi];exact le_top))
  have hqr : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hi hq
  exact above hqr (by rw [ENNReal.ofReal_toReal hi];exact hg)

end LogPair

namespace Fast
open PositiveMatrixTower PositiveCompanion
theorem sizes : dim 0 = 1 ∧ dim 1 = 4 ∧ dim 2 = 21 := by decide

theorem seventh {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Op (Space p))
    (ht : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1) :
    8 * PositiveSchedule.delta 1 ≤ Real.exp (-9261) ∧
    (∀ k : ℕ, 4 ≤ k → ‖T^k‖ ≤ Real.exp (-9261)) ∧
    ‖T^7‖ ≤ Real.exp (-343) := by
  let := space_nontrivial p
  have ha := PositiveSchedule.rapid_budget 1
  have hb := rapid_power T ht hn 1
  rw [show (1:ℕ)+1=2 by decide,sizes.2.1,sizes.2.2] at ha hb
  norm_num at ha hb
  have hall (k : ℕ) (hk : 4 ≤ k) : ‖T^k‖ ≤ Real.exp (-9261) := by
    have h := (norm_pow_le T (k-4)).trans (pow_le_one₀ (norm_nonneg T) hn)
    calc
      ‖T^k‖ = ‖T^4*T^(k-4)‖ := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ ≤ ‖T^4‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)
      _ ≤ _ := hb
  exact ⟨by linarith,hall,(hall 7 (by decide)).trans (Real.exp_le_exp.mpr (by norm_num))⟩
end Fast

namespace Circles
def Q : ℂ[X] := X * (X-C 8) * (X+C 10) * (X-C (14*Complex.I))

theorem roots (z : ℂ) :
    Q.eval z = 0 ↔ z = 0 ∨ z = 8 ∨ z = -10 ∨ z = 14*Complex.I := by
  simp [Q,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]

theorem moduli {z : ℂ} (h : Q.eval z = 0) :
    ‖z‖ = 0 ∨ ‖z‖ = 8 ∨ ‖z‖ = 10 ∨ ‖z‖ = 14 := by
  rcases (roots z).mp h with rfl|rfl|rfl|rfl <;> norm_num [norm_mul]

theorem degree : Q.natDegree ≤ 4 := by
  unfold Q
  compute_degree!

theorem distance {z b : ℂ} (hz : ‖z‖ = 12 ∨ ‖z‖ = 16) (hb : Q.eval b = 0) :
    2 ≤ ‖z-b‖ := by
  have h := abs_le.mp (abs_norm_sub_norm_le z b)
  have hd := Worked.grid.2.2 ‖b‖ (moduli hb)
  rcases hd with ⟨h₁|h₁,h₂⟩ <;> rcases hz with hz|hz <;> linarith

theorem safe {z : ℂ} (h : ‖z‖ = 12 ∨ ‖z‖ = 16) : Q.eval z ≠ 0 := by
  intro hz
  have hh := distance h hz
  norm_num at hh

theorem excluded (r : ℝ) (h : r = 8 ∨ r = 10 ∨ r = 14) :
    ∃ b, Q.eval b = 0 ∧ ‖b‖ = r := by
  rcases h with rfl|rfl|rfl
  · exact ⟨8,(roots _).mpr (Or.inr (Or.inl rfl)),by norm_num⟩
  · exact ⟨-10,(roots _).mpr (Or.inr (Or.inr (Or.inl rfl))),by norm_num⟩
  · exact ⟨14*Complex.I,(roots _).mpr (Or.inr (Or.inr (Or.inr rfl))),by norm_num [norm_mul]⟩

theorem productBound {s N : ℝ} (hn : 1 ≤ N) {z w b : ℂ}
    (hw : ‖w‖ = s) (hz : ‖z‖ ≤ 2*s) (hb : s/(4*N) ≤ |‖z‖-‖b‖|) :
    ‖w-b‖ ≤ 20*N*‖z-b‖ := by
  have hN : 0 < N := by linarith
  apply Worked.factor_bound s N _ _ hn (norm_nonneg _)
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 4*N)).mp (hb.trans (abs_norm_sub_norm_le z b))
  · linarith [norm_sub_le w z,
      norm_sub_le w b, norm_sub_le z b, dist_triangle w z b, dist_eq_norm w z,
      dist_eq_norm w b, dist_eq_norm z b]
end Circles

end Paper

#print axioms Paper.acts
#print axioms Paper.tests
#print axioms Paper.fastResponse
#print axioms Paper.bar_ae
#print axioms Paper.length
#print axioms Paper.pos_measure
#print axioms Paper.bar_norm
#print axioms Paper.width_mem
#print axioms Paper.heights
#print axioms Paper.all_finite
#print axioms Paper.pair_bar
#print axioms Paper.weak_zero
#print axioms Paper.left_ne
#print axioms Paper.later
#print axioms Paper.finite_tests
#print axioms Paper.fifth_L2
#print axioms Paper.simultaneous_halves
#print axioms Paper.distance
#print axioms Paper.nonseparable
#print axioms Paper.powers_in
#print axioms Paper.orbit_subspace
#print axioms Paper.integral_contrast
#print axioms Paper.missed
#print axioms Paper.LogPair.truncated
#print axioms Paper.LogPair.cutoff
#print axioms Paper.LogPair.values
#print axioms Paper.LogPair.no_exponents
#print axioms Paper.Fast.sizes
#print axioms Paper.Fast.seventh
#print axioms Paper.Circles.roots
#print axioms Paper.Circles.moduli
#print axioms Paper.Circles.degree
#print axioms Paper.Circles.distance
#print axioms Paper.Circles.safe
#print axioms Paper.Circles.excluded
#print axioms Paper.Circles.productBound
