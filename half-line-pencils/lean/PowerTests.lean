module
public import ShiftCyclic
public import MatchingEndpoint
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace MatchSpace
open Orbit


open Shift Separation

variable {p n : ℕ} {l a : ℕ → ℝ} {w : Shift.Space} {x : ℕ → ℂ} {b C : ℝ}

def gain (l : ℕ → ℝ) (p n i : ℕ) := mass l p i n / mass l p i 0

theorem gain_pos (hl : ∀ i, 0 < l i) (p n i) : 0 < gain l p n i :=
  div_pos (pre_pos hl _ _ _) (pre_pos hl _ _ _)

/-- At least one boundary per p successive weights. -/
theorem gain_limit (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (hn : p ≤ n) : Tendsto (gain l p n) atTop (𝓝 0) := by
  have e (i) : gain l p n i = kernel l p 0 i n * gain l p n 0 := by
    have a := pre_pos hl p 0 0
    have d := pre_pos hl p 0 n
    have c := pre_pos hl p 0 i
    rw [kernel,gain,gain,show mass l p i n = mass l p 0 (i+n) by simp [mass],
      show mass l p i 0 = mass l p 0 i by simp [mass]]
    field_simp
  have h : Tendsto (fun i => kernel l p 0 i n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [cross_bound hl hd hp 0 n (ε/2) (half_pos he)] with i hi
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (kernel_pos hl _ _ _ _)]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply hi
    apply lt_of_lt_of_le _ (Nat.div_le_div_right (Nat.add_le_add_left hn (0+i)))
    rw [Nat.add_div_right _ hp]
    exact Nat.lt_succ_self _
  simpa only [zero_mul] using (h.mul_const (gain l p n 0)).congr'
    (Eventually.of_forall fun i => (e i).symm)

def moment (l : ℕ → ℝ) (p n m : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ Finset.range m, x i * (gain l p n i : ℂ) * y (i+n)

def response (l : ℕ → ℝ) (p n : ℕ) (x y : ℕ → ℂ) :=
  limUnder atTop (fun m => moment l p n m x y)

theorem Action.response_eq {T : Op (Ambient w)} (ht : Action l p T)
    (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0)) (hp : 0 < p)
    (h : Bound w x C) (φ : Ambient w →L[ℂ] ℂ) (hf : ∀ i, φ (unit w i) = w i)
    (hn : p ≤ n) :
    Tendsto (fun m => moment l p n m x w) atTop (𝓝 (φ ((T^n) (vector h)))) := by
  have lim := ht.smooth_limit hl hd hp h
  have cv : Tendsto (fun m => (T^n) (trunc w x m)) atTop (𝓝 ((T^n) (vector h))) := by
    have h' := ((T^(n-p)).continuous.tendsto _).comp lim
    simpa only [Function.comp_def,← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel hn] using h'
  apply ((φ.continuous.tendsto _).comp cv).congr'
  filter_upwards with m
  simp only [Function.comp_def,trunc,map_sum,map_smul,ht.power hl,hf,smul_eq_mul,moment,
    gain,mul_assoc]

theorem response_limit (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0)) (hp : 0 < p)
    (h : Bound w x C) (hn : p ≤ n) :
    Tendsto (fun m => moment l p n m x w) atTop (𝓝 (response l p n x w)) := by
  obtain ⟨T,ht⟩ := build w hl hd hp
  obtain ⟨φ,_,hf,_⟩ := pairing w
  have cv := ht.response_eq hl hd hp h φ hf hn
  rw [response,cv.limUnder_eq]
  exact cv

/-- A single nonzero late coordinate of the row suffices. -/
theorem detected (hp : 0 < p) (ha : Profile a) (hb : 0 < b)
    (hl : ∀ i, 0 < l i) (e : l =ᶠ[atTop] weight a b) (h : Bound w x C)
    {i j : ℕ} (hi : x i ≠ 0) (hj : w j ≠ 0) (gap : i+p ≤ j) :
    ∃ n ≥ p, response l p n x w ≠ 0 := by
  classical
  have hw : w ≠ 0 := fun z => hj (by rw [z]; rfl)
  have hd := (ha.limit b).congr' e.symm
  obtain ⟨T,ht⟩ := build w hl hd hp
  obtain ⟨φ,_,hf,_⟩ := pairing w
  have hex : ∃ s, x s ≠ 0 := ⟨i,hi⟩
  let s := Nat.find hex
  have hs : x s ≠ 0 := Nat.find_spec hex
  have hz : ∀ k < s, x k = 0 := fun k hk => not_ne_iff.mp (Nat.find_min hex hk)
  have le : s ≤ i := Nat.find_min' hex hi
  by_contra! bad
  have all (n) (hn : p ≤ n) : φ ((T^n) (vector h)) = 0 :=
    (ht.response_eq hl hd hp h φ hf hn).limUnder_eq.symm.trans (bad n hn)
  have vanish := ht.vanish hl (profile_small hp ha hb hl e s) hw h hs hz
    (ht.smooth_limit hl hd hp h) φ all (j-s) (by omega)
  rw [hf,Nat.add_sub_of_le (by omega)] at vanish
  exact hj vanish


variable {K : Type*} [TopologicalSpace K] {X : K → ℕ → ℂ} {Y : K → Shift.Space}

theorem continuous_response (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (hn : p ≤ n) (hC : 0 ≤ C)
    (hx : ∀ i, Continuous fun z => X z i) (hy : ∀ i, Continuous fun z => Y z i)
    (h : ∀ z, Bound (Y z) (X z) C) :
    Continuous fun z => response l p n (X z) (Y z) := by
  have cont (m : ℕ) : Continuous (fun z => moment l p n m (X z) (Y z)) := by
    unfold moment
    fun_prop
  have cv : TendstoUniformly (fun m z => moment l p n m (X z) (Y z))
      (fun z => response l p n (X z) (Y z)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    let δ := ε/(C+1)
    have hd' : 0 < δ := div_pos he (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((gain_limit hl hd hp hn).eventually_lt_const hd')
    filter_upwards [eventually_ge_atTop N] with m hm z
    have cost : δ * C < ε := by
      unfold δ
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith
    apply lt_of_le_of_lt _ cost
    apply le_of_tendsto ((response_limit hl hd hp (h z) hn).dist
      (tendsto_const_nhds (x := moment l p n m (X z) (Y z))))
    filter_upwards [eventually_ge_atTop m] with r hr
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [dist_eq_norm,moment,moment,Finset.sum_range_add,add_sub_cancel_left]
    apply (norm_sum_le _ _).trans
    have hi : Function.Injective (fun j => j+n) := fun _ _ e => Nat.add_right_cancel e
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (part (f := fun k => ‖X z k‖ * ‖Y z (k+n)‖) (fun k => by positivity)
        (h z _ hi) m u) hd'.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (gain_pos hl _ _ _),mul_comm ‖X z _‖,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hN _ (by omega)).le (by positivity)
  exact cv.continuous (Frequently.of_forall cont)

theorem choose_phase {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℂ, ‖c‖ * r ≤ 1 ∧ 0 < (c*z).re := by
  refine ⟨phase z / (r:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
    exact phase_le _
  · rw [div_mul_eq_mul_div,phase_mul,← Complex.ofReal_div,Complex.ofReal_re]
    exact div_pos (norm_pos_iff.mpr hz) hr


/-- Uniform monomial separation in shift coordinates. D n may be any
positive upper bound on the endpoint norm of the nth power after
conjugation. Only a coordinate gap, not pointwise separation, is assumed. -/
theorem finite_powers [CompactSpace K] (hp : 0 < p) (ha : Profile a) (hb : 0 < b)
    (hl : ∀ i, 0 < l i) (e : l =ᶠ[atTop] weight a b) (hC : 0 ≤ C)
    (hx : ∀ i, Continuous fun z => X z i) (hy : ∀ i, Continuous fun z => Y z i)
    (h : ∀ z, Bound (Y z) (X z) C)
    (gap : ∀ z, ∃ i j, X z i ≠ 0 ∧ Y z j ≠ 0 ∧ i+p ≤ j)
    (D : ℕ → ℝ) (hD : ∀ n, 0 < D n) :
    ∃ (test : Finset (ℕ × ℂ)) (μ : ℝ), 0 < μ ∧
      (∀ q ∈ test, p ≤ q.1 ∧ ‖q.2‖ * D q.1 ≤ 1) ∧
      ∀ z, ∃ q ∈ test, μ ≤ (q.2 * response l p q.1 (X z) (Y z)).re := by
  classical
  let I := {q : ℕ × ℂ // p ≤ q.1 ∧ ‖q.2‖ * D q.1 ≤ 1}
  let U : (I × {r : ℝ // 0 < r}) → Set K :=
    fun i => {z | i.2.val < (i.1.val.2 * response l p i.1.val.1 (X z) (Y z)).re}
  have ho (i) : IsOpen (U i) := by
    have c := continuous_response hl ((ha.limit b).congr' e.symm) hp i.1.property.1 hC hx hy h
    exact isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_const.mul c))
  have cover : (Set.univ : Set K) ⊆ ⋃ i, U i := by
    intro z _
    obtain ⟨i,j,hi,hj,hij⟩ := gap z
    obtain ⟨n,hn,det⟩ := detected hp ha hb hl e (h z) hi hj hij
    obtain ⟨c,hc,ht⟩ := choose_phase det (hD n)
    exact Set.mem_iUnion.mpr ⟨(⟨(n,c),hn,hc⟩,⟨_,half_pos ht⟩),half_lt_self ht⟩
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover U ho cover
  have low : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ f, r ≤ i.2.val := by
    rcases f.eq_empty_or_nonempty with h | h
    · exact ⟨1,zero_lt_one,by simp [h]⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image f (fun j => j.2.val) h
    exact ⟨i.2.val,i.2.property,hi⟩
  obtain ⟨μ,hμ,hlo⟩ := low
  refine ⟨f.image (fun i => i.1.val),μ,hμ,?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact i.1.property
  · intro z
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hf (Set.mem_univ z))
    obtain ⟨hif,hh⟩ := Set.mem_iUnion.mp hi
    exact ⟨i.1.val,Finset.mem_image.mpr ⟨i,hif,rfl⟩,(hlo _ hif).trans (le_of_lt hh)⟩

end MatchSpace
end TQ
end
