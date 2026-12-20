module
public import ReciprocalProduct
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Correction
variable {p : Two} {a J : ℕ} {β : ℝ}

/-- The input p is P-1. -/
def log1 (z : ℂ) := Complex.log (1+z)
def xi (p : Two) (J : ℕ) := cut log1 p J
def logs (p : Two) (s v : ℂ) := log1 (fibre p s v)

theorem log1_zero : log1 0 = 0 := by simp [log1]
theorem log1_hol : AnalyticAt ℂ log1 0 := by
  have h : Differentiable ℂ (fun z : ℂ => 1+z) := by fun_prop
  apply DifferentiableOn.analyticAt (s := {z : ℂ | 1 + z ∈ Complex.slitPlane})
  · exact fun z hz => ((h z).clog hz).differentiableWithinAt
  · exact (h 0).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by simp))

theorem xi_zero (p : Two) (J : ℕ) : (xi p J).coeff 0 = 0 :=
  cut_zero log1_zero p J

theorem xi_graded (hp : graded a p) (J : ℕ) : graded a (xi p J) := hp.cut log1 J

theorem family_eq (hz : p.coeff 0 = 0) (J l : ℕ) :
    family (logs p) J l = fun s => (row Complex.exp (xi p J) l).eval s := by
  funext s
  rw [row,approx_jet (Complex.differentiable_exp.analyticAt _) (xi_zero _ _) s
    (Nat.lt_succ_self _),xi,cut_agrees log1_hol hz]
  rfl

theorem matching (hz : p.coeff 0 = 0) {l : ℕ} (hl : l ≤ J) :
    row Complex.exp (xi p J) l = (1+p).coeff l := by
  apply Polynomial.funext
  intro s
  let g := fibre p s
  let u := fibre (xi p J) s
  let v := logs p s
  have g0 : g 0 = 0 := by unfold g;rw [origin,hz,eval_zero]
  have hg : AnalyticAt ℂ g 0 := (entire p s).analyticAt _
  have hv : AnalyticAt ℂ v 0 := log1_hol.comp_of_eq hg g0
  have hu : AnalyticAt ℂ u 0 := (entire _ _).analyticAt _
  have u0 : u 0 = 0 := by unfold u;rw [origin,xi_zero,eval_zero]
  have v0 : v 0 = 0 := by change log1 (g 0) = 0;rw [g0,log1_zero]
  have E : ∀ i < J+1, coeffAt u i = coeffAt v i := by
    intro i hi
    unfold u
    rw [jet,xi,cut,segment_coeff,ite_eq_left (Nat.le_of_lt_succ hi),row,
      approx_jet log1_hol hz s (Nat.lt_succ_self _)]
    rfl
  obtain ⟨c,hc,he⟩ := (vanish hu hv).mp E
  obtain ⟨b,hb,hb'⟩ := exp_factor
  have hd := hu.fun_sub hv
  have zero : u 0 - v 0 = 0 := by rw [u0,v0,sub_zero]
  have ht : Tendsto (fun z => u z - v z) (𝓝 0) (𝓝 0) := by
    simpa only [zero] using hd.continuousAt.tendsto
  have ne : ∀ᶠ z in 𝓝 (0:ℂ), 1 + g z ≠ 0 :=
    (continuousAt_const.add hg.continuousAt).eventually_ne (by simp [g0])
  rw [row,approx_jet (Complex.differentiable_exp.analyticAt _) (xi_zero _ _) s
    (Nat.lt_succ_self _),← jet]
  apply (vanish (n := J+1) hu.cexp ((entire _ _).analyticAt _)).mpr _ l
    (Nat.lt_succ_of_le hl)
  refine ⟨fun z => Complex.exp (v z) * c z * b (u z-v z),
    (hv.cexp.mul hc).mul (hb.comp_of_eq hd zero),?_⟩
  filter_upwards [ne,he,ht.eventually hb'] with z hn hc' hx
  have ev' : Complex.exp (v z) = fibre (1+p) s z := by
    change Complex.exp (Complex.log (1 + g z)) = ev s z (1+p)
    rw [Complex.exp_log hn,map_add,map_one]
    rfl
  have E' : Complex.exp (u z) = Complex.exp (u z-v z) * Complex.exp (v z) := by
    rw [← Complex.exp_add,sub_add_cancel]
  change Complex.exp (u z) - _ = _
  rw [← ev',E',← sub_one_mul,hx,hc']
  ring

theorem nonzero_cut (hz : p.coeff 0 = 0) (hn : p ≠ 0) (hJ : p.natDegree ≤ J) :
    xi p J ≠ 0 := by
  intro e
  have h0 : p.natDegree ≠ 0 := by
    intro h
    have hne : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
    exact hne (by rw [h,hz])
  have h := matching hz hJ
  rw [e,coeff_add,coeff_one,ite_eq_right h0,zero_add] at h
  apply leadingCoeff_ne_zero.mpr hn
  change p.coeff p.natDegree = 0
  rw [← h,row,approx]
  simp only [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · simp [hi,coeff_C,h0]
  · simp [zero_pow hi]

theorem fibre_cont (p : Two) : Continuous (fun z : ℂ × ℂ => fibre p z.1 z.2) := by
  have e (s v) : fibre p s v =
      ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i).eval s * v^i :=
    eval₂_eq_sum_range' (evalRingHom s) (Nat.lt_succ_self _) v
  simp_rw [e]
  exact continuous_finsetSum _ (fun i _ =>
    ((p.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow _))

/-- Compactness turns the bound at s=0 into one uniform disk.
It suffices that the values of 1+p avoid the logarithmic cut. -/
theorem log_disk (p : Two) (r : ℝ)
    (h : ∀ v ∈ closedBall (0:ℂ) r, ‖fibre p 0 v‖ < 1) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      (∀ s ∈ sphere (0:ℂ) R, DiffContOnCl ℂ (logs p s) (ball 0 r)) ∧
      ∀ s ∈ sphere (0:ℂ) R, ∀ v ∈ sphere (0:ℂ) r, ‖logs p s v‖ ≤ M := by
  let U := {z : ℂ × ℂ | 1 + fibre p z.1 z.2 ∈ Complex.slitPlane}
  have ho : IsOpen U := Complex.isOpen_slitPlane.preimage
    (continuous_const.add (fibre_cont p))
  have hx : ({0} : Set ℂ) ×ˢ closedBall 0 r ⊆ U := by
    rintro ⟨s,v⟩ ⟨hs,hv⟩
    change s = 0 at hs
    subst s
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (h v hv))).1]
  obtain ⟨u,v,hu,_,hs,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) ho hx
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hs (Set.mem_singleton _)))
  have hgood : closedBall (0:ℂ) R ×ˢ closedBall (0:ℂ) r ⊆ U :=
    fun z hz => hsub ⟨sub hz.1,hv hz.2⟩
  have ct : ContinuousOn (fun z : ℂ × ℂ => logs p z.1 z.2)
      (closedBall 0 R ×ˢ closedBall 0 r) := by
    intro z hz
    exact ((continuous_const.add (fibre_cont p)).continuousAt.clog (hgood hz)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn ct
  refine ⟨R,max 0 M,hR,le_max_left _ _,?_,?_⟩
  · intro s hs
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have ht : (s,z) ∈ U := hgood ⟨sphere_subset_closedBall hs,closure_ball_subset_closedBall hz⟩
    exact ((differentiableAt_const _ |>.add (entire p s z)).clog ht).differentiableWithinAt
  · intro s hs z hz
    exact (hM (s,z) ⟨sphere_subset_closedBall hs,sphere_subset_closedBall hz⟩).trans (le_max_right _ _)

theorem uniform (hβ : 0 < β) (hz : p.coeff 0 = 0)
    (h : ∀ v ∈ closedBall (0:ℂ) (4/β), ‖fibre p 0 v‖ < 1) :
    ∃ R C₁ : ℝ, 0 < R ∧ 0 < C₁ ∧ ∀ J l k,
      ‖array (xi p J) (l,k)‖ ≤ C₁ * (β/2)^l / R^k := by
  obtain ⟨R,M,hR,hM,hol,bd⟩ := log_disk p (4/β) h
  refine ⟨R,Real.exp (M*2),hR,Real.exp_pos _,?_⟩
  intro J l k
  have ht (j) : DiffContOnCl ℂ (family (logs p) J j) (ball 0 R) := by
    rw [family_eq hz]
    exact (Polynomial.differentiable _).diffContOnCl
  have he := cauchy_envelope hβ hR hM (logs p) hol bd J ht l k
  rw [family_eq hz,poly_coeff] at he
  exact he

/-- For the two distinguished positions the constant slice of P-1
is (δ v)^h/2, with δ = β/32 and h = D-1. -/
theorem slice {h : ℕ} (hβ : 0 < β)
    (hs : ∀ v, fibre p 0 v = (((β/32:ℝ):ℂ)*v)^h / 2) :
    p ≠ 0 ∧ ∀ v ∈ closedBall (0:ℂ) (4/β), ‖fibre p 0 v‖ < 1 := by
  constructor
  · intro e
    have h1 := hs 1
    have ne : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    rw [e,fibre,map_zero] at h1
    push_cast at h1
    exact (div_ne_zero (pow_ne_zero h (mul_ne_zero (div_ne_zero ne (by norm_num))
      one_ne_zero)) (by norm_num)) h1.symm
  · intro v hv
    have hle : ‖v‖ ≤ 4/β := by simpa using mem_closedBall.mp hv
    have le : ‖((β/32:ℝ):ℂ)*v‖ ≤ 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ β/32)).trans
        (by field_simp;linarith)
    rw [hs,norm_div,norm_pow,Complex.norm_ofNat]
    have he := pow_le_one₀ (norm_nonneg _) le (n := h)
    linarith

theorem exact_bump (p : Two) (d : ℕ) (η ρ z : ℂ) :
    Placement.bump (Placement.polys p.coeff) p.natDegree η ρ d z =
    substAt p (η*ρ^d) d z := by
  rw [bump_eq]
  have ht : segment p.coeff p.natDegree = p := p.as_sum_range_C_mul_X_pow.symm
  rw [ht]

theorem bump_inputs (hz : p.coeff 0 = 0) (hn : p ≠ 0) (hJ : p.natDegree ≤ J) :
    (xi p J).coeff 0 = 0 ∧ (xi p J).coeff (xi p J).natDegree ≠ 0 ∧
    0 < (xi p J).natDegree := by
  have he : (xi p J).coeff (xi p J).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (nonzero_cut hz hn hJ)
  exact ⟨xi_zero _ _,he,Nat.pos_of_ne_zero (fun h => he (by rw [h,xi_zero]))⟩

/-- Build the polynomial required by the scheduling interface.
The result holds pointwise, including at the removable origin. -/
def update (u : ℂ[X]) (q : Two) (a d : ℕ) (η ρ : ℝ) :=
  u + diag q a d (q.natDegree+1) ((η * ρ^d : ℝ):ℂ)

theorem update_eq (u : ℂ[X]) {q : Two} (hq : graded a q)
    {d : ℕ} (hd : a < d) (η ρ : ℝ) (z : ℂ) :
    (update u q a d η ρ).eval z = u.eval z +
      Placement.bump (Placement.polys q.coeff) q.natDegree η ρ d z := by
  rw [update,eval_add,eval_diag hq hd _ (Nat.lt_succ_self _),exact_bump]
  push_cast
  rfl

def negDet (Ω : ℂ → ℂ) (u : ℂ[X]) (z : ℂ) := -(Ω z * Complex.exp (u.eval z))

theorem update_det (Ω : ℂ → ℂ) (u : ℂ[X]) {q : Two} (hq : graded a q)
    {d : ℕ} (hd : a < d) (η ρ : ℝ) :
    negDet Ω (update u q a d η ρ) =
    newFun (negDet Ω u) q ((η*ρ^d:ℝ):ℂ) d := by
  funext z
  rw [negDet,newFun,negDet,update,eval_add,eval_diag hq hd _ (Nat.lt_succ_self _),Complex.exp_add]
  ring

theorem negDet_entire {Ω : ℂ → ℂ} (hΩ : Differentiable ℂ Ω) (u : ℂ[X]) :
    Differentiable ℂ (negDet Ω u) :=
  (hΩ.mul (Complex.differentiable_exp.comp (Polynomial.differentiable u))).neg

/-- The initial moments survive for any admissible choice of the
scalars. The new coefficients are exactly the finite convolution. -/
theorem update_moments {Ω : ℂ → ℂ} (hΩ : Differentiable ℂ Ω)
    (u : ℂ[X]) (hp : graded a p) {d : ℕ} (hd : a < d) (η ρ : ℝ) (J : ℕ) :
    let q := xi p J
    let g := negDet Ω (update u q a d η ρ)
    (∀ n, n+a < d → coeffAt g n = coeffAt (negDet Ω u) n) ∧
    ∀ j i, coeffAt g (j*d+i+1) / (↑(η * ρ^d) : ℂ)^j =
      ∑ z ∈ window a d j i, raw (array q) (coeffAt (negDet Ω u)) η ρ d j i z := by
  dsimp only
  rw [update_det Ω u (xi_graded hp J) hd]
  exact ⟨fun n hn => preserve (negDet_entire hΩ u) (xi_graded hp J) (xi_zero p J) hd _ hn,
    scaled_coeff (negDet_entire hΩ u) (xi_graded hp J) (xi_zero p J) hd η ρ⟩

end Bands
end TQ
end
