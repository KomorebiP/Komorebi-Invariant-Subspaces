module
public import Shift
public import Similarity
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Realization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {G : ℂ → ℂ}

theorem geometric {w s : ℂ} (hw : w ∈ resolventSet ℂ A)
    (y : E) (hy : (A + s • φ.smulRight x) y = w • y) :
    y = (s * φ y) • (resolvent A w x) := by
  have e := (resolvent_actions A hw y).2
  change A y + s • (φ y • x) = w • y at hy
  rw [smul_smul] at hy
  rw [← map_smul,eq_sub_of_add_eq' hy]
  exact e.symm

variable [CompleteSpace E]

theorem simple (ha : spectralRadius ℂ A = 0) (hd : det A x φ = G)
    (hg : Differentiable ℂ G) {w s : ℂ} (hw : w ≠ 0) (hs : s ≠ 0)
    (hv : G w⁻¹ = (s-1)/s) (hn : deriv G w⁻¹ ≠ 0) :
    w ∈ SimpleSet A x φ s := by
  have hm : w ∈ spectrum ℂ (A + s • φ.smulRight x) := by
    rw [spectral_test A x φ ha hw,hd,hv]
    field_simp
    ring
  have he : scalarD A x φ s =ᶠ[𝓝 w] (fun u => 1-s + s * G u⁻¹) := by
    filter_upwards [eventually_ne_nhds hw] with u hu
    rw [← hd,det,Transform.value A x φ ha hu,scalarD]
    ring
  have der := ((hg w⁻¹).hasDerivAt.comp w (hasDerivAt_inv hw)).const_mul s
  have eq := ((der.const_add (1-s)).congr_of_eventuallyEq he).unique
    (scalarD_deriv A x φ s (Transform.outside A ha hw))
  have neq : φ (resolvent A w (resolvent A w x)) ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at eq
    simp [hs,hn,hw] at eq
  refine ⟨⟨hw,Transform.eigen A x φ ha hw hm⟩,?_,neq⟩
  apply order_multiplicity A x φ s hs (Transform.outside A ha hw) 0
  simpa using simple_at A x φ hs (Transform.outside A ha hw) hm neq

theorem order (ha : spectralRadius ℂ A = 0) (hd : det A x φ = G)
    {w : ℂ} (hw : w ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (ho : analyticOrderAt G w⁻¹ = ↑n) : Multiplicity (A + φ.smulRight x) w n := by
  have h : scalarD A x φ 1 =ᶠ[𝓝 w] G ∘ Inv.inv := by
    filter_upwards [eventually_ne_nhds hw] with u hu
    change 1 - 1 * φ (resolvent A u x) = G u⁻¹
    rw [← hd,det,Transform.value A x φ ha hu,one_mul]
  have hh : analyticOrderAt (scalarD A x φ 1) w = ↑n := by
    rw [analyticOrderAt_congr h,analyticOrderAt_comp_of_deriv_ne_zero
      (analyticAt_inv hw) (by rw [deriv_inv];simp [hw]),ho]
  cases n with
  | zero => contradiction
  | succ n =>
    simpa using order_multiplicity A x φ 1 one_ne_zero (Transform.outside A ha hw) n hh

/-- Conjugation preserves the whole sequence of moments and the determinant. -/
theorem transport (ha : spectralRadius ℂ A = 0) (hi : Function.Injective A)
    {y : E} {ψ : E →L[ℂ] ℂ} (U : (Op E)ˣ)
    (hy : (U : Op E) x = y) (hf : ∀ v, ψ ((U : Op E) v) = φ v) :
    let B := (U : Op E) * A * ↑U⁻¹
    spectralRadius ℂ B = 0 ∧ Function.Injective B ∧
      (∀ k : ℕ, ψ ((B^k) y) = φ ((A^k) x)) ∧ det B y ψ = det A x φ := by
  let B := (U : Op E) * A * ↑U⁻¹
  have hb : spectralRadius ℂ B = 0 := by
    unfold B spectralRadius
    rw [quasispectrum_eq_spectrum_union_zero,spectrum.units_conjugate,
      ← quasispectrum_eq_spectrum_union_zero]
    exact ha
  have hpow (k : ℕ) : ψ ((B^k) y) = φ ((A^k) x) := by
    rw [← hy,show B^k = _ from U.conj_pow A k]
    change ψ ((((U : Op E) * A^k * ↑U⁻¹) * U) x) = _
    rw [mul_assoc,Units.inv_mul,mul_one]
    exact hf _
  refine ⟨hb,?_,hpow,?_⟩
  · exact (ContinuousLinearEquiv.ofUnit U).injective.comp
      (hi.comp (ContinuousLinearEquiv.ofUnit U⁻¹).injective)
  · funext z
    have hser := Transform.expansion B y ψ hb z
    simp_rw [hpow] at hser
    exact congrArg (fun t : ℂ => 1-t) (hser.unique (Transform.expansion A x φ ha z))

/-- Choose the prescribed factors on the bounded-sequence model.
The pairing is allowed to be zero. -/
theorem realize (e : Shift.Space) (g : Shift.Space →L[ℂ] ℂ) (he : e ≠ 0) (hg : g ≠ 0)
    (hd : Differentiable ℂ G) (h0 : G 0 = 1)
    (hc : Jet.coeffAt (fun z => 1-G z) 1 = g e)
    (extra : ∃ k, Jet.coeffAt (fun z => 1-G z) (k+1) ≠ 0) :
    ∃ T : Op Shift.Space, spectralRadius ℂ T = 0 ∧ Function.Injective T ∧
      det T e g = G ∧ ∀ k, g ((T^k) e) = Jet.coeffAt (fun z => 1-G z) (k+1) := by
  obtain ⟨A,φ,hi,ha,hdet,hm⟩ := Shift.realize hd h0
  have hx : ∃ a : Shift.Space →L[ℂ] ℂ, a Shift.first ≠ 0 := by
    refine ⟨BoundedContinuousFunction.evalCLM ℂ 0,?_⟩
    change (if (0:ℕ) = 0 then (1:ℂ) else 0) ≠ 0
    simp
  have hy : ∃ a : Shift.Space →L[ℂ] ℂ, a e ≠ 0 := by
    by_contra! h
    apply he
    ext i
    exact h (BoundedContinuousFunction.evalCLM ℂ i)
  have hp : ∃ v, φ v ≠ 0 := by
    obtain ⟨k,hk⟩ := extra
    exact ⟨(A^k) Shift.first,by rw [hm];exact hk⟩
  have hq : ∃ v, g v ≠ 0 := by
    by_contra! h
    exact hg (ContinuousLinearMap.ext h)
  obtain ⟨h,v,h₁,h₂,h₃,h₄⟩ := common_parameters (coeLM ℂ) Shift.first e φ g hx hy hp hq
  have pair : φ Shift.first = g e := by simpa using (hm 0).trans hc
  obtain ⟨S,hu,hs,hf,_⟩ := align_pair Shift.first e v φ g h pair h₁ h₂ h₃ h₄
  obtain ⟨U,rfl⟩ := hu
  obtain ⟨hb,hj,hm',hd'⟩ := transport ha hi U hs hf
  exact ⟨_,hb,hj,hd'.trans hdet,fun k => (hm' k).trans (hm k)⟩

def Clusters (S : ℂ → Set ℂ) (req : Requests) :=
  ∀ l, ∃ j : ℕ → ℕ, StrictMono j ∧
    ∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, s ≠ 0 ∧ s ≠ 1) →
      ∀ᶠ n in atTop, ∀ s ∈ K, ∃ f : Fin (req.q l (j n)) → ℂ,
        Function.Injective f ∧ ∀ i, f i ∈ req.U l (j n) ∩ S s

theorem clusters {req : Requests} (ha : spectralRadius ℂ A = 0) (hd : det A x φ = G)
    (hg : Differentiable ℂ G) (hc : Scalar.Counts G req) :
    Clusters (SimpleSet A x φ) req := by
  intro l
  obtain ⟨j,hj,hit⟩ := hc l
  refine ⟨j,hj,?_⟩
  intro K hk hr
  filter_upwards [hit K hk hr] with n hn
  intro s hs
  obtain ⟨f,hf,h⟩ := hn s hs
  refine ⟨f,hf,fun i => ⟨(h i).1,simple ha hd hg ?_ (hr _ hs).1 (h i).2.1 (h i).2.2⟩⟩
  intro z
  exact req.away l (j n) (z ▸ (h i).1)

structure Result (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) : Prop where
  injective : Function.Injective A
  quasi : spectralRadius ℂ A = 0
  base : spectrum ℂ A = {0}
  zero : ∀ s : ℂ, 0 ∈ spectrum ℂ (A + s • φ.smulRight x)
  moments : ∀ i ≤ K, φ ((A^i) x) = c i
  prescribed : spectrum ℂ (A + φ.smulRight x) = insert 0 {w | μ w ≠ 0}
  multiplicities : ∀ w, μ w ≠ 0 → Multiplicity (A + φ.smulRight x) w (μ w)
  eigenspaces : ∀ w, μ w ≠ 0 → ∃ u : E, u ≠ 0 ∧ (A + φ.smulRight x) u = w • u ∧
    ∀ v, (A + φ.smulRight x) v = w • v → ∃ t : ℂ, v = t • u
  localized : Clusters (SimpleSet A x φ) req

theorem conclude [Nontrivial E] {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) {K : ℕ}
    {c : ℕ → ℂ} {req : Requests} (p : Scalar.Prescription μ K c req G)
    (ha : spectralRadius ℂ A = 0) (hi : Function.Injective A) (hd : det A x φ = G)
    (hc : ∀ k, φ ((A^k) x) = Jet.coeffAt (fun z => 1-G z) (k+1)) :
    Result A x φ μ K c req := by
  have ne (w : ℂ) (hn : μ w ≠ 0) : w ≠ 0 := fun e => hn (e.symm ▸ hm.1)
  have test (w : ℂ) (hw : w ≠ 0) : w ∈ spectrum ℂ (A + φ.smulRight x) ↔ μ w ≠ 0 := by
    simpa only [one_smul,hd,sub_self,zero_add,one_mul,p.zeros w hw] using spectral_test A x φ ha hw 1
  refine ⟨hi,ha,spectrum_base A ha,fun s => persists A x φ s ha hi,
    fun i hi' => (hc i).trans (p.moments i hi'),?_,fun w h =>
      order ha hd (ne w h) h (p.order w (ne w h)),?_,clusters ha hd p.entire p.clusters⟩
  · ext w
    by_cases h : w = 0
    · subst w; simpa using persists A x φ 1 ha hi
    · simp [h,test w h]
  · intro w hn
    have hw := ne w hn
    have spec : w ∈ spectrum ℂ (A + (1:ℂ) • φ.smulRight x) := by
      rw [one_smul]; exact (test w hw).mpr hn
    obtain ⟨u,hu,he⟩ := Transform.eigen A x φ ha hw spec
    refine ⟨u,hu,by simpa using he,?_⟩
    have eq := geometric (Transform.outside A ha hw) u he
    have nz : (1:ℂ) * φ u ≠ 0 := by
      intro h
      rw [h,zero_smul] at eq
      exact hu eq
    intro v hv
    rw [← one_smul ℂ (φ.smulRight x)] at hv
    refine ⟨(1*φ v)/(1*φ u),?_⟩
    conv => rhs; arg 2; rw [eq]
    rw [smul_smul,div_mul_cancel₀ _ nz]
    exact geometric (Transform.outside A ha hw) v hv

/-- A spectral realization with arbitrary prescribed rank-one factors on
bounded sequences. No separation, chart or operator hypotheses are required.
The cyclicity assertion on the half-line is a separate obligation. -/
theorem prescribe (e : Shift.Space) (g : Shift.Space →L[ℂ] ℂ) (he : e ≠ 0) (hg : g ≠ 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = g e)
    (req : Requests) : ∃ T : Op Shift.Space, Result T e g μ K c req := by
  obtain ⟨G,p⟩ := Scalar.prescribe hm K c req
  obtain ⟨T,ha,hi,hd,h⟩ := realize e g he hg p.entire p.normalized
    ((p.moments 0 (Nat.zero_le _)).trans hc) ⟨K+1,by rw [p.extra];norm_num⟩
  let _ : Nontrivial Shift.Space := ⟨e,0,he⟩
  exact ⟨T,conclude hm p ha hi hd h⟩
end Realization
end TQ
end
