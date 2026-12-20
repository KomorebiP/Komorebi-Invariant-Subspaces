module
public import Multiplicity
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem compact_logs {K : Set ℂ} (hc : IsCompact K)
    (hr : ∀ s ∈ K, s ≠ 0 ∧ s ≠ 1) :
    ∃ M : ℝ, ∀ s ∈ K, ‖Complex.log ((s-1)/s)‖ ≤ M := by
  have h : ContinuousOn (fun s : ℂ => (s-1)/s) K :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id (fun s hs => (hr s hs).1)
  have g := h.norm.log (fun s hs => norm_ne_zero_iff.mpr
    (div_ne_zero (sub_ne_zero.mpr (hr s hs).2) (hr s hs).1))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn g
  refine ⟨C+Real.pi,fun s hs => ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_re,Complex.log_im]
  exact add_le_add (by simpa using hC s hs) (Complex.abs_arg_le_pi _)

/-- A single logarithmic chart, with up to one unit of later error.
It contains no assumption about the number or simplicity of the roots. -/
structure Chart (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (U : Set ℂ) where
  z : ℂ → ℂ
  H : ℂ → ℂ
  H₀ : ℂ → ℂ
  m : ℕ
  large : 64 ≤ ‖(m:ℂ)*period‖
  initial : ∀ t : ℂ, ‖t‖ ≤ 1/2 → ‖H₀ t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/64
  later : ∀ t : ℂ, ‖t‖ ≤ 1/2 → ‖H t - H₀ t‖ ≤ 1
  inside : ∀ t : ℂ, ‖t‖ ≤ 1/2 → (z t)⁻¹ ∈ U
  logdet : ∀ t : ℂ, ‖t‖ ≤ 1/2 → det A x φ (z t) = Complex.exp (H t)
  analytic : DifferentiableOn ℂ H (closedBall 0 (1/2))
  chart : DifferentiableOn ℂ z (closedBall 0 (1/2))
  inj : Set.InjOn z (closedBall 0 (1/2))

def SimpleSet (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℂ) : Set ℂ :=
  {w | w ∈ Eigenvalues (A + s • φ.smulRight x) ∧
    Multiplicity (A + s • φ.smulRight x) w 1 ∧ φ (resolvent A w (resolvent A w x)) ≠ 0}

theorem Chart.count {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {U : Set ℂ}
    (d : Chart A x φ U) (ha : spectralRadius ℂ A = 0)
    (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) (q : ℕ)
    (size : ‖Complex.log ((s-1)/s)‖ + (q:ℝ)*‖period‖ ≤ ‖(d.m:ℂ)*period‖/8) :
    ∃ f : Fin q → ℂ, Function.Injective f ∧ ∀ i, f i ∈ U ∩ SimpleSet A x φ s := by
  obtain ⟨f,hf,h⟩ := simple_in_patch ha U d.z d.H d.m q (by linarith [d.large])
    d.analytic (by
      intro t ht
      linarith [d.initial t ht,d.later t ht,d.large,
        norm_sub_le_norm_sub_add_norm_sub (d.H t) (d.H₀ t) ((d.m:ℂ)*period*(1+t))])
    (fun t ht => ⟨d.inside t ht,d.logdet t ht⟩) d.chart d.inj s h0 h1 size
  refine ⟨f,hf,fun i => ⟨(h i).1.1,(h i).1.2,?_,(h i).2.2⟩⟩
  apply order_multiplicity A x φ s h0 (Transform.outside A ha (h i).1.2.1) 0
  simpa using (h i).2.1

def Supply (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (U : ℕ → Set ℂ) (q : ℕ → ℕ) :=
  ∀ N n : ℕ, ∃ j > N, ∃ d : Chart A x φ (U j),
    (n:ℝ) + (q j : ℝ)*‖period‖ ≤ ‖(d.m:ℂ)*period‖/8

/-- A single subsequence suffices for every compact set of regular couplings. -/
theorem localized {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {U : ℕ → Set ℂ} {q : ℕ → ℕ}
    (ha : spectralRadius ℂ A = 0) (h : Supply A x φ U q) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, s ≠ 0 ∧ s ≠ 1) →
        ∀ᶠ n in atTop, ∀ s ∈ K, ∃ f : Fin (q (j n)) → ℂ,
          Function.Injective f ∧ ∀ i, f i ∈ U (j n) ∩ SimpleSet A x φ s := by
  unfold Supply at h
  choose next succ using h
  let j := fun n => Nat.rec (motive := fun _ => ℕ) (next 0 0) (fun i prev => next prev (i+1)) n
  have mono : StrictMono j := strictMono_nat_of_lt_succ (fun n => (succ (j n) (n+1)).1)
  refine ⟨j,mono,?_⟩
  intro K hc hr
  obtain ⟨M,hm⟩ := compact_logs hc hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with n hn
  intro s hs
  have ex : ∃ d : Chart A x φ (U (j n)), (n:ℝ) + (q (j n) : ℝ)*‖period‖ ≤
      ‖(d.m:ℂ)*period‖/8 := by
    cases n with
    | zero => exact (succ 0 0).2
    | succ k => exact (succ (j k) (k+1)).2
  obtain ⟨d,hd⟩ := ex
  exact d.count ha s (hr s hs).1 (hr s hs).2 _ ((add_le_add ((hm s hs).trans hn) le_rfl).trans hd)
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem infinite_simple {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {U : ℕ → Set ℂ} {q : ℕ → ℕ}
    (ha : spectralRadius ℂ A = 0) (h : Supply A x φ U q)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w ∈ U j, ‖w‖ < ε)
    (hq : ∀ j, 0 < q j) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (SimpleSet A x φ s).Infinite := by
  obtain ⟨j,hj,hc⟩ := localized ha h
  have he := hc {s} isCompact_singleton (by simpa using And.intro h0 h1)
  intro fin
  have hn : (0:ℂ) ∉ SimpleSet A x φ s := fun e => e.1.1 rfl
  obtain ⟨ε,hε,heps⟩ := Metric.mem_nhds_iff.mp (fin.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨k,hk,hk'⟩ := (he.and (hj.tendsto_atTop.eventually (hs ε hε))).exists
  obtain ⟨f,_,hf⟩ := hk s rfl
  obtain ⟨hu,hm⟩ := hf ⟨0,hq _⟩
  exact heps (by rw [mem_ball,dist_zero_right];exact hk' _ hu) hm

omit [CompleteSpace E] in
theorem common_cuts {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {s : ℂ}
    (ha : spectralRadius ℂ A = 0) (h : (SimpleSet A x φ s).Infinite) :
    let B := A + s • φ.smulRight x
    ∃ (w : ℕ → ℂ), Function.Injective w ∧ (∀ n, w n ∈ SimpleSet A x φ s) ∧
      let M := cutSpace (fun n => φ.comp (resolvent A (w n)))
      (∀ I J, M I ≤ M J ↔ I ⊆ J) ∧
      ∀ I : Set ℕ, IsClosed (M I : Set E) ∧
        (∀ C : Op E, Commute C B → ∀ y ∈ M I, C y ∈ M I) ∧
        (∃ u : I → M I, LinearIndependent ℂ u) ∧
        LinearIndependent ℂ (fun i : ↥(Iᶜ : Set ℕ) => (M I).mkQ (resolvent A (w i.val) x)) := by
  let e := h.natEmbedding _
  let w := fun n => (e n).val
  have inj : Function.Injective w := fun _ _ he => e.injective (Subtype.ext he)
  have ok (n : ℕ) : w n ∈ SimpleSet A x φ s := (e n).property
  have hw (n : ℕ) := Transform.outside A ha (ok n).1.1
  have root (n : ℕ) : s * φ (resolvent A (w n) x) = 1 := by
    apply (rank_one_spectrum A x φ s (w n) (by simpa [spectrum] using hw n)).mp
    obtain ⟨v,hv,eq⟩ := (ok n).1.2
    intro hu
    let K := algebraMap ℂ (Op E) (w n) - (A + s • φ.smulRight x)
    have hk : IsUnit K := hu
    have hz : K v = 0 := sub_eq_zero.mpr eq.symm
    have z : ((↑(hk.unit⁻¹) : Op E) * K) v = 0 := by rw [mul_apply_eq_comp,hz,map_zero]
    rw [hk.val_inv_mul] at z
    exact hv z
  exact ⟨w,inj,ok,spectral_cuts A x φ s w inj (fun n => resolvent A (w n))
    (fun n y => (resolvent_actions A (hw n) y).1)
    (fun n y => (resolvent_actions A (hw n) y).2) root (fun n => (ok n).2.2)⟩
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem transfer_simple {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    {B : Op V} {y : V} {ψ : V →L[ℂ] ℂ}
    (ha : spectralRadius ℂ A = 0) (hb : spectralRadius ℂ B = 0)
    (hd : ∀ z, det A x φ z = det B y ψ z) {s w : ℂ} (hs : s ≠ 0)
    (h : w ∈ SimpleSet A x φ s) : w ∈ SimpleSet B y ψ s := by
  have hw := h.1.1
  have he : scalarD A x φ s =ᶠ[𝓝 w] scalarD B y ψ s := by
    filter_upwards [eventually_ne_nhds hw] with z hz
    have hm := hd z⁻¹
    rw [det,det,Transform.value A x φ ha hz,Transform.value B y ψ hb hz] at hm
    rw [scalarD,scalarD,sub_right_inj.mp hm]
  have ad := scalarD_deriv A x φ s (Transform.outside A ha hw)
  have bd := scalarD_deriv B y ψ s (Transform.outside B hb hw)
  have de := (ad.congr_of_eventuallyEq he.symm).unique bd
  have neq : ψ (resolvent B w (resolvent B w y)) ≠ 0 := by
    intro z
    rw [z,mul_zero] at de
    exact (mul_ne_zero hs h.2.2) de
  have sa : w ∈ spectrum ℂ (A + s • φ.smulRight x) := by
    obtain ⟨v,hv,eq⟩ := h.1.2
    intro hu
    let K := algebraMap ℂ (Op E) w - (A + s • φ.smulRight x)
    have hk : IsUnit K := hu
    have hz : K v = 0 := sub_eq_zero.mpr eq.symm
    have z : ((↑(hk.unit⁻¹) : Op E) * K) v = 0 := by rw [mul_apply_eq_comp,hz,map_zero]
    rw [hk.val_inv_mul] at z
    exact hv z
  have sb : w ∈ spectrum ℂ (B + s • ψ.smulRight y) := by
    rw [spectral_test B y ψ hb hw, ← hd]
    exact (spectral_test A x φ ha hw s).mp sa
  refine ⟨⟨hw,Transform.eigen B y ψ hb hw sb⟩,?_,neq⟩
  apply order_multiplicity B y ψ s hs (Transform.outside B hb hw) 0
  simpa using simple_at B y ψ hs (Transform.outside B hb hw) sb neq

/-- The same subsequence and the same individual eigenvalues work for every
Banach realization of the determinant, in any fixed universe of target spaces. -/
theorem localized_scale {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {U : ℕ → Set ℂ} {q : ℕ → ℕ}
    (ha : spectralRadius ℂ A = 0) (h : Supply A x φ U q) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, s ≠ 0 ∧ s ≠ 1) →
        ∀ᶠ n in atTop, ∀ s ∈ K, ∃ f : Fin (q (j n)) → ℂ,
          Function.Injective f ∧ ∀ i, f i ∈ U (j n) ∩ SimpleSet A x φ s ∧
            ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
              (B : Op W) (y : W) (ψ : W →L[ℂ] ℂ), spectralRadius ℂ B = 0 →
              (∀ z, det A x φ z = det B y ψ z) → f i ∈ SimpleSet B y ψ s := by
  obtain ⟨j,hj,hc⟩ := localized ha h
  refine ⟨j,hj,?_⟩
  intro K hk hr
  filter_upwards [hc K hk hr] with n hn
  intro s hs
  obtain ⟨f,hf,hit⟩ := hn s hs
  refine ⟨f,hf,fun i => ⟨hit i,?_⟩⟩
  intro W _ _ _ B y ψ hb hd
  exact transfer_simple ha hb hd (hr s hs).1 (hit i).2
end TQ
end
