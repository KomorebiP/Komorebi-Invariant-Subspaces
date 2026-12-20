module
public import Pairing
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Reduction
open Schedule Pairing
variable {σ : Type*} {ext : Extension σ} {Ω : ℂ → ℂ} {c : ℕ → ℂ} {K : ℕ}
  {req : Requests} {μ : ℂ → ℕ} {r : Run ext Ω req (K+3)}
  {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ} {d : Bounded B} {x : E}

/-- The extra information needed at a cut, before passing to either limit.
The norm on F need not be the whole dual norm on E. -/
structure DualCuts (r : Run ext Ω req (K+3)) (d : Bounded B) (x : E)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  cuts : Cuts r E H x
  C : ℕ → Op F
  row : ℕ → F
  transposeStep : ∀ n, ‖C (n+1) - C n‖ ≤ cuts.C * (1/2:ℝ)^n
  associateStep : ∀ n, ‖row (n+1) - row n‖ ≤ cuts.C * (1/2:ℝ)^n
  transpose : ∀ n, Adjoint B (cuts.B n) (C n)
  represents : ∀ n v, cuts.f n v = B v (row n)
  tests : ∀ v : E, v ≠ 0 → ∀ y : F, y ≠ 0 → Nonempty (CutTest cuts.B v (d.row y))

variable [CompleteSpace E] [CompleteSpace F] [Nontrivial E] [Nontrivial F] [Nontrivial H]

omit [Nontrivial E] in
theorem scalar {T : Op E} {φ : E →L[ℂ] ℂ}
    (hd : ∀ w : ℂ, w ≠ 0 → analyticOrderAt Ω w⁻¹ = ↑(μ w) ∧ (Ω w⁻¹ = 0 ↔ μ w ≠ 0))
    (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) (a : Data T x φ Ω)
    (ha : spectralRadius ℂ T = 0) (h : ∀ k ≤ K, φ ((T^k) x) = c k)
    (he : φ ((T^(K+1)) x) = 1)
    (hs : ∀ l, StageSupply a.u a.radii Ω (req.U l) (req.q l)) :
    Scalar.Prescription μ K c req (det T x φ) ∧
      ∀ k, φ ((T^k) x) = Jet.coeffAt (fun z => 1-det T x φ z) (k+1) := by
  obtain ⟨g,hg,hg0,_,bound,eq⟩ := controlled_det a ha
  have diff : Differentiable ℂ (det T x φ) := by
    rw [funext eq]
    exact hΩ.mul hg.cexp
  have norm : det T x φ 0 = 1 := by simp [eq,h0,hg0]
  have coef := Jet.series_coeff ((differentiable_const (1:ℂ)).sub diff) (by simp [norm])
    (fun k => φ ((T^k) x)) (fun z => by
      change HasSum _ (1-det T x φ z)
      rw [det,sub_sub_cancel]
      exact Transform.expansion T x φ ha z)
  refine ⟨⟨diff,norm,?_,?_,fun i hi => (coef i).symm.trans (h i hi),
    (coef (K+1)).symm.trans he,?_⟩,coef⟩
  · intro w hw
    rw [funext eq]
    change analyticOrderAt (Ω * (Complex.exp ∘ g)) w⁻¹ = _
    rw [analyticOrderAt_mul (hΩ.analyticAt _) (hg.analyticAt _).cexp,
      analyticOrderAt_eq_zero.mpr (.inr (show (Complex.exp ∘ g) w⁻¹ ≠ 0 from
        Complex.exp_ne_zero _)),add_zero]
    exact (hd w hw).1
  · intro w hw
    simpa only [eq,mul_eq_zero,Complex.exp_ne_zero,or_false] using (hd w hw).2
  · rw [funext eq]
    exact Scalar.counts hΩ hg a.entire bound hs

omit [Nontrivial E] [Nontrivial F] in
theorem DualCuts.limits (l : DualCuts r d x H)
    (hs : ext.p (r.a 0).state = Jet.seed Ω c K)
    (hd : ∀ w : ℂ, w ≠ 0 → analyticOrderAt Ω w⁻¹ = ↑(μ w) ∧ (Ω w⁻¹ = 0 ↔ μ w ≠ 0))
    (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) :
    ∃ (T : Op E) (R : Op F) (a : F),
      Adjoint B T R ∧ Separates B T ∧ spectralRadius ℂ T = 0 ∧
      Scalar.Prescription μ K c req (det T x (d.row a)) ∧
      ∀ k, B ((T^k) x) a = Jet.coeffAt (fun z => 1-det T x (d.row a) z) (k+1) := by
  have zero : (ext.p (r.a 0).state).eval 0 = 0 := by rw [hs,Jet.seed_zero h0]
  obtain ⟨T,φ,D,ht,hφ,ha,hm,hu,hr⟩ := (l.cuts.stages zero).realize
  have cc : CauchySeq l.C := cauchySeq_of_le_geometric (1/2) l.cuts.C
    (by norm_num) (fun n => by rw [dist_comm,dist_eq_norm];exact l.transposeStep n)
  have cr : CauchySeq l.row := cauchySeq_of_le_geometric (1/2) l.cuts.C
    (by norm_num) (fun n => by rw [dist_comm,dist_eq_norm];exact l.associateStep n)
  obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete cc
  obtain ⟨a,hf⟩ := cauchySeq_tendsto_of_complete cr
  change Tendsto l.cuts.B atTop (𝓝 T) at ht
  change Tendsto l.cuts.f atTop (𝓝 φ) at hφ
  have eq : φ = d.row a := by
    apply ContinuousLinearMap.ext
    intro v
    have left : Tendsto (fun n => l.cuts.f n v) atTop (𝓝 (φ v)) :=
      (ContinuousLinearMap.apply ℂ ℂ v).continuous.continuousAt.tendsto.comp hφ
    exact tendsto_nhds_unique (left.congr' (Eventually.of_forall (fun n => l.represents n v)))
      ((d.right v).continuousAt.tendsto.comp hf)
  subst φ
  refine ⟨T,R,a,?_,?_,ha,?_⟩
  · intro v y
    have left : Tendsto (fun n => B (l.cuts.B n v) y) atTop (𝓝 (B (T v) y)) :=
      (d.left y).continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℂ E v).continuous.continuousAt.tendsto.comp ht)
    have right : Tendsto (fun n => B v (l.C n y)) atTop (𝓝 (B v (R y))) :=
      (d.right v).continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℂ F y).continuous.continuousAt.tendsto.comp hR)
    exact tendsto_nhds_unique (left.congr' (Eventually.of_forall (fun n => l.transpose n v y))) right
  · intro v hv y hy
    obtain ⟨test⟩ := l.tests v hv y hy
    obtain ⟨p⟩ := cut_test_limit ht test
    exact p.positive
  · apply scalar hd hΩ h0 D ha
    · intro k hk
      apply fixed_moment D
      rw [hm]
      exact Eventually.of_forall fun n => (forced_moments l.cuts hs hΩ h0 n).1 k hk
    · apply fixed_moment D
      rw [hm]
      exact Eventually.of_forall fun n => (forced_moments l.cuts hs hΩ h0 n).2
    · intro i
      rw [hu,hr]
      exact r.supply i

def expanded (req : Requests) (b : Gauge.Family) :=
  Gauge.combine req (Gauge.combine (Gauge.auxiliary b) (Gauge.auxiliary Gauge.powers))

structure Answer (d : Bounded B) (e : E) (g : F) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) (b : Gauge.Family) (T : Op E) (R : Op F) : Prop where
  adj : Adjoint B T R
  spectrum : Realization.Result T e (d.row g) μ K c req
  gauges : Gauge.Conclusion (SimpleSet T e (d.row g)) b
  forward : WeakTails B T
  transpose : WeakTails B.flip R
  norm : (∀ φ : E →L[ℂ] ℂ, ∃ y, ∀ v, φ v = B v y) → NoInvariant T ∧ NormTails T
  normTranspose : (∀ ψ : F →L[ℂ] ℂ, ∃ v, ∀ y, ψ y = B v y) → NoInvariant R ∧ NormTails R

/-- A single pair of dual realizations, with the prescribed rank-one
factors. No choice of a transpose for the final operator is an input. -/
theorem assemble (d : Bounded B) (e : E) (g : F)
    (he : ∃ y, B e y ≠ 0) (hg : ∃ v, B v g ≠ 0) (hm : Divisor.Admissible μ)
    (hc : c 0 = B e g) (req : Requests) (b : Gauge.Family)
    (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (hd : ∀ w : ℂ, w ≠ 0 → analyticOrderAt Ω w⁻¹ = ↑(μ w) ∧ (Ω w⁻¹ = 0 ↔ μ w ≠ 0))
    {r : Run ext Ω (expanded req b) (K+3)}
    (hs : ext.p (r.a 0).state = Jet.seed Ω c K) (l : DualCuts r d x H) :
    ∃ (T : Op E) (R : Op F), Answer d e g μ K c req b T R := by
  obtain ⟨A,C,a,adj,hsep,ha,p,hcoef⟩ := l.limits hs hd hΩ h0
  have hex : B ((A^(K+1)) x) a ≠ 0 := by rw [hcoef,p.extra]; exact one_ne_zero
  have hx : ∃ y, B x y ≠ 0 := by
    have nx : x ≠ 0 := by intro hh; simp [hh] at hex
    obtain ⟨y,hy⟩ := he
    have ny : y ≠ 0 := fun eq => hy (by rw [eq,map_zero])
    by_contra! bad
    obtain ⟨q,hq⟩ := hsep x nx y ny
    rw [polynomial adj,adj _ _,bad] at hq
    exact lt_irrefl _ hq
  have pair : B x a = B e g := by simpa using (hcoef 0).trans ((p.moments 0 (Nat.zero_le _)).trans hc)
  obtain ⟨U,V,had,hu,hv⟩ := align d x e a g pair hx he ⟨_,hex⟩ hg
  let T := (U : Op E) * A * ↑U⁻¹
  let R := (↑V⁻¹ : Op F) * C * V
  have hadj : Adjoint B T R := by
    simpa only [T,R,mul_assoc] using (had.mul adj).mul had.inv
  have test : Separates B T := hsep.transport had
  have twin := test.transpose hadj
  have hf (v) : d.row g ((U : Op E) v) = d.row a v := by
    change B ((U : Op E) v) g = B v a
    rw [had _ _,hv]
  obtain ⟨ht,hi,coef,eq⟩ := Realization.transport ha hsep.injective U hu hf
  have res := Realization.conclude hm p ht hi eq (fun k => (coef k).trans (hcoef k))
  obtain ⟨counts,extra⟩ := Gauge.separate res.localized
  exact ⟨T,R,hadj,⟨res.injective,res.quasi,res.base,res.zero,res.moments,res.prescribed,
    res.multiplicities,res.eigenspaces,counts⟩,Gauge.consequence extra,
    test.weak,twin.weak,test.norm,twin.norm⟩

/-- Remaining construction interface. A starting state and the one-step
extension must support lifts with estimates along the scheduled run. -/
structure Models (d : Bounded B) (H σ : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : ℕ) (c : ℕ → ℂ) (Ω : ℂ → ℂ) (q : Requests) where
  step : Extension σ
  init : σ
  live : step.live 0 init
  seed : step.p init = Jet.seed Ω c K
  lift : ∀ r : Run step Ω q (K+3), (r.a 0).state = init → ∃ x, Nonempty (DualCuts r d x H)

/-- Reduction to finite construction estimates for the specified dual pair.
This theorem does not assert that the models exist on the half-line. -/
theorem prescribe (d : Bounded B) (e : E) (g : F)
    (he : ∃ y, B e y ≠ 0) (hg : ∃ v, B v g ≠ 0) (hm : Divisor.Admissible μ)
    (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = B e g) (req : Requests) (b : Gauge.Family)
    (build : ∀ Ω : ℂ → ℂ, Differentiable ℂ Ω → Ω 0 = 1 →
      Nonempty (Models d H σ K c Ω (expanded req b))) :
    ∃ (T : Op E) (R : Op F), Answer d e g μ K c req b T R := by
  obtain ⟨Ω,hΩ,h0,hd⟩ := Divisor.realize hm
  obtain ⟨m⟩ := build Ω hΩ h0
  have mark : (m.step.p m.init).coeff (K+3) ≠ 0 := by rw [m.seed,Jet.seed_mark];norm_num
  obtain ⟨r,hr⟩ := construct m.step hΩ h0 (by omega : 0 < K+3) (expanded req b) m.init m.live mark
  obtain ⟨x,⟨l⟩⟩ := m.lift r hr
  exact assemble d e g he hg hm hc req b hΩ h0 hd (by rw [hr,m.seed]) l
end Reduction
end TQ
end
