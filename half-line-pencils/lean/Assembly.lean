module
public import Localization
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]

/-- Finite-stage separation tests. The root inequality must persist at later
cuts, before the limiting operator is formed. -/
structure CutTest (B : ℕ → Op E) (y : E) (ψ : E →L[ℂ] ℂ) where
  a : ℝ
  J : ℝ
  b : ℕ → ℝ
  err : ℕ → ℝ
  pos : 0 < a
  cost : 0 ≤ J
  anti : Antitone b
  floor : ∀ k, 0 ≤ b k
  budget : b 0 * J ≤ a/4
  approx : Tendsto err atTop (𝓝 0)
  nodes : ∀ k, ∃ (h p : ℝ) (q : ℂ[X]), Tree b a k h J p ∧ 1/2 ≤ p ∧
    ∀ᶠ j in atTop, h ≤ (ψ ((Polynomial.aeval (B j) q) (B j y))).re + err k

omit [CompleteSpace E] in
theorem cut_test_limit {B : ℕ → Op E} {T : Op E} (hb : Tendsto B atTop (𝓝 T))
    {y : E} {ψ : E →L[ℂ] ℂ} (c : CutTest B y ψ) : Nonempty (Branches T y ψ) := by
  refine ⟨⟨c.a,c.J,c.b,c.err,c.pos,c.cost,c.anti,c.floor,c.budget,c.approx,?_⟩⟩
  intro k
  obtain ⟨h,p,q,tr,hp,hl⟩ := c.nodes k
  refine ⟨h,p,q,tr,hp,?_⟩
  have cont : Continuous (fun A : Op E => (ψ ((Polynomial.aeval A q) (A y))).re + c.err k) := by
    have cp : Continuous (fun A : Op E => Polynomial.aeval A q) := by
      simp_rw [Polynomial.aeval_eq_sum_range]
      fun_prop
    exact (Complex.continuous_re.comp (ψ.continuous.comp
      (cp.clm_apply (continuous_id.clm_apply continuous_const)))).add continuous_const
  exact ge_of_tendsto (cont.continuousAt.tendsto.comp hb) hl

/-- Lifted cuts B, integral rows f, and uncompressed model operators A may
act on different Banach spaces. All inputs precede construction of the limits. -/
structure Stages (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (x : E) (Ω : ℂ → ℂ) where
  B : ℕ → Op E
  f : ℕ → E →L[ℂ] ℂ
  cuts : CauchySeq B
  rows : CauchySeq f
  A : ℕ → Op F
  m : ℕ → ℕ → ℂ
  u : ℕ → ℂ → ℂ
  moment : ∀ k : ℕ, ∀ᶠ j in atTop, m j k = f j ((B j ^ k) x)
  series : ∀ n z, HasSum (fun k => z^(k+1)*m n k) (1-Ω z*Complex.exp (u n z))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ (∀ n, ‖A n‖ ≤ C) ∧ ∀ n k, ‖m n k‖ ≤ C*‖A n^k‖
  sparse : ∀ r : ℝ, 0 < r → ∃ k : ℕ, 0 < k ∧
    ∀ᶠ j in atTop, ‖B j ^ k‖ ≤ r ^ k ∧ ‖A j ^ k‖ ≤ r ^ k
  entire : ∀ n, Differentiable ℂ (u n)
  normalized : ∀ n, u n 0 = 0
  R : ℕ → ℝ
  ordered : Monotone R
  grows : ∀ n : ℕ, (n:ℝ)+1 < R n
  circle : ∀ (n : ℕ) (z : ℂ), ‖z‖ = R n → (n:ℝ)+2 ≤ ‖u n z‖
  step : ∀ n z, ‖z‖ ≤ R n → ‖u (n+1) z - u n z‖ ≤ (1/2:ℝ)^(n+1)

theorem Stages.realize {x : E} {Ω : ℂ → ℂ} (d : Stages E F x Ω) :
    ∃ (T : Op E) (φ : E →L[ℂ] ℂ) (a : Data T x φ Ω),
      Tendsto d.B atTop (𝓝 T) ∧ Tendsto d.f atTop (𝓝 φ) ∧
      spectralRadius ℂ T = 0 ∧ a.m = d.m ∧ a.u = d.u ∧ a.radii = d.R := by
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete d.cuts
  obtain ⟨φ,hφ⟩ := cauchySeq_tendsto_of_complete d.rows
  obtain ⟨C,hC,bc,mm⟩ := d.bounded
  have sr : spectralRadius ℂ T = 0 := by
    apply small_powers
    intro r hr
    obtain ⟨k,hk,hh⟩ := d.sparse r hr
    exact ⟨k,hk,le_of_tendsto ((hT.pow k).norm) (hh.mono fun _ h => h.1)⟩
  have cf (k : ℕ) : Tendsto (fun j => d.m j k) atTop (𝓝 (φ ((T^k) x))) := by
    have cont : Continuous (fun p : (E →L[ℂ] ℂ) × Op E => p.1 ((p.2 ^ k) x)) :=
      continuous_fst.clm_apply ((continuous_snd.pow k).clm_apply continuous_const)
    exact (cont.continuousAt.tendsto.comp (hφ.prodMk_nhds hT)).congr'
      (EventuallyEq.symm (d.moment k))
  have maj := majorant hC hC d.A d.m bc mm (by
    intro r hr
    obtain ⟨k,hk,hh⟩ := d.sparse r hr
    exact ⟨k,hk,hh.mono fun _ h => h.2⟩)
  exact ⟨T,φ,⟨d.m,d.u,d.series,cf,maj,d.entire,d.normalized,d.R,d.grows,d.circle,
    disk_control d.u d.R d.ordered d.step⟩,hT,hφ,sr,rfl,rfl,rfl⟩
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Data before any later changes to the exponent. The chosen disk of the
next construction step contains the entire image of the chart. -/
structure StageChart (u : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (Ω : ℂ → ℂ) (U : Set ℂ) where
  n : ℕ
  m : ℕ
  z : ℂ → ℂ
  H₀ : ℂ → ℂ
  large : 64 ≤ ‖(m:ℂ)*period‖
  initial : ∀ t : ℂ, ‖t‖ ≤ 1/2 → ‖H₀ t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/64
  radius : ∀ t : ℂ, ‖t‖ ≤ 1/2 → ‖z t‖ ≤ R n
  inside : ∀ t : ℂ, ‖t‖ ≤ 1/2 → (z t)⁻¹ ∈ U
  logdet : ∀ t : ℂ, ‖t‖ ≤ 1/2 → Ω (z t) * Complex.exp (u n (z t)) = Complex.exp (H₀ t)
  analytic : DifferentiableOn ℂ H₀ (closedBall 0 (1/2))
  chart : DifferentiableOn ℂ z (closedBall 0 (1/2))
  inj : Set.InjOn z (closedBall 0 (1/2))

theorem chart_limit {T : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data T x φ Ω) (ha : spectralRadius ℂ T = 0) {U : Set ℂ}
    (c : StageChart d.u d.radii Ω U) : ∃ a : Chart T x φ U, a.m = c.m := by
  obtain ⟨g,hg,_,_,hb,he⟩ := controlled_det d ha
  let H := fun t => c.H₀ t + (g (c.z t) - d.u c.n (c.z t))
  have hd : DifferentiableOn ℂ H (closedBall 0 (1/2)) :=
    c.analytic.add ((hg.comp_differentiableOn c.chart).sub
      ((d.entire c.n).comp_differentiableOn c.chart))
  refine ⟨⟨c.z,H,c.H₀,c.m,c.large,c.initial,?_,c.inside,?_,hd,c.chart,c.inj⟩,rfl⟩
  · intro t ht
    dsimp only [H]
    rw [add_sub_cancel_left]
    exact (hb _ _ (c.radius t ht)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  · intro t ht
    dsimp only [H]
    rw [he,Complex.exp_add,← c.logdet t ht,Complex.exp_sub]
    field_simp

def StageSupply (u : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (Ω : ℂ → ℂ)
    (U : ℕ → Set ℂ) (q : ℕ → ℕ) :=
  ∀ N n : ℕ, ∃ j > N, ∃ d : StageChart u R Ω (U j),
    (n:ℝ) + (q j : ℝ)*‖period‖ ≤ ‖(d.m:ℂ)*period‖/8

theorem supply_limit {T : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data T x φ Ω) (ha : spectralRadius ℂ T = 0)
    {U : ℕ → Set ℂ} {q : ℕ → ℕ} (h : StageSupply d.u d.radii Ω U q) :
    Supply T x φ U q := by
  intro N n
  obtain ⟨j,hj,c,hc⟩ := h N n
  obtain ⟨a,eq⟩ := chart_limit d ha c
  exact ⟨j,hj,a,by rw [eq];exact hc⟩

variable [Nontrivial E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]

/-- Assembly on an order-continuous realization. The hypotheses refer only to
stages, finite pairing tests, the chosen zero factor and initial moments. -/
theorem stage_prescription {x : E} {Ω : ℂ → ℂ} (d : Stages E F x Ω)
    (hΩ : Differentiable ℂ Ω)
    (sep : ∀ (y : E) (ψ : E →L[ℂ] ℂ), y ≠ 0 → ψ ≠ 0 → Nonempty (CutTest d.B y ψ))
    (N : ℕ) (c : ℕ → ℂ) (fix : ∀ k ≤ N, ∀ᶠ n in atTop, d.m n k = c k)
    (extra : ∀ᶠ n in atTop, d.m n (N+1) = 1) :
    ∃ (T : Op E) (φ : E →L[ℂ] ℂ),
      Tendsto d.B atTop (𝓝 T) ∧ Tendsto d.f atTop (𝓝 φ) ∧
      x ≠ 0 ∧ φ ≠ 0 ∧ (∀ k ≤ N, φ ((T^k) x) = c k) ∧
      NoInvariant T ∧ (∀ y : E, y ≠ 0 → ∀ k : ℕ, DenseRange (orbitMap T ((T^k) y))) ∧
      spectrum ℂ T = {0} ∧
      spectrum ℂ (T + φ.smulRight x) = insert 0 {w : ℂ | w ≠ 0 ∧ Ω w⁻¹ = 0} ∧
      (∀ (w : ℂ), w ≠ 0 → ∀ n : ℕ, analyticOrderAt Ω w⁻¹ = ↑(n+1:ℕ) →
        Multiplicity (T + φ.smulRight x) w (n+1)) ∧
      (∀ (U : ℕ → Set ℂ) (q : ℕ → ℕ), StageSupply d.u d.R Ω U q → Supply T x φ U q) := by
  obtain ⟨T,φ,a,hT,hφ,ha,hm,hu,hR⟩ := d.realize
  have test : Tested T := by
    intro y ψ hy hψ
    obtain ⟨p⟩ := sep y ψ hy hψ
    exact cut_test_limit hT p
  have spar : ∀ r : ℝ, 0 < r → ∃ k : ℕ, 0 < k ∧ ‖T ^ k‖ ≤ r ^ k := by
    intro r hr
    obtain ⟨k,hk,hh⟩ := d.sparse r hr
    exact ⟨k,hk,le_of_tendsto ((hT.pow k).norm) (hh.mono fun _ h => h.1)⟩
  obtain ⟨hn,h0,h1,_⟩ := prescribe a test spar
  have e := fixed_moment a (N+1) 1 (by rw [hm]; exact extra)
  refine ⟨T,φ,hT,hφ,?_,?_,?_,hn,test.cyclic.2.2,h0,h1,?_,?_⟩
  · intro h
    simp [h] at e
  · intro h
    simp [h] at e
  · intro k hk
    apply fixed_moment a
    rw [hm]
    exact fix k hk
  · intro w hw n ho
    exact prescribed_multiplicity a ha hΩ hw n ho
  · intro U q hg
    apply supply_limit a ha
    rw [hu,hR]
    exact hg
end TQ
end
