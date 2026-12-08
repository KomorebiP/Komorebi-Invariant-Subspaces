import KomorebiLp.PositiveFiniteOrbit
import KomorebiLp.PositiveRealLimit

/-! The simultaneous positive theorem, with both scalar fields and both notions of cyclicity. -/

namespace KomorebiLp.PositiveTheorem

open MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveRealLimit PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder

noncomputable abbrev BR : RealSpace ∞ →L[ℝ] RealSpace 1 →L[ℝ] ℝ :=
  WeakEndpoint.integralPairing μ ∞ 1

private theorem embed_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : RealSpace p} (hx : x ≠ 0) : embed x ≠ 0 := by
  intro h
  apply hx
  have he := congrArg (PositiveRealLimit.realPart (p := p)) h
  simpa only [realPart_embed, map_zero] using he

private theorem pair_re_left (x : Space ∞) (g : RealSpace 1) :
    BR (realPart x) g = (B x (embed g)).re := by
  have hf : Integrable (fun t => x t * embed g t) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp x) (Lp.memLp (embed g)))
  unfold BR B
  rw [WeakEndpoint.integralPairing_apply, WeakEndpoint.integralPairing_apply,
    ← RCLike.re_eq_complex_re, ← integral_re hf]
  apply integral_congr_ae
  filter_upwards [realPart_ae x, embed_ae g] with t hx hg
  rw [hx, hg]
  simp

private theorem pair_re_right (x : RealSpace ∞) (g : Space 1) :
    BR x (realPart g) = (B (embed x) g).re := by
  have hf : Integrable (fun t => embed x t * g t) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
      (Lp.memLp (embed x)) (Lp.memLp g))
  unfold BR B
  rw [WeakEndpoint.integralPairing_apply, WeakEndpoint.integralPairing_apply,
    ← RCLike.re_eq_complex_re, ← integral_re hf]
  apply integral_congr_ae
  filter_upwards [embed_ae x, realPart_ae g] with t hx hg
  rw [hx, hg]
  simp

private theorem real_endpoint (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) :
    Continuous (WeakEndpoint.weakAction BR (restrict T)) := by
  let := space_nontrivial ∞
  obtain ⟨U, S, hU, _, _, hpair, _⟩ := (normLimitData ∞).exists_weak_endpoint B preStage preStage_step stage_pair
  have he := tendsto_nhds_unique hU hT
  subst U
  apply WeakEndpoint.continuous_of_preadjoint BR (restrict T) (restrict S)
  intro x g
  rw [restrict_apply T, pair_re_left, hpair, restrict_apply S, pair_re_right]

private theorem real_endpoint_dense (T : Space ∞ →L[ℂ] Space ∞)
    (hT : Tendsto (normLimitData ∞).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (x : RealSpace ∞) (hx : x ≠ 0) :
    Dense (Set.range (WeakEndpoint.weakOrbit BR (restrict T) x)) := by
  apply WeakEndpoint.dense_orbit_of_separates BR (restrict T) x
  intro g hg
  obtain ⟨q, hq⟩ := PositiveOrbit.endpoint_polynomial_positive T hT hn (embed x) (embed_ne_zero hx)
    (embed g) (embed_ne_zero hg)
  obtain ⟨r, hr⟩ := polynomial_shadow T (real_limit T hT) q x
  refine ⟨r, ?_⟩
  change 0 < BR (aeval (restrict T) r x) g
  rwa [hr, pair_re_left]

private theorem real_finite_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : Space p →L[ℂ] Space p) (hT : Tendsto (normLimitData p).op atTop (𝓝 T)) (hn : ‖T‖ ≤ 1)
    (x : RealSpace p) (hx : x ≠ 0) : DenseRange (Limit.orbitMap (restrict T) x) := by
  have hd := Limit.dense_orbit_of_noInvariant T (PositiveFiniteOrbit.noInvariant hp T hT hn)
    (embed x) (embed_ne_zero hx)
  have hs : Function.Surjective (realPart (p := p)) := fun y => ⟨embed y, realPart_embed y⟩
  apply (hs.denseRange.comp hd realPart.continuous).mono
  rintro _ ⟨q, rfl⟩
  exact polynomial_shadow T (real_limit T hT) q x

/-- A single real positive contraction and its complexification, consistently realized on
all the Lebesgue spaces. Cyclicity is for the norm at finite exponents and for the integral
weak-* pairing at the bounded endpoint. -/
structure Conclusion where
  complex : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Space p →L[ℂ] Space p
  real : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → RealSpace p →L[ℝ] RealSpace p
  complex_norm : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖complex p‖ ≤ 1
  real_norm : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ‖real p‖ ≤ 1
  complex_spectrum : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], spectralRadius ℂ (complex p) = 0
  real_spectrum : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], spectralRadius ℝ (real p) = 0
  complex_nonneg : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Space p),
    (∀ᵐ t ∂μ, 0 ≤ x t) → ∀ᵐ t ∂μ, 0 ≤ complex p x t
  real_nonneg : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : RealSpace p),
    (∀ᵐ t ∂μ, 0 ≤ x t) → ∀ᵐ t ∂μ, 0 ≤ real p x t
  complex_agrees : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : Space p) (y : Space q),
    x =ᵐ[μ] y → complex p x =ᵐ[μ] complex q y
  real_agrees : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : RealSpace p) (y : RealSpace q),
    x =ᵐ[μ] y → real p x =ᵐ[μ] real q y
  restricts_real : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : RealSpace p), embed (real p x) = complex p (embed x)
  complex_finite : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ (x : Space p),
    x ≠ 0 → DenseRange (Limit.orbitMap (complex p) x)
  real_finite : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ (x : RealSpace p),
    x ≠ 0 → DenseRange (Limit.orbitMap (real p) x)
  complex_weak_continuous : Continuous (WeakEndpoint.weakAction B (complex ∞))
  real_weak_continuous : Continuous (WeakEndpoint.weakAction BR (real ∞))
  complex_weak_dense : ∀ (x : Space ∞), x ≠ 0 → Dense (Set.range (WeakEndpoint.weakOrbit B (complex ∞) x))
  real_weak_dense : ∀ (x : RealSpace ∞), x ≠ 0 → Dense (Set.range (WeakEndpoint.weakOrbit BR (real ∞) x))

theorem positive_simultaneous_lp : Nonempty Conclusion := by
  obtain ⟨T, hT, hC⟩ := exists_common_norm_limit
  refine ⟨{
    complex := T
    real := fun p _ => restrict (T p)
    complex_norm := fun p _ => (hT p).2.1
    real_norm := fun p _ => (norm_restrict_le (T p)).trans (hT p).2.1
    complex_spectrum := fun p _ => (hT p).2.2
    real_spectrum := fun p _ => restrict_spectralRadius (T p) (hT p).1
    complex_nonneg := fun p _ => norm_limit_nonneg p (T p) (hT p).1
    real_nonneg := fun p _ => restrict_nonneg (T p) (hT p).1
    complex_agrees := hC
    real_agrees := ?_
    restricts_real := fun p _ => real_limit (T p) (hT p).1
    complex_finite := fun p _ hp => Limit.dense_orbit_of_noInvariant (T p)
      (PositiveFiniteOrbit.noInvariant hp (T p) (hT p).1 (hT p).2.1)
    real_finite := fun p _ hp => real_finite_dense hp (T p) (hT p).1 (hT p).2.1
    complex_weak_continuous := endpoint_continuous (T ∞) (hT ∞).1
    real_weak_continuous := real_endpoint (T ∞) (hT ∞).1
    complex_weak_dense := PositiveOrbit.endpoint_dense_orbit (T ∞) (hT ∞).1 (hT ∞).2.1
    real_weak_dense := real_endpoint_dense (T ∞) (hT ∞).1 (hT ∞).2.1 }⟩
  intro p q _ _ x y hxy
  have he := (embed_ae x).trans ((hxy.fun_comp fun a : ℝ => (a : ℂ)).trans (embed_ae y).symm)
  have h := hC p q (embed x) (embed y) he
  exact (realPart_ae (T p (embed x))).trans ((h.fun_comp Complex.re).trans (realPart_ae (T q (embed y))).symm)

end KomorebiLp.PositiveTheorem
