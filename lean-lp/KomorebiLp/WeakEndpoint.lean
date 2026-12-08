import KomorebiLp.Limit
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder

/-! Weak cyclicity and preadjoints for the integral pairing. -/

namespace KomorebiLp.WeakEndpoint

open Filter Set
open scoped Topology Polynomial ENNReal

section Bilinear

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def linearPairing (B : E →L[𝕜] F →L[𝕜] 𝕜) : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
  (ContinuousLinearMap.coeLM 𝕜).comp B.toLinearMap

@[simp]
theorem linearPairing_apply (B : E →L[𝕜] F →L[𝕜] 𝕜) (x : E) (g : F) :
    linearPairing B x g = B x g := rfl

def weakAction (B : E →L[𝕜] F →L[𝕜] 𝕜) (T : E →L[𝕜] E) :
    WeakBilin (linearPairing B) → WeakBilin (linearPairing B) :=
  fun x => T x

/-- The weak topology from the pairing is the topology for continuity of the adjoint action. -/
theorem continuous_of_preadjoint (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (T : E →L[𝕜] E) (S : F →L[𝕜] F)
    (h : ∀ x g, B (T x) g = B x (S g)) :
    Continuous (weakAction B T) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro g
  have he : (fun a : WeakBilin (linearPairing B) => linearPairing B (weakAction B T a) g) =
      (fun a : WeakBilin (linearPairing B) => linearPairing B a (S g)) :=
    funext fun a => h a g
  rw [he]
  exact WeakBilin.eval_continuous (linearPairing B) (S g)

theorem pairing_of_tendsto (B : E →L[𝕜] F →L[𝕜] 𝕜)
    {Tn : ℕ → E →L[𝕜] E} {Sn : ℕ → F →L[𝕜] F}
    {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (hT : Tendsto Tn atTop (𝓝 T)) (hS : Tendsto Sn atTop (𝓝 S))
    (h : ∀ n x g, B (Tn n x) g = B x (Sn n g)) (x : E) (g : F) :
    B (T x) g = B x (S g) := by
  have hTx := (ContinuousLinearMap.apply 𝕜 E x).continuous.tendsto T |>.comp hT
  have hSg := (ContinuousLinearMap.apply 𝕜 F g).continuous.tendsto S |>.comp hS
  have hleft := (ContinuousLinearMap.apply 𝕜 𝕜 g).continuous.tendsto (B (T x)) |>.comp
    ((B.continuous.tendsto (T x)).comp hTx)
  have hright := ((B x).continuous.tendsto (S g)).comp hSg
  exact tendsto_nhds_unique hleft (hright.congr fun n => (h n x g).symm)

theorem pairing_polynomial (B : E →L[𝕜] F →L[𝕜] 𝕜)
    (T : E →L[𝕜] E) (S : F →L[𝕜] F)
    (h : ∀ x g, B (T x) g = B x (S g))
    (p : 𝕜[X]) (x : E) (g : F) :
    B ((Polynomial.aeval T p) x) g = B x ((Polynomial.aeval S p) g) := by
  have hp (n : ℕ) (x : E) (g : F) : B ((T ^ n) x) g = B x ((S ^ n) g) := by
    induction n generalizing x g with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' T, pow_succ S, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [sum_apply, smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun n _ => congrArg (p.coeff n • ·) (hp n x g)

end Bilinear

section WeakDensity

variable {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- A subspace detected against every nonzero right test is weakly dense. -/
theorem dense_subspace_of_separates (B : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜)
    (P : Submodule 𝕜 (WeakBilin B))
    (h : ∀ g : Y, g ≠ 0 → ∃ z ∈ P, 0 < RCLike.re (B z g)) :
    Dense (P : Set (WeakBilin B)) := by
  intro y
  by_contra hy
  let hsmul : ContinuousSMul ℝ (WeakBilin B) :=
    IsScalarTower.continuousSMul (M := ℝ) (α := WeakBilin B) 𝕜
  obtain ⟨φ, a, hφ, hay⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (P.restrictScalars ℝ).convex.closure isClosed_closure hy
  have ha : 0 < a := by
    have hzero := hφ 0 (subset_closure P.zero_mem)
    rw [map_zero, RCLike.zero_re] at hzero
    exact hzero
  obtain ⟨g, hg⟩ := B.dualEmbedding_surjective φ
  have he (z : WeakBilin B) : φ z = B z g := by
    rw [← hg]
    rfl
  have hg0 : g ≠ 0 := by
    intro hz
    rw [he, hz, map_zero, map_zero] at hay
    exact (not_lt_of_ge ha.le) hay
  obtain ⟨z, hz, hp⟩ := h g hg0
  let c : 𝕜 := ((a + 1) / RCLike.re (B z g) : ℝ)
  have hc : RCLike.re (φ (c • z)) = a + 1 := by
    rw [map_smul, smul_eq_mul, he]
    simp only [c, RCLike.re_ofReal_mul]
    exact div_mul_cancel₀ _ hp.ne'
  have hz' := hφ (c • z) (subset_closure (P.smul_mem c hz))
  linarith

end WeakDensity

section Orbit

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

noncomputable def weakOrbit (B : E →L[𝕜] F →L[𝕜] 𝕜) (T : E →L[𝕜] E) (x : E) :
    𝕜[X] →ₗ[𝕜] WeakBilin (linearPairing B) where
  toFun p := (Limit.orbitMap T x) p
  map_add' _ _ := map_add (Limit.orbitMap T x) _ _
  map_smul' _ _ := map_smul (Limit.orbitMap T x) _ _

/-- Pairing one vector with all nonzero tests suffices for a weakly dense polynomial orbit. -/
theorem dense_orbit_of_separates (B : E →L[𝕜] F →L[𝕜] 𝕜)
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : E →L[𝕜] E) (x : E)
    (h : ∀ g : F, g ≠ 0 → ∃ p : 𝕜[X],
      0 < RCLike.re (B ((Polynomial.aeval T p) x) g)) :
    Dense (Set.range (weakOrbit B T x)) := by
  apply dense_subspace_of_separates (linearPairing B) (weakOrbit B T x).range
  intro g hg
  obtain ⟨p, hp⟩ := h g hg
  exact ⟨weakOrbit B T x p, ⟨p, rfl⟩, hp⟩

/-- A cyclic preadjoint action supplies weak cyclicity directly, using the integral
pairing when specialized to the Lebesgue endpoint. -/
theorem dense_orbit_of_cyclic_preadjoint (B : E →L[𝕜] F →L[𝕜] 𝕜)
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : E →L[𝕜] E) (S : F →L[𝕜] F)
    (h : ∀ x g, B (T x) g = B x (S g)) (hS : Limit.NoInvariant S)
    (x : E) (hx : B x ≠ 0) :
    Dense (Set.range (weakOrbit B T x)) := by
  apply dense_orbit_of_separates
  intro g hg
  have hd := Limit.dense_orbit_of_noInvariant S hS g hg
  have hex : ∃ p : 𝕜[X], B x ((Polynomial.aeval S p) g) ≠ 0 := by
    by_contra! hall
    apply hx
    ext y
    apply closure_minimal _ (isClosed_eq (B x).continuous continuous_const) (hd y)
    rintro _ ⟨p, rfl⟩
    exact hall p
  obtain ⟨p, hp⟩ := hex
  let a := B ((Polynomial.aeval T p) x) g
  have ha : a ≠ 0 := by simpa only [a, pairing_polynomial B T S h] using hp
  refine ⟨(star a) • p, ?_⟩
  rw [map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul]
  change 0 < RCLike.re ((starRingEnd 𝕜) a * a)
  rw [mul_comm, RCLike.mul_conj]
  simpa using (sq_pos_of_pos (norm_pos_iff.mpr ha))

end Orbit

section Lebesgue

open MeasureTheory

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]

/-- The bilinear integral pairing, valid also at the conjugate endpoints. -/
noncomputable def integralPairing (μ : Measure α) (p q : ℝ≥0∞)
    [ENNReal.HolderTriple p q 1] [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q μ →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ p q

theorem integralPairing_apply (μ : Measure α) (p q : ℝ≥0∞)
    [ENNReal.HolderTriple p q 1] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Lp 𝕜 p μ) (g : Lp 𝕜 q μ) :
    integralPairing μ p q f g = ∫ t, f t * g t ∂μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing_eq_integral f g

end Lebesgue

end KomorebiLp.WeakEndpoint
