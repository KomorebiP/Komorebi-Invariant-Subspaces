import RapidBase
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/- Module Common -/

/-! Uniform polynomial approximation in the two endpoint operator norms. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
abbrev Lo := Space 1
abbrev Hi := Space ∞

def Link (A : Op Lo) (B : Op Hi) : Prop :=
  ∀ (f : Lo) (g : Hi), f =ᵐ[μ] g → A f =ᵐ[μ] B g

theorem Link.sub {A C : Op Lo} {B D : Op Hi} (h : Link A B) (k : Link C D) :
    Link (A-C) (B-D) := by
  intro f g e
  exact (Lp.coeFn_sub _ _).trans (((h f g e).sub (k f g e)).trans (Lp.coeFn_sub _ _).symm)

theorem Link.pow {A : Op Lo} {B : Op Hi} (h : Link A B) (n : ℕ) :
    Link (A^n) (B^n) := by
  intro f g e
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact h _ _ ih

theorem Link.poly {A : Op Lo} {B : Op Hi} (h : Link A B) (q : ℂ[X]) :
    Link (aeval A q) (aeval B q) := by
  intro f g e
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, add_apply, add_apply]
    exact (Lp.coeFn_add _ _).trans ((hq.add hr).trans (Lp.coeFn_add _ _).symm)
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, smul_apply]
    exact (Lp.coeFn_smul c _).trans ((((h.pow n) _ _ e).fun_comp (c * ·)).trans
      (Lp.coeFn_smul c _).symm)

theorem link_matrix (n : ℕ) (C : MatrixOp (dim n)) (h : Bound (weights n) C 1) :
    Link (realize n C h) (realize n C h) :=
  PositiveAffineNorm.cellOperator_agrees (cell n) (cell_length_pos n)
    (cell_real_disjoint n) C h (cell_in_unit n)

structure Tower where
  lo : Op Lo
  hi : Op Hi
  link : Link lo hi
  hlo : Tendsto (normLimitData 1).op atTop (𝓝 lo)
  hhi : Tendsto (normLimitData ∞).op atTop (𝓝 hi)
  nlo : ‖lo‖ ≤ 1
  nhi : ‖hi‖ ≤ 1

theorem tower_exists : Nonempty Tower := by
  obtain ⟨T,hT,h⟩ := exists_common_norm_limit
  exact ⟨⟨T 1,T ∞,h 1 ∞,(hT 1).1,(hT ∞).1,(hT 1).2.1,(hT ∞).2.1⟩⟩

theorem distance_stage {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : Op (Space p)) (hu : Tendsto (normLimitData p).op atTop (𝓝 U)) (n : ℕ) :
    ‖U - (normLimitData p).op n‖ ≤ 2 * PositiveSchedule.delta n := by
  let := space_nontrivial p
  obtain ⟨V,hV,_,_,hd⟩ := (normLimitData p).exists_limit
  rw [← tendsto_nhds_unique hV hu]
  exact hd n

theorem uniform_aux {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : Op (Space p)) (hu : Tendsto (normLimitData p).op atTop (𝓝 U)) (hn : ‖U‖ ≤ 1)
    (n k : ℕ) (C G : MatrixOp (dim (n+1+k)))
    (hC : Bound (weights (n+1+k)) C 1) (hG : Bound (weights (n+1+k)) G 1)
    (he : Bound (weights (n+1+k)) (G-C) (splitError PositiveSchedule.gamma (n+1) k))
    (q : ℂ[X]) (hq : aeval (normStages (n+1+k)).op (X^2*q) = G)
    (hc : Assembler.coeffCost (X^2*q) ≤ 2 * PositiveSchedule.coeffBudget (normStages (n+1+k))) :
    ‖aeval U (X^2*q) - realize (n+1+k) C hC‖ ≤
      PositiveSchedule.rate (n+1) / 2 * PositiveSchedule.margin (n+1) (normStages (n+1)) := by
  let := space_nontrivial p
  let N := n+1+k
  let ε := splitError PositiveSchedule.gamma (n+1) k
  let γ := PositiveSchedule.gamma N
  have hg : 0 < γ := (PositiveSchedule.states N).gamma_pos
  have he0 : 0 ≤ ε := he.1
  have hd := realize_sub_le (p := p) N C G hC hG (show 0 < ε+γ by linarith)
    (he.mono (fun i => (cell_length_pos N i).le) (show ε ≤ ε+γ by linarith))
  have ht : ‖aeval U (X^2*q) - realize N G hG‖ ≤ γ := by
    rw [← realize_polynomial_eq N (normStages N) G hG q hq]
    apply (Limit.norm_aeval_sub_le U ((normLimitData p).op N) hn
      ((normLimitData p).contract N) (X^2*q)).trans
    exact (mul_le_mul hc (distance_stage U hu N) (norm_nonneg _) (by
      have := PositiveSchedule.coeffBudget_ge_one (normStages N)
      change 0 ≤ 2 * PositiveSchedule.coeffBudget (normStages N)
      linarith)).trans (PositiveSchedule.polynomial_budget N)
  have htri := dist_triangle (aeval U (X^2*q)) (realize (p := p) N G hG) (realize N C hC)
  simp only [dist_eq_norm] at htri
  have hb := PositiveSchedule.split_and_limit_budget (n+1) k
  change ε + γ ≤ PositiveSchedule.rate (n+1) / 4 * PositiveSchedule.margin (n+1) (normStages (n+1)) at hb
  linarith

def cost (n : ℕ) := PositiveSchedule.rate (n+1) / 2 *
    PositiveSchedule.margin (n+1) (normStages (n+1))

theorem Tower.uniform (W : Tower) (n k : ℕ)
    (C : MatrixOp (dim (n+1+k))) (hC : Bound (weights (n+1+k)) C 1)
    (hs : ∃ G ∈ squareIdeal (normStages (n+1+k)).op, Bound (weights (n+1+k)) G 1 ∧
      Bound (weights (n+1+k)) (G-C) (splitError PositiveSchedule.gamma (n+1) k)) :
    ∃ q : ℂ[X], ‖aeval W.lo (X^2*q) - realize (n+1+k) C hC‖ ≤ cost n ∧
      ‖aeval W.hi (X^2*q) - realize (n+1+k) C hC‖ ≤ cost n := by
  obtain ⟨G,hi,hG,he⟩ := hs
  obtain ⟨q,hq,hc⟩ := PositiveSchedule.coeffBudget_spec (normStages (n+1+k)) G hi hG
  exact ⟨q,uniform_aux W.lo W.hlo W.nlo n k C G hC hG he q hq hc,
    uniform_aux W.hi W.hhi W.nhi n k C G hC hG he q hq hc⟩
end Beyond


end

/- Module Exact -/
/-! Exact interpolation formulated by endpoint actions, independent of a named lattice. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Scale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  j : E →L[ℂ] Lo
  inj : Function.Injective j
  i : Hi →L[ℂ] E
  represent : ∀ u, j (i u) =ᵐ[μ] u
  exactness : ∀ (A : Op Lo) (B : Op Hi), Link A B → ∀ r : ℝ, ‖A‖ ≤ r → ‖B‖ ≤ r →
    ∃ R : Op E, (∀ x, j (R x) = A (j x)) ∧ ‖R‖ ≤ r

namespace Scale
variable (D : Scale E)

def Acts (A : Op Lo) (R : Op E) := ∀ x, D.j (R x) = A (D.j x)

theorem estimate {A : Op Lo} {B : Op Hi} (h : Link A B) {r : ℝ}
    (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) {R : Op E} (hR : D.Acts A R) : ‖R‖ ≤ r := by
  obtain ⟨R',h',hbound⟩ := D.exactness A B h r ha hb
  have e : R = R' := ContinuousLinearMap.ext fun x => D.inj ((hR x).trans (h' x).symm)
  rwa [e]

theorem sub {A C : Op Lo} {R V : Op E} (h : D.Acts A R) (k : D.Acts C V) :
    D.Acts (A-C) (R-V) := by
  intro x
  rw [sub_apply, map_sub, h x, k x, sub_apply]

theorem power {A : Op Lo} {R : Op E} (h : D.Acts A R) (n : ℕ) :
    D.Acts (A^n) (R^n) := by
  intro x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

theorem poly {A : Op Lo} {R : Op E} (h : D.Acts A R) (q : ℂ[X]) :
    D.Acts (aeval A q) (aeval R q) := by
  intro x
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, add_apply, add_apply, map_add, hq, hr]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, smul_apply, map_smul]
    rw [D.power h n x]

theorem on_bounded {A : Op Lo} {B : Op Hi} {R : Op E} (h : D.Acts A R)
    (k : Link A B) (u : Hi) : R (D.i u) = D.i (B u) := by
  apply D.inj
  rw [h]
  exact Lp.ext ((k _ u (D.represent u)).trans (D.represent _).symm)

theorem decay {W : Tower} {R : Op E} (h : D.Acts W.lo R) : Decay.FastDecay R := by
  intro ε he
  obtain ⟨n,hn⟩ := (rate_tendsto.eventually_lt_const he).exists
  have b {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : Op (Space p))
      (hu : Tendsto (normLimitData p).op atTop (𝓝 U)) (hU : ‖U‖ ≤ 1) :
      ‖U ^ dim n‖ ≤ ε ^ dim n := by
    let := space_nontrivial p
    let Z := normLimitData p
    exact (Limit.fast_power_bound U (Z.op n) hU (Z.contract n) (dim n) (Z.nilpotent n)
      (PositiveSchedule.rate n) ((mul_le_mul_of_nonneg_left (distance_stage U hu n)
        (by positivity : (0 : ℝ) ≤ dim n)).trans (PositiveSchedule.power_budget n))).trans
      (pow_le_pow_left₀ (Z.root_nonneg n) hn.le _)
  exact ⟨dim n,PositiveSchedule.dim_pos n,D.estimate (W.link.pow (dim n))
    (b W.lo W.hlo W.nlo) (b W.hi W.hhi W.nhi) (D.power h _)⟩

theorem lift_stage (n : ℕ) (C : MatrixOp (dim n)) (hC : Bound (weights n) C 1) :
    ∃ R : Op E, D.Acts (realize n C hC) R ∧ ‖R‖ ≤ 1 :=
  D.exactness _ _ (link_matrix n C hC) 1 (realize_norm _ _ _) (realize_norm _ _ _)

theorem lift_limit (W : Tower) : ∃ R : Op E, D.Acts W.lo R ∧ ‖R‖ ≤ 1 :=
  D.exactness _ _ W.link 1 W.nlo W.nhi

theorem lift_close {W : Tower} {R : Op E} (h : D.Acts W.lo R) (n k : ℕ)
    (C : MatrixOp (dim (n+1+k))) (hC : Bound (weights (n+1+k)) C 1)
    (hs : ∃ G ∈ squareIdeal (normStages (n+1+k)).op, Bound (weights (n+1+k)) G 1 ∧
      Bound (weights (n+1+k)) (G-C) (splitError PositiveSchedule.gamma (n+1) k)) :
    ∃ (V : Op E) (q : ℂ[X]), D.Acts (realize (n+1+k) C hC) V ∧ ‖V‖ ≤ 1 ∧
      ‖aeval R (X^2*q) - V‖ ≤ cost n := by
  obtain ⟨V,hV,b⟩ := D.lift_stage _ C hC
  obtain ⟨q,hq,hq'⟩ := W.uniform n k C hC hs
  exact ⟨V,q,hV,b,D.estimate ((W.link.poly _).sub (link_matrix _ C hC)) hq hq'
    (D.sub (D.poly h _) hV)⟩

end Scale
end Beyond


end

/- Module MeasureTest -/
/-! Integral representation on step functions. Adapted from KomorebiLp.FiniteLpFunctional
    in v1.1.1. Only countable additivity on indicators is needed. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Set FiniteLpFunctional
open scoped Function

def Normal (φ : Hi →L[ℂ] ℂ) : Prop :=
  ∀ (f : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (f i)), Pairwise (Disjoint on f) →
  HasSum (fun i => φ (ind (p := ∞) (f i) (hm i))) (φ (ind (⋃ i, f i) (MeasurableSet.iUnion hm)))

private noncomputable def dualMeasure (φ : Hi →L[ℂ] ℂ) (hp : Normal φ) : ComplexMeasure ℝ := by
  classical
  refine ⟨fun s => if hs : MeasurableSet s then φ (ind s hs) else 0, ?_, ?_, ?_⟩
  · simp [FiniteLpFunctional.ind, MeasurableSet.empty]
  · intro s hs
    simp [hs]
  · intro f hm hd
    simpa only [dite_eq_left (hm _), dite_eq_left (MeasurableSet.iUnion hm)] using
      hp f hm hd

private theorem dualMeasure_measurable (φ : Hi →L[ℂ] ℂ) (hp : Normal φ)
    (s : Set ℝ) (hs : MeasurableSet s) : dualMeasure φ hp s = φ (ind s hs) := by
  classical
  simp [dualMeasure, hs]

private theorem dualMeasure_ac (φ : Hi →L[ℂ] ℂ) (hp : Normal φ) :
    dualMeasure φ hp ≪ᵥ μ.toENNRealVectorMeasure := by
  intro s hs
  by_cases hms : MeasurableSet s
  · have hnull : μ s = 0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable hms] using hs
    have hz : ind (p := ∞) s hms = 0 := by
      apply Lp.ext
      have h := ae_iff.mpr (show μ {x | ¬ x ∉ s} = 0 by simpa using hnull)
      filter_upwards [indicatorConstLp_coeFn (p := ∞) (c := (1 : ℂ)) (hs := hms)
        (hμs := measure_ne_top μ s), Lp.coeFn_zero ℂ ∞ μ, h] with x hx hy hx'
      rw [ind, hx, hy, indicator_of_notMem hx']
      rfl
    rw [dualMeasure_measurable φ hp s hms, hz, map_zero]
  · exact (dualMeasure φ hp).not_measurable hms

/-- On every finite cell, a normal functional is the integral against an (L^1) density. -/
theorem exists_density_on_indicators (φ : Hi →L[ℂ] ℂ) (hp : Normal φ) :
    ∃ g : Space 1, ∀ s (hs : MeasurableSet s), φ (ind s hs) = ∫ t in s, g t ∂μ := by
  let ν := dualMeasure φ hp
  let g := ν.rnDeriv μ
  have hg := ν.integrable_rnDeriv μ
  have hac := (ComplexMeasure.absolutelyContinuous_ennreal_iff ν μ.toENNRealVectorMeasure).mp
    (dualMeasure_ac φ hp)
  let x := (memLp_one_iff_integrable.mpr hg).toLp g
  refine ⟨x, fun s hs => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg))),
    ← dualMeasure_measurable φ hp s hs]
  change ν s = ∫ t in s, g t ∂μ
  apply Complex.ext
  · have h := congrArg (fun v : SignedMeasure ℝ => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq ν.re μ hac.1)
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
    rw [← RCLike.re_eq_complex_re, ← integral_re hg.integrableOn]
    exact h.symm
  · have h := congrArg (fun v : SignedMeasure ℝ => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq ν.im μ hac.2)
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
    rw [← RCLike.im_eq_complex_im, ← integral_im hg.integrableOn]
    exact h.symm


end Beyond


end

/- Module Core -/
/-! Norm transitivity from the interval tower, exactness and two approximation properties. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Scale
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Scale E)

def proj (n : ℕ) (x : E) : E := D.i (render n (values n (D.j x)))

/-- Two tests on the space, independent of the operator. -/
structure Regular : Prop where
  indicators : ∀ φ : E →L[ℂ] ℂ, Normal (φ.comp D.i)
  averages : ∀ x, Tendsto (fun n => D.proj n x) atTop (𝓝 x)

theorem functional (reg : D.Regular) (φ : E →L[ℂ] ℂ) (hne : φ ≠ 0) :
    ∃ g : Lo, g ≠ 0 ∧ ∀ n (v : K (dim n)),
    φ (D.i (render n v)) = pair (weights n) v (values n g) := by
  obtain ⟨g,hg⟩ := Beyond.exists_density_on_indicators _ (reg.indicators φ)
  have H := FiniteLpFunctional.density_on_render (φ.comp D.i) g hg
  refine ⟨g,?_,H⟩
  intro hz
  apply hne
  apply ContinuousLinearMap.ext
  intro x
  have he : ∀ n, φ (D.proj n x) = 0 := by
    intro n
    change (φ.comp D.i) (render n (values n (D.j x))) = 0
    rw [H, hz]
    have hv : values n (⇑(0 : Space 1)) = 0 := by
      apply PiLp.ext
      intro i
      rw [values_apply, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℂ 1 μ))]
      simp
    rw [hv]
    simp [pair]
  exact tendsto_nhds_unique (φ.continuous.continuousAt.tendsto.comp (reg.averages x))
    (tendsto_const_nhds.congr fun n => (he n).symm)

theorem normalized {W : Tower} {R : Op E} (h : D.Acts W.lo R) (reg : D.Regular)
    (x : E) (φ : E →L[ℂ] ℂ) (g : Lo) (hx : ‖D.j x‖ = 1) (hg : ‖g‖ = 1)
    (hφg : ∀ n (v : K (dim n)), φ (D.i (render n v)) = pair (weights n) v (values n g)) :
    ∃ r : ℂ[X], 0 < (φ (aeval R r x)).re := by
  let H := 2 * (1 + ‖φ‖ * ‖x‖)
  have hH : 0 < H := by dsimp [H]; positivity
  have hrate : Tendsto (fun n => H * PositiveSchedule.rate (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := H)).mul
      (rate_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlarge : ∀ᶠ n in atTop, ‖D.j x - PositiveStepFunctions.average n (D.j x)‖ < 1 / 64 ∧
      ‖g - PositiveStepFunctions.average n g‖ < 1 / 64 ∧ H * PositiveSchedule.rate (n + 1) < 1 := by
    exact ((eventually_small_error (D.j x)).eventually_lt_const (by norm_num)).and
      (((eventually_small_error g).eventually_lt_const (by norm_num)).and
        (hrate.eventually_lt_const (by norm_num)))
  obtain ⟨n, hfn, hgn, hr⟩ := hlarge.exists
  let m := PositiveSchedule.margin (n+1) (normStages (n+1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..
  have hclose (k : ℕ) : ∃ (A : Op E) (r : ℂ[X]), ‖A‖ ≤ 1 ∧
      m / 2 ≤ (φ (A (D.proj (n+1+k) x))).re ∧ ‖aeval R r - A‖ ≤ m / 2 / H := by
    obtain ⟨C,hC,hsep,hsplit⟩ := exists_stage_separator n k (D.j x) g hx hg hfn.le hgn.le
    obtain ⟨V,q,hV,hb,he⟩ := D.lift_close (W := W) h n k C hC hsplit
    refine ⟨V,X^2*q,hb,?_,he.trans ?_⟩
    · rw [proj, D.on_bounded hV (link_matrix _ C hC), realize_render, hφg]
      exact hsep
    · change PositiveSchedule.rate (n+1) / 2 * m ≤ m / 2 / H
      apply (le_div_iff₀ hH).2
      have hh := mul_le_mul_of_nonneg_right hr.le hm.le
      linarith only [hh, show PositiveSchedule.rate (n+1) / 2 * m * H =
        H * PositiveSchedule.rate (n+1) * m / 2 by ring]
  choose A r hA hpairs herr using hclose
  have havg : Tendsto (fun k => D.proj (n+1+k) x) atTop (𝓝 x) := by
    simp_rw [Nat.add_comm (n+1)]
    exact (reg.averages x).comp (tendsto_add_atTop_nat (n+1))
  let w : Limit.Witness R x φ :=
    ⟨fun k => D.proj (n+1+k) x,A,r,m/2,by positivity,havg,hA,hpairs,herr⟩
  exact w.exists_positive

theorem cyclic {W : Tower} {R : Op E} (h : D.Acts W.lo R) (reg : D.Regular) :
    Limit.NoInvariant R := by
  apply Limit.noInvariant_of_separates
  intro x φ hx hφ
  have hjx : D.j x ≠ 0 := fun e => hx (D.inj (e.trans (map_zero D.j).symm))
  let a := ‖D.j x‖⁻¹
  have hx₀ := norm_pos_iff.mpr hjx
  have ha : 0 < a := inv_pos.mpr hx₀
  have hxn : ‖D.j ((a : ℂ) • x)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ hx₀.ne'
  obtain ⟨g,hg,hφg⟩ := D.functional reg φ hφ
  let b := ‖g‖⁻¹
  have hg₀ := norm_pos_iff.mpr hg
  have hb : 0 < b := inv_pos.mpr hg₀
  have hgn : ‖(b : ℂ) • g‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact inv_mul_cancel₀ hg₀.ne'
  have hs (n : ℕ) (v : K (dim n)) :
      ((b : ℂ) • φ) (D.i (render n v)) =
        pair (weights n) v (values n (↑((b : ℂ) • g) : ℝ → ℂ)) := by
    rw [smul_apply,hφg]
    rw [← integral_render_mul (p := 1) n v ((Lp.memLp g).integrable le_rfl),
        ← integral_render_mul (p := 1) n v ((Lp.memLp ((b : ℂ) • g)).integrable le_rfl)]
    rw [smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (b : ℂ) g] with t ht
    rw [ht, Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ := D.normalized (W := W) h reg _ ((b : ℂ) • φ) _ hxn hgn hs
  refine ⟨r, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hr
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hr ha.le) hb.le

end Scale
end Beyond


end

/- Module Regular -/
/-! Derive the two tests from density of bounded functions and the bounded
    convergence criterion for order continuity. The indicator argument adapts
    the finite-union proof of KomorebiLp.FiniteLpFunctional. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Set FiniteLpFunctional
open scoped Function symmDiff

theorem avg_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (c : ℂ) (f : Space p) :
    PositiveStepFunctions.average n (c • f) = c • PositiveStepFunctions.average n f := by
  have hv : values n (↑(c • f) : ℝ → ℂ) = c • values n f := by
    apply PiLp.ext
    intro i
    simp only [values_apply, PiLp.smul_apply, smul_eq_mul]
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  rw [PositiveStepFunctions.average,hv,PositiveStepFunctions.average]
  exact (StepSpace.stepLinear (p := p) (μ := μ) (region n) (region_measurable n)
    (fun i => measure_ne_top μ (region n i))).map_smul c (WithLp.toLp p (values n f).ofLp)

def avgMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : Op (Space p) :=
  LinearMap.mkContinuous
    ({ toFun := PositiveStepFunctions.average n
       map_add' := by
         intro f g
         have h := average_sub n (f+g) g
         rw [add_sub_cancel_right] at h
         exact (sub_eq_iff_eq_add.mp h.symm)
       map_smul' := avg_smul n } : Space p →ₗ[ℂ] Space p)
    1 (fun f => by rw [one_mul]; exact average_norm_le n f)

theorem avg_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : ‖avgMap p n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact average_norm_le n f

theorem avg_link (n : ℕ) : Link (avgMap 1 n) (avgMap ∞ n) := by
  intro f g e
  change (render n (values n f) : Lo) =ᵐ[μ] (render n (values n g) : Hi)
  rw [values_congr n e]
  exact (render_coe _ _).trans (render_coe _ _).symm

namespace Scale
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Scale E)

def BoundedConvergence : Prop :=
  ∀ {I : Type} (l : Filter I) (u : I → Hi) (v : Hi) (M : ℝ),
    (∀ k, ‖u k‖ ≤ M) →
    Tendsto (fun k => D.j (D.i (u k))) l (𝓝 (D.j (D.i v))) →
    Tendsto (fun k => D.i (u k)) l (𝓝 (D.i v))

theorem proj_j (n : ℕ) (x : E) : D.j (D.proj n x) = PositiveStepFunctions.average n (D.j x) := by
  apply Lp.ext
  exact (D.represent _).trans ((render_coe _ _).trans (render_coe _ _).symm)

theorem proj_norm (n : ℕ) (x y : E) : ‖D.proj n x - D.proj n y‖ ≤ ‖x-y‖ := by
  obtain ⟨R,hR,b⟩ := D.exactness _ _ (avg_link n) 1 (avg_norm _ _) (avg_norm _ _)
  have e (z : E) : D.proj n z = R z := D.inj ((D.proj_j n z).trans (hR z).symm)
  rw [e,e,← map_sub]
  exact (R.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right b (norm_nonneg (x-y)))

theorem proj_i (n : ℕ) (u : Hi) : D.proj n (D.i u) = D.i (PositiveStepFunctions.average n u) := by
  rw [proj,values_congr n (D.represent u)]
  rfl

theorem averages_of_bounded (h : D.BoundedConvergence) (hd : DenseRange D.i) (x : E) :
    Tendsto (fun n => D.proj n x) atTop (𝓝 x) := by
  have conv (u : Hi) : Tendsto (fun n => D.proj n (D.i u)) atTop (𝓝 (D.i u)) := by
    simp_rw [D.proj_i]
    apply h atTop _ u ‖u‖ (fun n => average_norm_le n u)
    simp_rw [← D.proj_i, D.proj_j]
    exact average_tendsto ENNReal.one_ne_top _
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp (hd x) (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (conv u) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h₁ := dist_triangle (D.proj n x) (D.proj n (D.i u)) x
  have h₂ := dist_triangle (D.proj n (D.i u)) (D.i u) x
  have h₃ := hN n hn
  have h₄ := D.proj_norm n x (D.i u)
  rw [dist_comm x] at hu
  simp only [dist_eq_norm] at h₁ h₂ h₃ hu ⊢
  linarith [norm_sub_rev (D.i u) x]

private theorem ind_finset_union (f : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    ind (p := ∞) (⋃ i ∈ s, f i) (s.measurableSet_biUnion fun i _ => hm i) =
      ∑ i ∈ s, ind (p := ∞) (f i) (hm i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | insert i s hi ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hij : Disjoint (f i) (⋃ j ∈ s, f j) := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
      exact hd fun h => hi (h ▸ hj)
    rw [← ih]
    exact indicatorConstLp_disjoint_union (hm i) (s.measurableSet_biUnion fun j _ => hm j)
      _ _ hij 1

theorem indicator_normal (hb : D.BoundedConvergence) (φ : E →L[ℂ] ℂ) : Normal (φ.comp D.i) := by
  intro f hm hd
  let U (s : Finset ℕ) := ⋃ i ∈ s, f i
  let V := ⋃ i, f i
  have hU (s : Finset ℕ) : MeasurableSet (U s) := s.measurableSet_biUnion fun i _ => hm i
  have hUV (s : Finset ℕ) : U s ⊆ V := iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion f i
  have hmono : Monotone U := fun _ _ hs => iUnion_mono fun _ => iUnion_mono' fun h => ⟨hs h, le_rfl⟩
  have hV : (⋃ s, U s) = V := by
    refine (iUnion_subset hUV).antisymm ?_
    apply iUnion_subset
    intro i x hx
    exact mem_iUnion_of_mem {i} (mem_iUnion_of_mem i (mem_iUnion_of_mem (Finset.mem_singleton_self i) hx))
  have ht : Tendsto (fun s => μ (U s)) atTop (𝓝 (μ V)) := by
    change Tendsto ((⇑μ) ∘ U) atTop (𝓝 (μ V))
    rw [← hV]
    exact tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hdiff : Tendsto (fun s => μ (U s ∆ V)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s => μ V - μ (U s)) atTop (𝓝 0) :=
      (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top μ V) (fun s => measure_mono (hUV s))).mpr ht
    apply hsub.congr
    intro s
    rw [symmDiff_of_le (hUV s), measure_sdiff (hUV s) (hU s).nullMeasurableSet (measure_ne_top μ _)]

  have re (s : Set ℝ) (hs : MeasurableSet s) :
      D.j (D.i (ind s hs)) = ind (p := 1) s hs := by
    apply Lp.ext
    exact (D.represent _).trans (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)
  have bd (s : Set ℝ) (hs : MeasurableSet s) : ‖ind (p := ∞) s hs‖ ≤ 1 := by
    have b : ∀ᵐ t ∂μ, ‖ind (p := ∞) s hs t‖ ≤ 1 := by
      filter_upwards [indicatorConstLp_coeFn (p := ∞) (c := (1 : ℂ))
        (hs := hs) (hμs := measure_ne_top μ s)] with t ht
      rw [ind,ht]
      by_cases h : t ∈ s <;> simp [Set.indicator,h]
    simpa using Lp.norm_le_of_ae_bound zero_le_one b
  have hv := tendsto_indicatorConstLp_set (p := (1 : ℝ≥0∞)) (hs := MeasurableSet.iUnion hm)
    (hμs := measure_ne_top μ V) (ht := hU) (hμt := fun s => measure_ne_top μ (U s))
    (c := (1 : ℂ)) ENNReal.one_ne_top hdiff
  have ht' := hb atTop (fun s => ind (U s) (hU s)) (ind V (MeasurableSet.iUnion hm)) 1
    (fun s => bd _ _) (by simp_rw [re]; exact hv)
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, (φ.comp D.i) (ind (f i) (hm i))) atTop _
  apply (φ.continuous.continuousAt.tendsto.comp ht').congr
  intro s
  change (φ.comp D.i) (ind (U s) (hU s)) = _
  rw [show ind (p := ∞) (U s) (hU s) = _ from ind_finset_union f hm hd s, map_sum]

theorem regular_of_bounded (h : D.BoundedConvergence) (hd : DenseRange D.i) : D.Regular :=
  ⟨D.indicator_normal h,D.averages_of_bounded h hd⟩
end Scale
end Beyond


end

/- Module Dual -/
/-! A dual-pair theorem. The tightness hypothesis involves all endpoint contractions,
    without mentioning the chosen tower, polynomials or invariant subspaces. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem compose_link {A C : Op Lo} {B D : Op Hi} (h : Link A B) (k : Link C D) :
    Link (A*C) (B*D) := fun f g e => h _ _ (k f g e)

namespace Scale
variable (D : Scale E)
def Tight (x : E) (φ : E →L[ℂ] ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (z : E) (A : Op Lo) (B : Op Hi),
    Link A B → ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → D.j z = A (D.j x) → ‖D.j z‖ < δ → ‖φ z‖ < ε

def Projectible (x : E) (φ : E →L[ℂ] ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (A : Op Lo) (B : Op Hi) (V : Op E),
    Link A B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → D.Acts A V →
      ‖φ (V x) - φ (V (D.proj n x))‖ < ε

theorem projectible_tight (x : E) (φ : E →L[ℂ] ℂ) (h : D.Tight x φ) :
    D.Projectible x φ := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := h ε hε
  filter_upwards [(eventually_small_error (D.j x)).eventually_lt_const hδ] with n hn
  intro A B V hab ha hb' hv
  have bd {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
      {C Z : Op G} (hc : ‖C‖ ≤ 1) (hz : ‖Z‖ ≤ 1) : ‖C-C*Z‖ ≤ 2 := by
    have hcz := (norm_mul_le C Z).trans (mul_le_mul hc hz (norm_nonneg _) zero_le_one)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [← map_sub]
  apply hb _ _ _ (hab.sub (compose_link hab (avg_link n)))
    (bd ha (avg_norm _ n)) (bd hb' (avg_norm _ n))
  · rw [map_sub,hv,hv,D.proj_j,sub_apply,mul_apply_eq_comp]
    rfl
  · rw [map_sub,hv,hv,D.proj_j,← map_sub]
    apply (A.le_opNorm _).trans_lt
    simpa using (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      (show 1 * ‖D.j x - PositiveStepFunctions.average n (D.j x)‖ < δ by simpa using hn)

theorem projectible_norm (x : E) (φ : E →L[ℂ] ℂ) (h : D.Regular) : D.Projectible x φ := by
  intro ε hε
  have ht : Tendsto (fun n => ‖φ‖ * ‖x - D.proj n x‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖φ‖)).mul
      ((tendsto_const_nhds (x := x)).sub (h.averages x)).norm
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro A B V hab ha hb hv
  rw [← map_sub,← map_sub]
  have hV := D.estimate hab ha hb hv
  apply (φ.le_opNorm _).trans_lt
  apply lt_of_le_of_lt _ hn
  exact mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans (by
    simpa using mul_le_mul_of_nonneg_right hV (norm_nonneg (x - D.proj n x)))) (norm_nonneg _)

theorem square_test {W : Tower} {R : Op E} (h : D.Acts W.lo R)
    (x : E) (φ : E →L[ℂ] ℂ) (g : Lo) (hx : ‖D.j x‖ = 1) (hg : ‖g‖ = 1)
    (hφg : ∀ n (v : K (dim n)), φ (D.i (render n v)) = pair (weights n) v (values n g))
    (hp : D.Projectible x φ) :
    ∃ q : ℂ[X], 0 < (φ (aeval R (X^2*q) x)).re := by
  let H := 8 * (1 + ‖φ‖ * ‖x‖)
  have hH : 0 < H := by dsimp [H]; positivity
  have hrate : Tendsto (fun n => H * PositiveSchedule.rate (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := H)).mul
      (rate_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlarge : ∀ᶠ n in atTop, ‖D.j x - PositiveStepFunctions.average n (D.j x)‖ < 1 / 64 ∧
      ‖g - PositiveStepFunctions.average n g‖ < 1 / 64 ∧ H * PositiveSchedule.rate (n + 1) < 1 := by
    exact ((eventually_small_error (D.j x)).eventually_lt_const (by norm_num)).and
      (((eventually_small_error g).eventually_lt_const (by norm_num)).and
        (hrate.eventually_lt_const (by norm_num)))
  obtain ⟨n, hfn, hgn, hr⟩ := hlarge.exists
  let m := PositiveSchedule.margin (n+1) (normStages (n+1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..

  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp (m/8) (by positivity))
  let k := N
  have hk := hN (n+1+k) (by dsimp [k]; omega)
  obtain ⟨C,hC,hsep,hsplit⟩ := exists_stage_separator n k (D.j x) g hx hg hfn.le hgn.le
  obtain ⟨V,q,hV,hb,he⟩ := D.lift_close (W := W) h n k C hC hsplit
  have hv : m/2 ≤ (φ (V (D.proj (n+1+k) x))).re := by
    rw [proj, D.on_bounded hV (link_matrix _ C hC),realize_render,hφg]
    exact hsep
  have hd := hk _ _ V (link_matrix _ C hC) (realize_norm _ _ _) (realize_norm _ _ _) hV
  let P := aeval R (X^2*q)
  have h₀ : ‖φ (P x) - φ (V x)‖ ≤ m/8 := by
    rw [← map_sub, ← sub_apply]
    apply (φ.le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (((P-V).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _)).trans
    have hr0 : 0 ≤ PositiveSchedule.rate (n+1) := by unfold PositiveSchedule.rate; positivity
    have hsmall : ‖φ‖ * ‖x‖ * PositiveSchedule.rate (n+1) ≤ 1/4 := by
      dsimp [H] at hr
      linarith
    change ‖φ‖ * (PositiveSchedule.rate (n+1) / 2 * m * ‖x‖) ≤ m / 8
    linarith only [mul_le_mul_of_nonneg_right hsmall hm.le]
  have a := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₀)).1
  have b := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd.le)).1
  rw [Complex.sub_re] at a b
  refine ⟨q,?_⟩
  change 0 < (φ (P x)).re
  linarith
end Scale
end Beyond


end

/- Module Main -/
/-! Existence, topology, and density of every tail for an exact interpolation couple. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def Tests (R : Op E) (B : E →L[ℂ] F →L[ℂ] ℂ) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ y : F, y ≠ 0 → ∃ q : ℂ[X], 0 < (B (aeval R (X^2*q) x) y).re

theorem Tests.transpose {R : Op E} {B : E →L[ℂ] F →L[ℂ] ℂ}
    (h : Tests R B) {S : Op F} (had : ∀ x y, B (R x) y = B x (S y)) : Tests S B.flip := by
  intro y hy x hx
  obtain ⟨q,hq⟩ := h x hx y hy
  exact ⟨q,by rw [WeakEndpoint.pairing_polynomial B R S had] at hq; exact hq⟩

theorem square_ne_zero {R : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    (h : ∃ q : ℂ[X], 0 < (φ (aeval R (X^2*q) x)).re) : R x ≠ 0 := by
  obtain ⟨q,hq⟩ := h
  intro e
  rw [mul_comm, map_mul, map_pow, aeval_X, mul_apply_eq_comp,pow_two,mul_apply_eq_comp,e] at hq
  simp at hq

theorem Tests.tail [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {R : Op E} {B : E →L[ℂ] F →L[ℂ] ℂ}
    (h : Tests R B) (x : E) (hx : x ≠ 0) (m : ℕ) :
    Dense (Set.range (WeakEndpoint.weakOrbit B R ((R^m) x))) := by
  apply WeakEndpoint.dense_orbit_of_separates
  intro y hy
  have hn : (R^m) x ≠ 0 := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact square_ne_zero (φ := B.flip y) (h _ ih y hy)
  obtain ⟨q,hq⟩ := h _ hn y hy
  exact ⟨X^2*q,hq⟩

theorem Tests.moments {R : Op E} {B : E →L[ℂ] F →L[ℂ] ℂ}
    (h : Tests R B) (x : E) (hx : x ≠ 0) (y : F) (hy : y ≠ 0) (m : ℕ) :
    ∃ k ≥ m, B ((R^k) x) y ≠ 0 := by
  have hn : (R^m) x ≠ 0 := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact square_ne_zero (φ := B.flip y) (h _ ih y hy)
  obtain ⟨q,hq⟩ := h _ hn y hy
  by_contra! hz
  have : B.flip y (aeval R (X^2*q) ((R^m) x)) = 0 := by
    rw [Polynomial.aeval_eq_sum_range,sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_apply,map_smul,← mul_apply_eq_comp,← pow_add]
    change _ • B ((R^(i+m)) x) y = 0
    rw [hz _ (by omega),smul_zero]
  change B _ y = 0 at this
  rw [this] at hq
  simp at hq

namespace Scale
variable (D : Scale E)

structure DualModel (B : E →L[ℂ] F →L[ℂ] ℂ) where
  j : F →L[ℂ] Lo
  inj : Function.Injective j
  step : ∀ y n (v : K (dim n)), B (D.i (render n v)) y =
    pair (weights n) v (values n (j y))
  tight : ∀ x y, D.Tight x (B.flip y)

theorem tests {W : Tower} {R : Op E} (h : D.Acts W.lo R)
    (B : E →L[ℂ] F →L[ℂ] ℂ) (Y : D.DualModel B) : Tests R B := by
  intro x hx y hy
  have hjx : D.j x ≠ 0 := fun e => hx (D.inj (e.trans (map_zero D.j).symm))
  have hjy : Y.j y ≠ 0 := fun e => hy (Y.inj (e.trans (map_zero Y.j).symm))
  let a := ‖D.j x‖⁻¹
  let b := ‖Y.j y‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hjx)
  have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr hjy)
  have hxn : ‖D.j ((a : ℂ) • x)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hjx).ne'
  have hyn : ‖Y.j ((b : ℂ) • y)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hjy).ne'
  obtain ⟨q,hq⟩ := D.square_test (W := W) h _ (B.flip ((b : ℂ) • y)) _ hxn hyn
    (Y.step _) (D.projectible_tight _ _ (Y.tight _ _))
  refine ⟨q,?_⟩
  change 0 < (B (aeval R (X^2*q) ((a : ℂ) • x)) ((b : ℂ) • y)).re at hq
  simp only [map_smul,smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hq
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hq hb.le) ha.le

theorem dense_of_cyclic {W : Tower} {R : Op E} (h : D.Acts W.lo R)
    (hc : Limit.NoInvariant R) : DenseRange D.i := by
  let M := D.i.toLinearMap.range
  have hi : Set.MapsTo R (M : Set E) (M : Set E) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨W.hi u,(D.on_bounded h W.link u).symm⟩
  have hm : Set.MapsTo R (M.topologicalClosure : Set E) (M.topologicalClosure : Set E) := by
    simpa only [Submodule.topologicalClosure_coe] using hi.closure R.continuous
  have hne : M.topologicalClosure ≠ ⊥ := by
    intro he
    let := space_nontrivial ∞
    obtain ⟨u,hu⟩ := exists_ne (0 : Hi)
    have hmem : D.i u ∈ M.topologicalClosure := M.le_topologicalClosure ⟨u,rfl⟩
    have hz : D.i u = 0 := by simpa [he] using hmem
    apply hu
    apply Lp.ext
    have eq := (D.represent u).symm
    rw [hz,map_zero] at eq
    exact eq.trans ((Lp.coeFn_zero ℂ 1 μ).trans (Lp.coeFn_zero ℂ ∞ μ).symm)
  have top := (hc M.topologicalClosure M.isClosed_topologicalClosure
    (fun _ hx => hm hx)).resolve_left hne
  rw [denseRange_iff_closure_range]
  change closure (M : Set E) = Set.univ
  rw [← Submodule.topologicalClosure_coe,top,Submodule.top_coe]

theorem main [CompleteSpace E] [Nontrivial E] (W : Tower) :
    ∃ R : Op E, D.Acts W.lo R ∧ ‖R‖ ≤ 1 ∧ spectralRadius ℂ R = 0 ∧
    (∀ x, (∀ᵐ t ∂μ, 0 ≤ D.j x t) → ∀ᵐ t ∂μ, 0 ≤ D.j (R x) t) ∧
    (D.BoundedConvergence → (Limit.NoInvariant R ↔ DenseRange D.i)) ∧
    (∀ (B : E →L[ℂ] F →L[ℂ] ℂ), D.DualModel B → Tests R B) := by
  obtain ⟨R,hR,b⟩ := D.lift_limit W
  refine ⟨R,hR,b,Decay.spectralRadius_eq_zero R (D.decay (W := W) hR),?_,?_,?_⟩
  · intro x hx
    rw [hR]
    exact norm_limit_nonneg 1 W.lo W.hlo _ hx
  · intro hc
    exact ⟨D.dense_of_cyclic (W := W) hR,
      fun hd => D.cyclic (W := W) hR (D.regular_of_bounded hc hd)⟩
  · exact D.tests (W := W) hR
end Scale
end Beyond


end

/- Module RealCase -/
/-! Passing norm cyclicity and integral tests to a compatible real form. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Form (G E : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] where
  inc : G →L[ℝ] E
  takeRe : E →L[ℝ] G
  left : ∀ (z : ℂ) x, takeRe (z • inc x) = (z : ℂ).re • x
  inc_bound : ‖inc‖ ≤ 1
  re_bound : ‖takeRe‖ ≤ 1

namespace Form
variable (D : Form G E) {R : Op E} {V : G →L[ℝ] G}

theorem retract (x : G) : D.takeRe (D.inc x) = x := by simpa using D.left 1 x
theorem ne {x : G} (h : x ≠ 0) : D.inc x ≠ 0 := by
  intro e
  have k := D.retract x
  rw [e,map_zero] at k
  exact h k.symm

theorem powers (hv : ∀ x, D.inc (V x) = R (D.inc x)) (k : ℕ) (x : G) :
    D.inc ((V^k) x) = (R^k) (D.inc x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hv,ih]

theorem shadow (hv : ∀ x, D.inc (V x) = R (D.inc x)) (q : ℂ[X]) (x : G) :
    ∃ p : ℝ[X], aeval V p x = D.takeRe (aeval R q (D.inc x)) := by
  induction q using Polynomial.induction_on' with
  | add q u hq hu =>
    obtain ⟨r, hr⟩ := hq
    obtain ⟨s, hs⟩ := hu
    exact ⟨r+s,by simp only [map_add,add_apply,hr,hs]⟩
  | monomial k c =>
    refine ⟨monomial k c.re,?_⟩
    simp only [aeval_monomial, ← Algebra.smul_def, smul_apply]
    rw [← D.powers hv, D.left]

theorem norm_bound (hv : ∀ x, D.inc (V x) = R (D.inc x)) : ‖V‖ ≤ ‖R‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hi (u : G) : ‖D.inc u‖ ≤ ‖u‖ := (D.inc.le_opNorm u).trans
    (by simpa using mul_le_mul_of_nonneg_right D.inc_bound (norm_nonneg u))
  have hr (u : E) : ‖D.takeRe u‖ ≤ ‖u‖ := (D.takeRe.le_opNorm u).trans
    (by simpa using mul_le_mul_of_nonneg_right D.re_bound (norm_nonneg u))
  calc
    ‖V x‖ = ‖D.takeRe (R (D.inc x))‖ := by rw [← hv, D.retract]
    _ ≤ _ := (hr _).trans ((R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hi _) (norm_nonneg _)))

theorem real_decay [CompleteSpace G] [Nontrivial G] (hv : ∀ x, D.inc (V x) = R (D.inc x))
    (h : Decay.FastDecay R) : spectralRadius ℝ V = 0 := by
  apply Decay.spectralRadius_eq_zero
  intro r hr
  obtain ⟨n,hn,hb⟩ := h r hr
  exact ⟨n,hn,(D.norm_bound (D.powers hv n)).trans hb⟩

theorem dense (hv : ∀ x, D.inc (V x) = R (D.inc x))
    (hR : Limit.NoInvariant R) (x : G) (hx : x ≠ 0) :
    DenseRange (Limit.orbitMap V x) := by
  have h := Limit.dense_orbit_of_noInvariant R hR (D.inc x) (D.ne hx)
  have hs : Function.Surjective D.takeRe := fun y => ⟨D.inc y,D.retract y⟩
  apply (hs.denseRange.comp h D.takeRe.continuous).mono
  rintro _ ⟨q,rfl⟩
  exact D.shadow hv q x

theorem weak_dense (L : Form H F) (hv : ∀ x, D.inc (V x) = R (D.inc x))
    (B : E →L[ℂ] F →L[ℂ] ℂ) (b : G →L[ℝ] H →L[ℝ] ℝ)
    (hb : ∀ x y, b (D.takeRe x) y = (B x (L.inc y)).re)
    (h : Tests R B) (x : G) (hx : x ≠ 0) (m : ℕ) :
    Dense (Set.range (WeakEndpoint.weakOrbit b V ((V^m) x))) := by
  apply WeakEndpoint.dense_orbit_of_separates
  intro y hy
  have hn : (R^m) (D.inc x) ≠ 0 := by
    induction m with
    | zero => simpa using D.ne hx
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact square_ne_zero (φ := B.flip (L.inc y)) (h _ ih _ (L.ne hy))
  obtain ⟨q,hq⟩ := h _ hn _ (L.ne hy)
  obtain ⟨p,hp⟩ := D.shadow hv (X^2*q) ((V^m) x)
  refine ⟨p,?_⟩
  change 0 < b (aeval V p ((V^m) x)) y
  rw [hp,hb,D.powers hv]
  exact hq
end Form
end Beyond


end

/- Module Improve -/
/-! Strict positivity in the dual pairing, fast decay and equality of closed invariant lattices. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [Nontrivial E]

def half (T : Op E) : Op E := ((2 : ℂ)⁻¹) • T
def geom (T : Op E) : Op E := ∑' j : ℕ, half T ^ j
def improve (T : Op E) : Op E := half T * geom T

omit [CompleteSpace E] [Nontrivial E] in
theorem half_bound {T : Op E} (hT : ‖T‖ ≤ 1) : ‖half T‖ ≤ 1/2 := by
  rw [half,norm_smul,norm_inv]
  norm_num
  linarith
omit [Nontrivial E] in
theorem geom_sum {T : Op E} (hT : ‖T‖ ≤ 1) : Summable (fun j : ℕ => half T ^ j) :=
  summable_geometric_of_norm_lt_one ((half_bound hT).trans_lt (by norm_num))

omit [CompleteSpace E] in
theorem geom_bound {T : Op E} (hT : ‖T‖ ≤ 1) : ‖geom T‖ ≤ 2 := by
  have h := half_bound hT
  have hb := tsum_geometric_le_of_norm_lt_one (half T) (h.trans_lt (by norm_num))
  rw [norm_one,sub_self,zero_add] at hb
  apply hb.trans
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

omit [Nontrivial E] in
theorem improve_eq {T : Op E} (hT : ‖T‖ ≤ 1) :
    improve T = geom T - 1 ∧ improve T = geom T * half T := by
  have l : (1-half T)*geom T = 1 := (geom_sum hT).one_sub_mul_tsum_pow
  have r : geom T*(1-half T) = 1 := (geom_sum hT).tsum_pow_mul_one_sub
  rw [sub_mul,one_mul] at l
  rw [mul_sub,mul_one] at r
  unfold improve
  have e : half T * geom T = geom T - 1 := by rw [← l]; abel
  have f : geom T * half T = geom T - 1 := by rw [← r]; abel
  exact ⟨e,e.trans f.symm⟩

theorem improve_pow {T : Op E} (hT : ‖T‖ ≤ 1) (k : ℕ) : ‖improve T ^ k‖ ≤ ‖T ^ k‖ := by
  have hc : Commute (half T) (geom T) := (improve_eq hT).2
  rw [improve,hc.mul_pow]
  apply (norm_mul_le _ _).trans
  rw [half,smul_pow,norm_smul,norm_pow,norm_inv]
  apply (mul_le_mul_of_nonneg_left ((norm_pow_le (geom T) k).trans
    (pow_le_pow_left₀ (norm_nonneg _) (geom_bound hT) k)) (by positivity)).trans
  rw [mul_right_comm,← mul_pow]
  norm_num

theorem improve_decay {T : Op E} (hT : ‖T‖ ≤ 1) (hd : Decay.FastDecay T) :
    Decay.FastDecay (improve T) := by
  intro r hr
  obtain ⟨k,hk,b⟩ := hd r hr
  exact ⟨k,hk,(improve_pow hT k).trans b⟩

def Stable (M : Submodule ℂ E) (A : Op E) := ∀ x ∈ M, A x ∈ M

omit [CompleteSpace E] [Nontrivial E] in
theorem solve_mem {M : Submodule ℂ E} (hc : IsClosed (M : Set E))
    {A : Op E} (ha : Stable M A) {d : ℕ} (hd : ‖A^d‖ < 1) {u : E}
    (hu : u - A u ∈ M) : u ∈ M := by
  have hm (n : ℕ) : u - (A^n) u ∈ M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      simpa only [map_sub,sub_add_sub_cancel] using M.add_mem hu (ha _ ih)
  have hlim : Tendsto (fun j : ℕ => (A^d)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hd
  have hconv : Tendsto (fun j : ℕ => u - ((A^d)^j) u) atTop (𝓝 u) := by
    have h := (ContinuousLinearMap.apply ℂ E u).continuous.continuousAt.tendsto.comp hlim
    simpa using (tendsto_const_nhds (x := u)).sub h
  apply hc.mem_of_tendsto hconv
  exact Eventually.of_forall fun j => by rw [← pow_mul]; exact hm _

theorem stable_iff {T : Op E} (hT : ‖T‖ ≤ 1) (hd : Decay.FastDecay T)
    {M : Submodule ℂ E} (hc : IsClosed (M : Set E)) : Stable M (improve T) ↔ Stable M T := by
  have H := (improve_eq hT).1
  have ha : improve T - improve T * half T = half T := by
    have b := (improve_eq hT).2
    rw [H] at b
    rw [H,sub_mul,one_mul,← b]
    abel
  have hb : improve T - half T * improve T = half T := by
    rw [H,mul_sub,mul_one]
    change geom T - 1 - (improve T - half T) = half T
    rw [H]; abel
  constructor
  · intro h x hx
    obtain ⟨d,hd',hd''⟩ := improve_decay hT hd (1/2) (by norm_num)
    have ht : ‖(-improve T)^d‖ < 1 := by
      simp only [norm_neg_pow]
      exact hd''.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) hd'.ne')
    have sy : Stable M (-improve T) := fun z hz => M.neg_mem (h z hz)
    have hv : half T x ∈ M := by
      apply solve_mem hc sy ht
      have he := congrArg (fun L : Op E => L x) ha
      simp only [sub_apply,mul_apply_eq_comp] at he
      rw [neg_apply,sub_neg_eq_add,← sub_eq_iff_eq_add.mp he]
      exact h x hx
    have h2 := M.smul_mem (2 : ℂ) hv
    simpa [half,smul_smul] using h2
  · intro h x hx
    have sh : Stable M (half T) := fun z hz => M.smul_mem _ (h z hz)
    apply solve_mem hc sh (d := 1) (by rw [pow_one]; exact (half_bound hT).trans_lt (by norm_num))
    have he := congrArg (fun L : Op E => L x) hb
    simp only [sub_apply,mul_apply_eq_comp] at he
    rw [he]
    exact sh x hx

omit [Nontrivial E] in
theorem improving_pair {T : Op E} (hT : ‖T‖ ≤ 1)
    {B : E →L[ℂ] F →L[ℂ] ℂ} (tests : Tests T B)
    (x : E) (hx : x ≠ 0) (y : F) (hy : y ≠ 0)
    (pos : ∀ k : ℕ, 0 ≤ B ((T^k) x) y) :
    0 < (B (improve T x) y).re := by
  let φ := B.flip y
  have h₀ : HasSum (fun j : ℕ => half T ^ (j+1)) (improve T) := by
    simpa only [pow_succ',improve,geom] using (geom_sum hT).hasSum.mul_left (half T)
  have hs := Complex.reCLM.hasSum (φ.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum h₀))
  let b (j : ℕ) := (B ((half T ^ (j+1)) x) y).re
  have hsb : HasSum b (B (improve T x) y).re := hs
  have hb (j : ℕ) : b j = (2:ℝ)⁻¹ ^ (j+1) * (B ((T^(j+1)) x) y).re := by
    change (φ ((half T ^ (j+1)) x)).re = _ * (φ _).re
    rw [half,smul_pow,smul_apply,map_smul,smul_eq_mul]
    rw [show ((2:ℂ)⁻¹)^(j+1) = (((2:ℝ)⁻¹ ^ (j+1) : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  obtain ⟨k,hk,hne⟩ := tests.moments x hx y hy 1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (pos (j+1))
  have hp := hr.lt_of_ne (fun e => hne (Complex.ext e.symm hi.symm))
  rw [← hsb.tsum_eq]
  apply lt_of_lt_of_le _ (hsb.summable.le_tsum j (fun n _ => by
    rw [hb]; exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (pos _)).1))
  rw [hb]
  exact mul_pos (by positivity) hp
end Beyond


end

/- Module Moments -/
/-! Quantitative instability in positive rank-one directions.
The proof uses moment iteration and Gelfand's formula. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def perturb (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℝ) : Op E :=
  A + (s : ℂ) • φ.smulRight x

def mix (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℝ) (i n : ℕ) : ℂ :=
  φ ((A^i) (((perturb A x φ s)^n) x))

theorem mix_step (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℝ) (i n : ℕ) :
    mix A x φ s i (n+1) = mix A x φ s (i+1) n +
    (s : ℂ) * (mix A x φ s 0 n * φ ((A^i) x)) := by
  unfold mix
  rw [pow_succ',pow_succ A, mul_apply_eq_comp,mul_apply_eq_comp, pow_zero,one_apply_eq_self]
  simp only [perturb,add_apply,smul_apply,smulRight_apply,map_add,map_smul,smul_eq_mul]

theorem mix_nonneg (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)
    (hp : ∀ i : ℕ, 0 ≤ φ ((A^i) x)) {s : ℝ} (hs : 0 < s) (n i : ℕ) :
    0 ≤ (mix A x φ s i n).re ∧ (mix A x φ s i n).im = 0 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨a,b⟩ := Complex.nonneg_iff.mp (hp i)
    exact ⟨a,b.symm⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (i+1)
    obtain ⟨c,d⟩ := ih 0
    obtain ⟨e,f⟩ := Complex.nonneg_iff.mp (hp i)
    rw [mix_step]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,v,d,← f,zero_mul,mul_zero,sub_zero,add_zero]
    exact ⟨add_nonneg u (mul_nonneg hs.le (mul_nonneg c e)),True.intro⟩

theorem feedback (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)
    (hp : ∀ i : ℕ, 0 ≤ φ ((A^i) x)) {s : ℝ} (hs : 0 < s) (k j : ℕ) :
    (s * (φ ((A^k) x)).re)^j * (φ ((A^k) x)).re ≤
      (φ (((perturb A x φ s)^(j*(k+1)+k)) x)).re := by
  let b := mix A x φ s
  have rb (i n : ℕ) : (b i (n+1)).re =
      (b (i+1) n).re + s * ((b 0 n).re * (φ ((A^i) x)).re) := by
    unfold b
    rw [mix_step]
    simp [(mix_nonneg A x φ hp hs n 0).2,Complex.mul_re]
  have advance (n d i : ℕ) : (b (i+d) n).re ≤ (b i (n+d)).re := by
    induction d generalizing i with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc n d 1,rb,show i+(d+1) = i+1+d by omega]
      apply (ih (i+1)).trans
      exact le_add_of_nonneg_right (mul_nonneg hs.le (mul_nonneg
        (mix_nonneg A x φ hp hs _ _).1 (Complex.nonneg_iff.mp (hp i)).1))
  change _ ≤ (b 0 (j*(k+1)+k)).re
  induction j with
  | zero =>
    rw [pow_zero,one_mul,zero_mul,zero_add]
    simpa [b,mix] using advance 0 k 0
  | succ j ih =>
    let n := j*(k+1)+k
    rw [show (j+1)*(k+1)+k = n+1+k by unfold n; ring]
    have ha := advance (n+1) k 0
    rw [zero_add,rb] at ha
    have hm := mul_le_mul_of_nonneg_left ih
      (mul_nonneg hs.le (Complex.nonneg_iff.mp (hp k)).1)
    apply le_trans _ ha
    apply le_trans _ (le_add_of_nonneg_left (mix_nonneg A x φ hp hs (n) (k+1)).1)
    rw [pow_succ']
    change _ ≤ s * ((b 0 (j*(k+1)+k)).re * _)
    linarith only [hm]

variable [CompleteSpace E]
def radius (P : Op E) : ℝ := (spectralRadius ℂ P).toReal

theorem power_upper (P : Op E) {r : ℝ} (h : radius P < r) :
    ∀ᶠ n : ℕ in atTop, ‖P^n‖ < r^n := by
  have hfin : spectralRadius ℂ P ≠ ∞ := ne_of_lt
    ((spectralRadius_le_nnnorm (𝕜 := ℂ) P).trans_lt (ENNReal.coe_lt_top))
  have hr := lt_of_le_of_lt (show 0 ≤ radius P from ENNReal.toReal_nonneg) h
  have hb : spectralRadius ℂ P < ENNReal.ofReal r := by
    simpa only [radius, ENNReal.ofReal_toReal hfin] using
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr h
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius P).eventually_lt_const hb,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hv := (ENNReal.ofReal_lt_ofReal_iff hr).mp hn
  rw [one_div] at hv
  have he := pow_lt_pow_left₀ hv (by positivity) hn0.ne'
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'] at he

theorem radius_lower (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)
    (hp : ∀ i : ℕ, 0 ≤ φ ((A^i) x)) {s : ℝ} (hs : 0 < s)
    (k : ℕ) (hk : 0 < (φ ((A^k) x)).re) :
    s * (φ ((A^k) x)).re ≤ radius (perturb A x φ s) ^ (k+1) := by
  let P := perturb A x φ s
  let a := (φ ((A^k) x)).re
  have ha : 0 < a := hk
  have hr0 : 0 ≤ radius P := ENNReal.toReal_nonneg
  by_contra! h
  change radius P ^ (k+1) < s*a at h
  have hb := (continuous_id.pow (k+1)).continuousAt (x := radius P)
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_nhdsWithin.and
    ((hb.tendsto.eventually_lt_const h).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (radius P)))))).exists
  change radius P < r at hr
  change r^(k+1) < s*a at hr'
  have hrp := hr0.trans_lt hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (power_upper P hr)
  let C := ‖φ‖ * ‖x‖ * r^k
  have hlim : Tendsto (fun j : ℕ => C * (r^(k+1)/(s*a))^j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (by positivity : 0 < s*a)).2 hr'))
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop N).and (hlim.eventually_lt_const ha)).exists
  have hjN : N ≤ j*(k+1)+k := by nlinarith
  have hupper := (Complex.re_le_norm (φ ((P^(j*(k+1)+k)) x))).trans
    ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((P^(j*(k+1)+k)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hN _ hjN).le (norm_nonneg _))) (norm_nonneg _)))
  have hh := (feedback A x φ hp hs k j).trans hupper
  change (s*a)^j * a ≤ ‖φ‖ * (r^(j*(k+1)+k) * ‖x‖) at hh
  rw [pow_add, Nat.mul_comm j,pow_mul] at hh
  apply (not_le.mpr hj')
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (s*a)^j)]
  dsimp [C]
  linarith only [hh]
end Beyond


end

/- Module Response -/
/-! Directional asymptotics for every nonzero positive integral rank-one direction. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem radius_limit (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (hd : Decay.FastDecay A) :
    Tendsto (fun s => radius (perturb A x φ s)) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd',hu⟩ := hd (ε/2) (by positivity)
  have ht : Continuous (fun s : ℝ => ‖perturb A x φ s ^ d‖) :=
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const) |>.pow d).norm
  have h₀ : ‖perturb A x φ 0 ^ d‖ < ε^d := by
    simpa [perturb] using hu.trans_lt (pow_lt_pow_left₀ (by linarith : ε/2 < ε)
      (by positivity) hd'.ne')
  filter_upwards [(ht.tendsto 0).eventually_lt_const h₀] with s hs
  let P := perturb A x φ s
  have hpow : radius P ^ d ≤ ‖P^d‖ := by
    have b := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) P d hd'.ne').trans
      (spectralRadius_le_nnnorm (𝕜 := ℂ) _)
    have u := ENNReal.toReal_mono ENNReal.coe_ne_top b
    rw [ENNReal.toReal_pow, ENNReal.coe_toReal] at u
    exact u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ radius (perturb A x φ s) from ENNReal.toReal_nonneg)]
  exact (pow_lt_pow_iff_left₀ (show 0 ≤ radius P from ENNReal.toReal_nonneg)
    hε.le hd'.ne').mp (hpow.trans_lt hs)

theorem sensitivity {A : Op E} {B : E →L[ℂ] F →L[ℂ] ℂ} (ht : Tests A B)
    (x : E) (hx : x ≠ 0) (y : F) (hy : y ≠ 0)
    (hp : ∀ i : ℕ, 0 ≤ B ((A^i) x) y) (α : ℝ) (ha : 0 < α) :
    Tendsto (fun s : ℝ => radius (perturb A x (B.flip y) s) / s^α) (𝓝[>] 0) atTop := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt ha
  obtain ⟨k,hk,hne⟩ := ht.moments x hx y hy m
  let a := (B ((A^k) x) y).re
  have ha' : 0 < a := by
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (hp k)
    exact hr.lt_of_ne (fun e => hne (Complex.ext e.symm hi.symm))
  let β := ((k+1 : ℕ) : ℝ)⁻¹
  have hb : β < α := by
    dsimp [β]
    push_cast
    rw [← one_div]
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast
      (show m+1 ≤ k+1 by omega))) hm
  have hβ : 0 < β := by unfold β; positivity
  have lim : Tendsto (fun s : ℝ => s^(β-α)*a^β) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hb)).atTop_mul_const
      (Real.rpow_pos_of_pos ha' _)
  apply tendsto_atTop_mono' _ _ lim
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  let P := perturb A x (B.flip y) s
  have h := radius_lower A x (B.flip y) hp hs k ha'
  have hpow : (s*a)^β ≤ radius P := by
    apply (Real.rpow_le_rpow (mul_nonneg hs.le ha'.le) h hβ.le).trans
    exact (Real.pow_rpow_inv_natCast (show 0 ≤ radius P from ENNReal.toReal_nonneg)
      (Nat.succ_ne_zero k)).le
  rw [Real.rpow_sub hs,div_mul_eq_mul_div,← Real.mul_rpow hs.le ha'.le]
  exact div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hs.le _)
end Beyond


end

/- Module Combine -/
/-! Fix the tower before choosing any interpolation space or any dual pair. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000


def common : Tower := Classical.choice tower_exists

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Scale

theorem tight_of_cutoffs (D : Scale E) (x : E) (φ : E →L[ℂ] ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q : Lo →L[ℂ] ℂ, ∀ (z : E) (A : Op Lo) (B : Op Hi),
      Link A B → ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → D.j z = A (D.j x) →
      ‖φ z - q (D.j z)‖ ≤ ε) : D.Tight x φ := by
  intro ε hε
  obtain ⟨q,hq⟩ := h (ε/2) (by positivity)
  refine ⟨(ε/2)/(‖q‖+1),by positivity,?_⟩
  intro z A B hab ha hb he hz
  have hs := (lt_div_iff₀' (by positivity : 0 < ‖q‖+1)).mp hz
  have hn := (q.le_opNorm (D.j z)).trans_lt
    (lt_of_le_of_lt (by nlinarith [norm_nonneg (D.j z)]) hs)
  linarith [hq z A B hab ha hb he, norm_sub_norm_le (φ z) (q (D.j z))]

theorem simultaneous [CompleteSpace E] [Nontrivial E] (D : Scale E) :
    ∃ R : Op E, D.Acts common.lo R ∧ ‖R‖ ≤ 1 ∧ spectralRadius ℂ R = 0 ∧
    (∀ x, (∀ᵐ t ∂μ, 0 ≤ D.j x t) → ∀ᵐ t ∂μ, 0 ≤ D.j (R x) t) ∧
    (D.BoundedConvergence → (Limit.NoInvariant R ↔ DenseRange D.i)) ∧
    ‖improve R‖ ≤ 1 ∧ spectralRadius ℂ (improve R) = 0 ∧
    (∀ M : Submodule ℂ E, IsClosed (M : Set E) → (Stable M (improve R) ↔ Stable M R)) ∧
    (∀ B : E →L[ℂ] F →L[ℂ] ℂ, D.DualModel B → Tests R B ∧
      ∀ x : E, x ≠ 0 → ∀ y : F, y ≠ 0 → (∀ i : ℕ, 0 ≤ B ((R^i) x) y) →
        0 < (B (improve R x) y).re ∧
        Tendsto (fun s => radius (perturb R x (B.flip y) s)) (𝓝 0) (𝓝 0) ∧
        ∀ α : ℝ, 0 < α → Tendsto (fun s : ℝ => radius (perturb R x (B.flip y) s) / s^α)
          (𝓝[>] 0) atTop) := by
  obtain ⟨R,ha,hb,hs,hp,hc,ht⟩ := D.main (F := F) common
  have hd := D.decay (W := common) ha
  exact ⟨R,ha,hb,hs,hp,hc,by simpa using (improve_pow hb 1).trans (by simpa using hb),
    Decay.spectralRadius_eq_zero _ (improve_decay hb hd),
    fun _ h => stable_iff hb hd h, fun B Y => ⟨ht B Y,fun x hx y hy pos =>
      ⟨improving_pair hb (ht B Y) x hx y hy pos, radius_limit _ x (B.flip y) hd,
        sensitivity (ht B Y) x hx y hy pos⟩⟩⟩

end Scale
end Beyond

end

/- Module Circle -/
/-! A minimum modulus argument and the rank-one factor of the resolvent. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Metric

theorem hits_disk {F : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Differentiable ℂ F) (hz : F 0 = 0)
    (hb : ∀ z : ℂ, ‖z‖ = r → 2 * ‖c‖ < ‖F z‖) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ F z = c := by
  by_contra! hn
  let G := fun z => (F z - c)⁻¹
  have hG : DifferentiableOn ℂ G (closedBall (0:ℂ) r) := by
    intro z h
    exact ((hd z).sub_const c).inv (sub_ne_zero.mpr (hn z (by simpa using h))) |>.differentiableWithinAt
  have h₀ : (0 : ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self hr.le
  have hf : DiffContOnCl ℂ G (closedBall (0:ℂ) r) := ⟨hG, by rw [isClosed_closedBall.closure_eq]; exact hG.continuousOn⟩
  obtain ⟨z,hz',hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall (x := (0:ℂ)) (r := r)) ⟨0,h₀⟩ hf
  rw [frontier_closedBall _ hr.ne'] at hz'
  have b := hb z (by simpa using hz')
  have hle := hmax (subset_closure h₀)
  change ‖(F 0 - c)⁻¹‖ ≤ ‖(F z - c)⁻¹‖ at hle
  rw [hz,zero_sub,norm_inv,norm_neg,norm_inv] at hle
  have hc : c ≠ 0 := fun e => hn 0 (by simpa using hr.le) (hz.trans e.symm)
  exact (one_div_lt_one_div_of_lt (norm_pos_iff.mpr hc)
    (show ‖c‖ < ‖F z-c‖ by linarith [norm_sub_norm_le (F z) c])).not_ge
      (by simpa only [one_div] using hle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem rank_one_unit (y : E) (φ : E →L[ℂ] ℂ) (s : ℂ) :
    IsUnit (1 - s • φ.smulRight y : Op E) ↔ s * φ y ≠ 1 := by
  constructor
  · rintro ⟨u,hu⟩ he
    have hy : (u : Op E) y = 0 := by
      rw [hu]
      change y - s • (φ y • y) = 0
      rw [smul_smul,he,one_smul,sub_self]
    have e : y = 0 := by
      have h : ((↑(u⁻¹) : Op E) * ↑u) y = 0 := by rw [mul_apply_eq_comp,hy,map_zero]
      simpa using h
    simp [e] at he
  · intro h
    let a := s / (1 - s * φ y)
    let M := φ.smulRight y
    have e : a - s - s*a*φ y = 0 := by
      unfold a
      field_simp [sub_ne_zero.mpr (Ne.symm h)]
      ring
    refine ⟨⟨1-s • M,1+a • M,?_,?_⟩,rfl⟩
    · ext x
      change (x + a • (φ x • y)) - s • (φ (x + a • (φ x • y)) • y) = x
      rw [smul_smul,map_add,map_smul,smul_eq_mul,smul_smul]
      rw [show s * (φ x + a * φ x * φ y) = a * φ x by linear_combination -φ x * e]
      abel
    · ext x
      change (x - s • (φ x • y)) + a • (φ (x - s • (φ x • y)) • y) = x
      rw [smul_smul,map_sub,map_smul,smul_eq_mul,smul_smul]
      rw [show a * (φ x - s * φ x * φ y) = s * φ x by linear_combination φ x * e]
      abel

theorem rank_one_spectrum (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s w : ℂ)
    (h : w ∉ spectrum ℂ A) :
    w ∈ spectrum ℂ (A + s • φ.smulRight x) ↔
    s * φ (resolvent A w x) = 1 := by
  let K := algebraMap ℂ (Op E) w - A
  have hm : w ∈ resolventSet ℂ A := by simpa [spectrum] using h
  have hk : IsUnit K := hm
  let y := resolvent A w x
  have hy : K y = x := by
    change (K * resolvent A w) x = x
    have e : K * resolvent A w = 1 := by rw [spectrum.resolvent_eq hm]; exact hk.mul_val_inv
    rw [e]
    rfl
  have he : algebraMap ℂ (Op E) w - (A + s • φ.smulRight x) =
      K * (1 - s • φ.smulRight y) := by
    rw [mul_sub,mul_one,← sub_sub]
    congr 1
    ext z
    change s • (φ z • x) = K (s • (φ z • y))
    rw [map_smul,map_smul,hy]
  change ¬IsUnit (algebraMap ℂ (Op E) w - (A + s • φ.smulRight x)) ↔ _
  have cancel (L : Op E) : IsUnit (K * L) ↔ IsUnit L := by
    refine ⟨fun u => ?_,fun hL => hk.mul hL⟩
    have hL := ((hk.unit⁻¹).isUnit).mul u
    rw [← mul_assoc,show (↑(hk.unit⁻¹) : Op E) * K = 1 from hk.val_inv_mul,one_mul] at hL
    exact hL
  rw [he,cancel,rank_one_unit,not_not]

end Beyond

end

/- Module Tails -/
/-! The separability obstruction and an exact norm criterion for all tails. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem separable_of_noInvariant [Nontrivial E] (R : Op E) (h : Limit.NoInvariant R) :
    SeparableSpace E := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hd := Limit.dense_orbit_of_noInvariant R h x hx
  let L := Submodule.span ℂ (Set.range (fun n : ℕ => (R^n) x))
  have hL : Set.range (Limit.orbitMap R x) ⊆ (L : Set E) := by
    rintro _ ⟨q,rfl⟩
    change aeval R q x ∈ L
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add,add_apply]; exact L.add_mem hq hr
    | monomial i c =>
      rw [aeval_monomial,← Algebra.smul_def,smul_apply]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hs : IsSeparable (L : Set E) := (Set.countable_range _).isSeparable.span
  have hd' : Dense (Set.range (Limit.orbitMap R x)) := hd
  exact hd'.isSeparable_iff.mp (hs.mono hL)

def NormTails (R : Op E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ m : ℕ, DenseRange (Limit.orbitMap R ((R^m) x))

theorem NormTails.noInvariant {R : Op E} (h : NormTails R) : Limit.NoInvariant R := by
  intro M hc hm
  by_cases H : M = ⊥
  · exact Or.inl H
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot H
  have hd : DenseRange (Limit.orbitMap R x) := by simpa using h x hne 0
  have hsub : Set.range (Limit.orbitMap R x) ⊆ (M : Set E) := by
    rintro _ ⟨q,rfl⟩
    change aeval R q x ∈ M
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add,add_apply]; exact M.add_mem hq hr
    | monomial i c =>
      rw [aeval_monomial,← Algebra.smul_def,smul_apply]
      apply M.smul_mem
      induction i with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hm _ ih
  exact top_unique fun y _ => closure_minimal hsub hc (hd y)

namespace Scale
variable (D : Scale E)
theorem norm_square {W : Tower} {R : Op E} (h : D.Acts W.lo R) (reg : D.Regular)
    (x : E) (φ : E →L[ℂ] ℂ) (hx : x ≠ 0) (hφ : φ ≠ 0) :
    ∃ q : ℂ[X], 0 < (φ (aeval R (X^2*q) x)).re := by
  have hjx : D.j x ≠ 0 := fun e => hx (D.inj (e.trans (map_zero D.j).symm))
  let a := ‖D.j x‖⁻¹
  have hx₀ := norm_pos_iff.mpr hjx
  have ha : 0 < a := inv_pos.mpr hx₀
  have hxn : ‖D.j ((a : ℂ) • x)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ hx₀.ne'
  obtain ⟨g,hg,hφg⟩ := D.functional reg φ hφ
  let b := ‖g‖⁻¹
  have hg₀ := norm_pos_iff.mpr hg
  have hb : 0 < b := inv_pos.mpr hg₀
  have hgn : ‖(b : ℂ) • g‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact inv_mul_cancel₀ hg₀.ne'
  have hs (n : ℕ) (v : K (dim n)) :
      ((b : ℂ) • φ) (D.i (render n v)) =
        pair (weights n) v (values n (↑((b : ℂ) • g) : ℝ → ℂ)) := by
    rw [smul_apply,hφg]
    rw [← integral_render_mul (p := 1) n v ((Lp.memLp g).integrable le_rfl),
        ← integral_render_mul (p := 1) n v ((Lp.memLp ((b : ℂ) • g)).integrable le_rfl)]
    rw [smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (b : ℂ) g] with t ht
    rw [ht, Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ := D.square_test (W := W) h _ ((b : ℂ) • φ) _ hxn hgn hs
    (D.projectible_norm _ _ reg)
  refine ⟨r, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hr
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hr ha.le) hb.le


theorem norm_tails_iff {W : Tower} {R : Op E} (h : D.Acts W.lo R)
    (hc : D.BoundedConvergence) : NormTails R ↔ DenseRange D.i := by
  refine ⟨fun t => D.dense_of_cyclic (W := W) h t.noInvariant,?_⟩
  intro hd x hx m
  have reg := D.regular_of_bounded hc hd
  apply Limit.dense_orbit_of_noInvariant _ (D.cyclic (W := W) h reg)
  obtain ⟨φ,hφ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx
  have ne : φ ≠ 0 := fun e => hφ (by simp [e])
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact square_ne_zero (D.norm_square (W := W) h reg _ φ ih ne)

end Scale
end Beyond

end

/- Module Transpose -/
/-! The weighted transposes form a second compatible positive tower.
The construction uses the finite matrices, not an assumed transpose on the limiting space. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open PositivePreadjoint
namespace Reverse

variable {d : ℕ}

theorem pair_flip (w : Fin d → ℝ) (x y : K d) : pair w x y = pair w y x :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem adjoint (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) (A : MatrixOp d) (x y : K d) :
    pair w (transpose w A x) y = pair w (A y) x :=
  (pair_flip _ _ _).trans (weighted_pair_transpose w hw A y x).symm

theorem pair_ext (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) {x z : K d}
    (h : ∀ y, pair w x y = pair w z y) : x = z := by
  apply PiLp.ext
  intro i
  have h' := h (WithLp.toLp 2 (fun j => if j = i then (1:ℂ) else 0))
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')
  simpa [pair] using h'

theorem dual_pow (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) (A : MatrixOp d) (k : ℕ) :
    (transpose w A)^k = transpose w (A^k) := by
  apply ContinuousLinearMap.ext
  intro x
  apply pair_ext w hw
  intro y
  rw [adjoint w hw]
  induction k generalizing x y with
  | zero => simpa using pair_flip w x y
  | succ k ih =>
    rw [pow_succ',pow_succ A,mul_apply_eq_comp,mul_apply_eq_comp,adjoint w hw,
      pair_flip w (A y),ih]

theorem dual_poly (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) (A : MatrixOp d) (q : ℂ[X]) :
    aeval (transpose w A) q = transpose w (aeval A q) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add,map_add,hq,hr]
    apply entry_inj
    intro i j
    simp only [entry_add,entry_transpose,mul_add]
  | monomial i c =>
    simp only [aeval_monomial,← Algebra.smul_def,dual_pow w hw]
    apply entry_inj
    intro j k
    rw [entry_smul,entry_transpose,entry_transpose,entry_smul]
    ring

def mat (n : ℕ) := transpose (weights n) (normStages n).op
theorem mb (n : ℕ) : Bound (weights n) (mat n) 1 :=
  bound_transpose (cell_length_pos n) (normStages n).bound_one

theorem nil {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    realize (p := p) n (mat n) (mb n) ^ dim n = 0 := by
  have hn : mat n ^ dim n = 0 := by
    rw [mat, dual_pow (weights n) (cell_length_pos n), (normStages n).nilpotent]
    apply entry_inj
    intro i j
    rw [entry_transpose]
    simp [entry]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (PositiveSchedule.dim_pos n).ne'
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp := realize_pow_succ_ae n (mat n) (mb n) f k
  rw [← show dim n = k + 1 from hk,hn] at hp
  refine hp.trans ?_
  filter_upwards [Lp.coeFn_zero ℂ p μ] with x hx
  change cellAction (cell n) (Matrix.of (entry (0 : MatrixOp (dim n)))) f x = (0 : Space p) x
  rw [show (0 : Space p) x = 0 from hx]
  simp [cellAction, entry]

def stages (p : ℝ≥0∞) [Fact (1 ≤ p)] : PositiveLimit.Stages ℂ (Space p) where
  op n := realize n (mat n) (mb n)
  delta := PositiveSchedule.delta
  size := dim
  root := PositiveSchedule.rate
  contract n := realize_norm n _ _
  step n := by
    apply realize_matrixStep_le (p := p) n _ _ _ _ (normLimit_delta_pos n)
    have h := bound_transpose (w := weights (n + 1)) (cell_length_pos (n + 1))
      (normLimit_matrixStep n)
    have he : transpose (weights (n + 1)) (repeated (normStages n)) =
        (show MatrixOp (dim (n + 1)) from
          (standardCopies (dim n)).alpha (transpose (weights n) (normStages n).op)) :=
      transpose_repeat n (normStages n).op
    rw [transpose_sub,he] at h
    exact h
  halve := PositiveSchedule.delta_halve
  nilpotent n := nil n
  size_pos := PositiveSchedule.dim_pos
  root_nonneg _ := by unfold PositiveSchedule.rate; positivity
  root_zero := rate_tendsto
  power_budget := PositiveSchedule.power_budget

structure Mirror where
  lo : Op Lo
  hi : Op Hi
  link : Link lo hi
  hlo : Tendsto (stages 1).op atTop (𝓝 lo)
  hhi : Tendsto (stages ∞).op atTop (𝓝 hi)
  nlo : ‖lo‖ ≤ 1
  nhi : ‖hi‖ ≤ 1

theorem exists_mirror : Nonempty Mirror := by
  have hagree : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (n : ℕ)
      (x : Space p) (y : Space q), x =ᵐ[μ] y → (stages p).op n x =ᵐ[μ] (stages q).op n y :=
    fun _ _ _ _ n x y e => PositiveAffineNorm.cellOperator_agrees (cell n)
      (cell_length_pos n) (cell_real_disjoint n) (mat n) (mb n) (cell_in_unit n) x y e
  obtain ⟨T,hT,h⟩ := PositiveLimit.compatible_of_stages stages space_nontrivial hagree
  exact ⟨⟨T 1,T ∞,h 1 ∞,(hT 1).1,(hT ∞).1,(hT 1).2.1,(hT ∞).2.1⟩⟩

def mirror : Mirror := Classical.choice exists_mirror

theorem paired (W : Tower) (S : Mirror) (f : Hi) (g : Lo) :
    PositiveWeakLimit.B (W.hi f) g = PositiveWeakLimit.B f (S.lo g) :=
  WeakEndpoint.pairing_of_tendsto _ W.hhi S.hlo PositiveWeakLimit.stage_pair f g

theorem paired_other (W : Tower) (S : Mirror) (f : Lo) (g : Hi) :
    WeakEndpoint.integralPairing μ 1 ∞ (W.lo f) g =
    WeakEndpoint.integralPairing μ 1 ∞ f (S.hi g) :=
  WeakEndpoint.pairing_of_tendsto _ W.hlo S.hhi
    (fun n x y => PositiveWeakLimit.matrix_pair n _ _ x y) f g

theorem positive (S : Mirror) (f : Lo) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ S.lo f x := by
  have hlim := (ContinuousLinearMap.apply ℂ Lo f).continuous.tendsto S.lo |>.comp S.hlo
  apply PositiveCone.isClosed_nonnegative.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hp (i j : Fin (dim n)) : 0 ≤ entry (mat n) i j := by
    rw [mat,entry_transpose]
    apply mul_nonneg _ ((normStages n).triangular.nonnegative j i)
    rw [Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨div_nonneg (cell_length_pos n j).le (cell_length_pos n i).le,rfl⟩
  have h := PositiveCone.cellAction_nonneg (cell n) (cell_length_pos n) (cell_real_disjoint n)
    (Matrix.of (entry (mat n))) hp (cell_in_unit n) hf
  filter_upwards [realize_coe n (mat n) (mb n) f, h] with x he hx
  exact he.symm ▸ hx

end Reverse
end Beyond

end

/- Module ReverseProof -/
/-! A common polynomial for the two transposed endpoint actions. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open PositivePreadjoint
namespace Reverse

theorem poly_realize {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (G : MatrixOp (dim n)) (hG : Bound (weights n) G 1) (q : ℂ[X])
    (hq : aeval (mat n) (X ^ 2 * q) = G) :
    aeval ((stages p).op n) (X ^ 2 * q) = realize n G hG := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have h := realize_square_polynomial n (mat n) (mb n) q f
  rw [hq] at h
  exact h.trans (realize_coe n G hG f).symm

theorem distance_stage {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : Op (Space p)) (hu : Tendsto (stages p).op atTop (𝓝 U)) (n : ℕ) :
    ‖U - (stages p).op n‖ ≤ 2 * PositiveSchedule.delta n := by
  let := space_nontrivial p
  obtain ⟨V,hV,_,_,hd⟩ := (stages p).exists_limit
  rw [← tendsto_nhds_unique hV hu]
  exact hd n

theorem uniform_aux {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : Op (Space p)) (hu : Tendsto (stages p).op atTop (𝓝 U)) (hn : ‖U‖ ≤ 1)
    (n k : ℕ) (C G : MatrixOp (dim (n+1+k)))
    (hC : Bound (weights (n+1+k)) C 1) (hG : Bound (weights (n+1+k)) G 1)
    (he : Bound (weights (n+1+k)) (G-C) (splitError PositiveSchedule.gamma (n+1) k))
    (q : ℂ[X]) (hq : aeval (mat (n+1+k)) (X^2*q) = G)
    (hc : Assembler.coeffCost (X^2*q) ≤ 2 * PositiveSchedule.coeffBudget (normStages (n+1+k))) :
    ‖aeval U (X^2*q) - realize (n+1+k) C hC‖ ≤
      PositiveSchedule.rate (n+1) / 2 * PositiveSchedule.margin (n+1) (normStages (n+1)) := by
  let := space_nontrivial p
  let N := n+1+k
  let ε := splitError PositiveSchedule.gamma (n+1) k
  let γ := PositiveSchedule.gamma N
  have hg : 0 < γ := (PositiveSchedule.states N).gamma_pos
  have he0 : 0 ≤ ε := he.1
  have hd := realize_sub_le (p := p) N C G hC hG (show 0 < ε+γ by linarith)
    (he.mono (fun i => (cell_length_pos N i).le) (show ε ≤ ε+γ by linarith))
  have ht : ‖aeval U (X^2*q) - realize N G hG‖ ≤ γ := by
    rw [← poly_realize N G hG q hq]
    apply (Limit.norm_aeval_sub_le U ((stages p).op N) hn
      ((stages p).contract N) (X^2*q)).trans
    exact (mul_le_mul hc (distance_stage U hu N) (norm_nonneg _) (by
      have := PositiveSchedule.coeffBudget_ge_one (normStages N)
      change 0 ≤ 2 * PositiveSchedule.coeffBudget (normStages N)
      linarith)).trans (PositiveSchedule.polynomial_budget N)
  have htri := dist_triangle (aeval U (X^2*q)) (realize (p := p) N G hG) (realize N C hC)
  simp only [dist_eq_norm] at htri
  have hb := PositiveSchedule.split_and_limit_budget (n+1) k
  change ε + γ ≤ PositiveSchedule.rate (n+1) / 4 * PositiveSchedule.margin (n+1) (normStages (n+1)) at hb
  linarith

theorem Mirror.uniform (W : Mirror) (n k : ℕ)
    (C : MatrixOp (dim (n+1+k))) (hC : Bound (weights (n+1+k)) C 1)
    (hs : ∃ G ∈ squareIdeal (normStages (n+1+k)).op, Bound (weights (n+1+k)) G 1 ∧
      Bound (weights (n+1+k)) (G-C) (splitError PositiveSchedule.gamma (n+1) k)) :
    ∃ q : ℂ[X], ‖aeval W.lo (X^2*q) - realize (n+1+k) (transpose (weights (n+1+k)) C) (bound_transpose (w := weights (n+1+k)) (cell_length_pos (n+1+k)) hC)‖ ≤ cost n ∧
      ‖aeval W.hi (X^2*q) - realize (n+1+k) (transpose (weights (n+1+k)) C) (bound_transpose (w := weights (n+1+k)) (cell_length_pos (n+1+k)) hC)‖ ≤ cost n := by
  obtain ⟨G,hi,hG,he⟩ := hs
  obtain ⟨q,hq,hc⟩ := PositiveSchedule.coeffBudget_spec (normStages (n+1+k)) G hi hG
  let N := n+1+k
  have b := bound_transpose (w := weights N) (cell_length_pos N) hC
  have d := bound_transpose (w := weights N) (cell_length_pos N) hG
  have e := bound_transpose (w := weights N) (cell_length_pos N) he
  rw [transpose_sub] at e
  have eq : aeval (mat N) (X^2*q) = transpose (weights N) G := by
    rw [mat,dual_poly (weights N) (cell_length_pos N),hq]
  exact ⟨q,uniform_aux W.lo W.hlo W.nlo n k _ _ b d e q eq hc,
    uniform_aux W.hi W.hhi W.nhi n k _ _ b d e q eq hc⟩

end Reverse
open Reverse
namespace Scale
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Scale E)

theorem reverse_decay {W : Mirror} {R : Op E} (h : D.Acts W.lo R) : Decay.FastDecay R := by
  intro ε he
  obtain ⟨n,hn⟩ := (rate_tendsto.eventually_lt_const he).exists
  have b {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : Op (Space p))
      (hu : Tendsto (stages p).op atTop (𝓝 U)) (hU : ‖U‖ ≤ 1) :
      ‖U ^ dim n‖ ≤ ε ^ dim n := by
    let := space_nontrivial p
    let Z := stages p
    exact (Limit.fast_power_bound U (Z.op n) hU (Z.contract n) (dim n) (Z.nilpotent n)
      (PositiveSchedule.rate n) ((mul_le_mul_of_nonneg_left (Reverse.distance_stage U hu n)
        (by positivity : (0 : ℝ) ≤ dim n)).trans (PositiveSchedule.power_budget n))).trans
      (pow_le_pow_left₀ (Z.root_nonneg n) hn.le _)
  exact ⟨dim n,PositiveSchedule.dim_pos n,D.estimate (W.link.pow (dim n))
    (b W.lo W.hlo W.nlo) (b W.hi W.hhi W.nhi) (D.power h _)⟩

theorem reverse_lift_close {W : Mirror} {R : Op E} (h : D.Acts W.lo R) (n k : ℕ)
    (C : MatrixOp (dim (n+1+k))) (hC : Bound (weights (n+1+k)) C 1)
    (hs : ∃ G ∈ squareIdeal (normStages (n+1+k)).op, Bound (weights (n+1+k)) G 1 ∧
      Bound (weights (n+1+k)) (G-C) (splitError PositiveSchedule.gamma (n+1) k)) :
    ∃ (V : Op E) (q : ℂ[X]), D.Acts (realize (n+1+k) (transpose (weights (n+1+k)) C) (bound_transpose (w := weights (n+1+k)) (cell_length_pos (n+1+k)) hC)) V ∧ ‖V‖ ≤ 1 ∧
      ‖aeval R (X^2*q) - V‖ ≤ cost n := by
  obtain ⟨V,hV,b⟩ := D.lift_stage _ _ (bound_transpose (w := weights (n+1+k)) (cell_length_pos (n+1+k)) hC)
  obtain ⟨q,hq,hq'⟩ := W.uniform n k C hC hs
  exact ⟨V,q,hV,b,D.estimate ((W.link.poly _).sub (link_matrix _ _ (bound_transpose (w := weights (n+1+k)) (cell_length_pos (n+1+k)) hC))) hq hq'
    (D.sub (D.poly h _) hV)⟩

theorem reverse_square_test {W : Mirror} {R : Op E} (h : D.Acts W.lo R)
    (x : E) (φ : E →L[ℂ] ℂ) (g : Lo) (hx : ‖D.j x‖ = 1) (hg : ‖g‖ = 1)
    (hφg : ∀ n (v : K (dim n)), φ (D.i (render n v)) = pair (weights n) v (values n g))
    (hp : D.Projectible x φ) :
    ∃ q : ℂ[X], 0 < (φ (aeval R (X^2*q) x)).re := by
  let H := 8 * (1 + ‖φ‖ * ‖x‖)
  have hH : 0 < H := by dsimp [H]; positivity
  have hrate : Tendsto (fun n => H * PositiveSchedule.rate (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := H)).mul
      (rate_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlarge : ∀ᶠ n in atTop, ‖D.j x - PositiveStepFunctions.average n (D.j x)‖ < 1 / 64 ∧
      ‖g - PositiveStepFunctions.average n g‖ < 1 / 64 ∧ H * PositiveSchedule.rate (n + 1) < 1 := by
    exact ((eventually_small_error (D.j x)).eventually_lt_const (by norm_num)).and
      (((eventually_small_error g).eventually_lt_const (by norm_num)).and
        (hrate.eventually_lt_const (by norm_num)))
  obtain ⟨n, hfn, hgn, hr⟩ := hlarge.exists
  let m := PositiveSchedule.margin (n+1) (normStages (n+1))
  have hm : 0 < m := PositiveSchedule.margin_pos ..

  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp (m/8) (by positivity))
  let k := N
  have hk := hN (n+1+k) (by dsimp [k]; omega)
  obtain ⟨C,hC,hsep,hsplit⟩ := exists_stage_separator n k g (D.j x) hg hx hgn.le hfn.le
  have hbC := bound_transpose (w := weights (n+1+k)) (cell_length_pos (n+1+k)) hC
  obtain ⟨V,q,hV,hb,he⟩ := D.reverse_lift_close (W := W) h n k C hC hsplit
  have hv : m/2 ≤ (φ (V (D.proj (n+1+k) x))).re := by
    rw [proj, D.on_bounded hV (link_matrix _ _ hbC),realize_render,hφg]
    rw [Reverse.adjoint (weights (n+1+k)) (cell_length_pos (n+1+k))]
    exact hsep
  have hd := hk _ _ V (link_matrix _ _ hbC) (realize_norm _ _ _) (realize_norm _ _ _) hV
  let P := aeval R (X^2*q)
  have h₀ : ‖φ (P x) - φ (V x)‖ ≤ m/8 := by
    rw [← map_sub, ← sub_apply]
    apply (φ.le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (((P-V).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _)).trans
    have hr0 : 0 ≤ PositiveSchedule.rate (n+1) := by unfold PositiveSchedule.rate; positivity
    have hsmall : ‖φ‖ * ‖x‖ * PositiveSchedule.rate (n+1) ≤ 1/4 := by
      dsimp [H] at hr
      linarith
    change ‖φ‖ * (PositiveSchedule.rate (n+1) / 2 * m * ‖x‖) ≤ m / 8
    linarith only [mul_le_mul_of_nonneg_right hsmall hm.le]
  have a := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₀)).1
  have b := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd.le)).1
  rw [Complex.sub_re] at a b
  refine ⟨q,?_⟩
  change 0 < (φ (P x)).re
  linarith

end Scale
end Beyond

end

/- Module ReverseMain -/
/-! The same two fixed operators work for each exact space and each dual model. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Reverse
namespace Scale
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (D : Scale E)

theorem reverse_tests {W : Mirror} {R : Op E} (h : D.Acts W.lo R)
    (B : E →L[ℂ] F →L[ℂ] ℂ) (Y : D.DualModel B) : Tests R B := by
  intro x hx y hy
  have hjx : D.j x ≠ 0 := fun e => hx (D.inj (e.trans (map_zero D.j).symm))
  have hjy : Y.j y ≠ 0 := fun e => hy (Y.inj (e.trans (map_zero Y.j).symm))
  let a := ‖D.j x‖⁻¹
  let b := ‖Y.j y‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hjx)
  have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr hjy)
  have hxn : ‖D.j ((a : ℂ) • x)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hjx).ne'
  have hyn : ‖Y.j ((b : ℂ) • y)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hjy).ne'
  obtain ⟨q,hq⟩ := D.reverse_square_test (W := W) h _ (B.flip ((b : ℂ) • y)) _ hxn hyn
    (Y.step _) (D.projectible_tight _ _ (Y.tight _ _))
  refine ⟨q,?_⟩
  change 0 < (B (aeval R (X^2*q) ((a : ℂ) • x)) ((b : ℂ) • y)).re at hq
  simp only [map_smul,smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hq
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hq hb.le) ha.le


theorem reverse_dense {W : Mirror} {R : Op E} (h : D.Acts W.lo R)
    (hc : Limit.NoInvariant R) : DenseRange D.i := by
  let M := D.i.toLinearMap.range
  have hi : Set.MapsTo R (M : Set E) (M : Set E) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨W.hi u,(D.on_bounded h W.link u).symm⟩
  have hm : Set.MapsTo R (M.topologicalClosure : Set E) (M.topologicalClosure : Set E) := by
    simpa only [Submodule.topologicalClosure_coe] using hi.closure R.continuous
  have hne : M.topologicalClosure ≠ ⊥ := by
    intro he
    let := space_nontrivial ∞
    obtain ⟨u,hu⟩ := exists_ne (0 : Hi)
    have hmem : D.i u ∈ M.topologicalClosure := M.le_topologicalClosure ⟨u,rfl⟩
    have hz : D.i u = 0 := by simpa [he] using hmem
    apply hu
    apply Lp.ext
    have eq := (D.represent u).symm
    rw [hz,map_zero] at eq
    exact eq.trans ((Lp.coeFn_zero ℂ 1 μ).trans (Lp.coeFn_zero ℂ ∞ μ).symm)
  have top := (hc M.topologicalClosure M.isClosed_topologicalClosure
    (fun _ hx => hm hx)).resolve_left hne
  rw [denseRange_iff_closure_range]
  change closure (M : Set E) = Set.univ
  rw [← Submodule.topologicalClosure_coe,top,Submodule.top_coe]


theorem reverse_norm_square {W : Mirror} {R : Op E} (h : D.Acts W.lo R) (reg : D.Regular)
    (x : E) (φ : E →L[ℂ] ℂ) (hx : x ≠ 0) (hφ : φ ≠ 0) :
    ∃ q : ℂ[X], 0 < (φ (aeval R (X^2*q) x)).re := by
  have hjx : D.j x ≠ 0 := fun e => hx (D.inj (e.trans (map_zero D.j).symm))
  let a := ‖D.j x‖⁻¹
  have hx₀ := norm_pos_iff.mpr hjx
  have ha : 0 < a := inv_pos.mpr hx₀
  have hxn : ‖D.j ((a : ℂ) • x)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ hx₀.ne'
  obtain ⟨g,hg,hφg⟩ := D.functional reg φ hφ
  let b := ‖g‖⁻¹
  have hg₀ := norm_pos_iff.mpr hg
  have hb : 0 < b := inv_pos.mpr hg₀
  have hgn : ‖(b : ℂ) • g‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact inv_mul_cancel₀ hg₀.ne'
  have hs (n : ℕ) (v : K (dim n)) :
      ((b : ℂ) • φ) (D.i (render n v)) =
        pair (weights n) v (values n (↑((b : ℂ) • g) : ℝ → ℂ)) := by
    rw [smul_apply,hφg]
    rw [← integral_render_mul (p := 1) n v ((Lp.memLp g).integrable le_rfl),
        ← integral_render_mul (p := 1) n v ((Lp.memLp ((b : ℂ) • g)).integrable le_rfl)]
    rw [smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (b : ℂ) g] with t ht
    rw [ht, Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ := D.reverse_square_test (W := W) h _ ((b : ℂ) • φ) _ hxn hgn hs
    (D.projectible_norm _ _ reg)
  refine ⟨r, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hr
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hr ha.le) hb.le



theorem reverse_norm_tails {W : Mirror} {R : Op E} (h : D.Acts W.lo R)
    (hc : D.BoundedConvergence) : NormTails R ↔ DenseRange D.i := by
  refine ⟨fun t => D.reverse_dense (W := W) h t.noInvariant,?_⟩
  intro hd x hx m
  have reg := D.regular_of_bounded hc hd
  have hc' : Limit.NoInvariant R := by
    apply Limit.noInvariant_of_separates
    intro y f hy hf
    obtain ⟨q,hq⟩ := D.reverse_norm_square (W := W) h reg y f hy hf
    exact ⟨X^2*q,hq⟩
  apply Limit.dense_orbit_of_noInvariant _ hc'
  obtain ⟨φ,hφ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx
  have ne : φ ≠ 0 := fun e => hφ (by simp [e])
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact square_ne_zero (D.reverse_norm_square (W := W) h reg _ φ ih ne)



def Conclusions (L : Op Lo) (R : Op E) : Prop :=
  D.Acts L R ∧ ‖R‖ ≤ 1 ∧ spectralRadius ℂ R = 0 ∧
    (∀ x, (∀ᵐ t ∂μ, 0 ≤ D.j x t) → ∀ᵐ t ∂μ, 0 ≤ D.j (R x) t) ∧
    (D.BoundedConvergence → ((Limit.NoInvariant R ↔ DenseRange D.i) ∧
      (NormTails R ↔ DenseRange D.i))) ∧
    (∀ (B : E →L[ℂ] F →L[ℂ] ℂ), D.DualModel B → Tests R B)

theorem both [Nontrivial E] [CompleteSpace E] :
    ∃ T S : Op E, D.Conclusions (F := F) common.lo T ∧ D.Conclusions (F := F) mirror.lo S := by
  obtain ⟨T,hT,bT,rT,pT,cT,tT⟩ := D.main (F := F) common
  obtain ⟨S,hS,bS⟩ := D.exactness _ _ mirror.link 1 mirror.nlo mirror.nhi
  have hact : D.Acts mirror.lo S := hS
  refine ⟨T,S,⟨hT,bT,rT,pT,fun bc => ⟨cT bc,D.norm_tails_iff (W := common) hT bc⟩,tT⟩,
    hact,bS,Decay.spectralRadius_eq_zero _ (D.reverse_decay (W := mirror) hact),?_,?_,
      D.reverse_tests (W := mirror) hact⟩
  · intro x hx
    rw [hS]
    exact positive mirror _ hx
  · intro bc
    have ht := D.reverse_norm_tails (W := mirror) hact bc
    exact ⟨⟨D.reverse_dense (W := mirror) hact,fun hd => (ht.mpr hd).noInvariant⟩,ht⟩

end Scale
end Beyond

end

/- Module Bands -/
/-! Clipping onto measurable sets and adjoining operators with disjoint input
and output sets. The L¹ estimate adds disjoint masses, the L∞ estimate uses their maximum. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Band
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s t : Set ℝ}
def cut (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : Set ℝ} (hs : MeasurableSet s) : Op (Space p) :=
  LinearMap.mkContinuous
    { toFun := fun x => ((Lp.memLp x).indicator hs).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [Lp.coeFn_add x y, ((Lp.memLp x).indicator hs).coeFn_toLp,
          ((Lp.memLp y).indicator hs).coeFn_toLp] with u he hf hg
        simp only [Pi.add_apply,hf,hg]
        by_cases h : u ∈ s
        · simp only [Set.indicator_of_mem h]; exact he
        · simp [h]
      map_smul' := by
        intro c x
        apply Lp.ext
        refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [Lp.coeFn_smul c x, ((Lp.memLp x).indicator hs).coeFn_toLp] with u he hf
        simp only [Pi.smul_apply,hf]
        by_cases h : u ∈ s <;> simp [h,he] }
    1 (by
      intro x
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [((Lp.memLp x).indicator hs).coeFn_toLp] with u hu
      exact (congrArg norm hu).le.trans (by by_cases h : u ∈ s <;> simp [h]))

theorem cut_ae (hs : MeasurableSet s) (x : Space p) :
    cut p hs x =ᵐ[μ] s.indicator x := ((Lp.memLp x).indicator hs).coeFn_toLp

theorem bounded (hs : MeasurableSet s) (x : Space p) : ‖cut p hs x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae hs x] with u hu
  exact (congrArg norm hu).le.trans (by by_cases h : u ∈ s <;> simp [h])

theorem split (hs : MeasurableSet s) (x : Space p) :
    cut p hs x + cut p hs.compl x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (cut p hs x) (cut p hs.compl x),cut_ae hs x,
    cut_ae hs.compl x] with u ha hb hc
  simp only [ha,Pi.add_apply,hb,hc]
  by_cases h : u ∈ s <;> simp [h]

theorem mass_split (hs : MeasurableSet s) (x : Lo) :
    ‖cut 1 hs x‖ + ‖cut 1 hs.compl x‖ = ‖x‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,
    ← integral_add ((Lp.memLp _).integrable le_rfl).norm ((Lp.memLp _).integrable le_rfl).norm]
  apply integral_congr_ae
  filter_upwards [cut_ae hs x, cut_ae hs.compl x] with u hb hc
  rw [hb,hc]
  by_cases h : u ∈ s <;> simp [h]

theorem high (x : Hi) : ∀ᵐ t ∂μ, ‖x t‖ ≤ ‖x‖ := by
  simpa [lpNorm,Lp.norm_def] using (ae_le_lpNorm_exponent_top (Lp.memLp x))

theorem cap_norm (x : Hi) (C : ℝ) (hc : 0 ≤ C) (h : ∀ᵐ t ∂μ, ‖x t‖ ≤ C) :
    ‖x‖ ≤ C := by simpa using Lp.norm_le_of_ae_bound hc h

def Good (A : Op Lo) : Prop := ‖A‖ ≤ 2 ∧ ∃ B : Op Hi, Link A B ∧ ‖B‖ ≤ 2

theorem good_zero : Good 0 := by
  refine ⟨by simp,0,?_,by simp⟩
  intro x y _
  exact (Lp.coeFn_zero ℂ 1 μ).trans (Lp.coeFn_zero ℂ ∞ μ).symm

theorem cut_link (hs : MeasurableSet s) : Link (cut 1 hs) (cut ∞ hs) := by
  intro x y he
  filter_upwards [cut_ae hs x,cut_ae hs y,he] with u h₁ h₂ h₃
  rw [h₁,h₂]
  by_cases h : u ∈ s <;> simp [h,h₃]

def rect (hs : MeasurableSet s) (ht : MeasurableSet t) (A : Op (Space p)) : Op (Space p) :=
  cut p ht * (A * cut p hs)

theorem rect_apply (hs : MeasurableSet s) (ht : MeasurableSet t)
    (A : Op (Space p)) (x : Space p) :
    rect hs ht A x = cut p ht (A (cut p hs x)) := rfl

theorem link_rect (hs : MeasurableSet s) (ht : MeasurableSet t) {A : Op Lo} {B : Op Hi}
    (hl : Link A B) : Link (rect hs ht A) (rect hs ht B) :=
  compose_link (cut_link ht) (compose_link hl (cut_link hs))

theorem glue (hs : MeasurableSet s) (ht : MeasurableSet t)
    {A C : Op Lo} (ha : Good A) (hc : Good C) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Good (rect hs ht A + z • rect hs.compl ht.compl C) := by
  obtain ⟨a,B,hb,b⟩ := ha
  obtain ⟨c,D,hd,d⟩ := hc
  have bd {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : Op (Space q)} (hL : ‖L‖ ≤ 2)
      {u v : Set ℝ} (hu : MeasurableSet u) (hv : MeasurableSet v) (x : Space q) :
      ‖rect hu hv L x‖ ≤ 2 * ‖cut q hu x‖ :=
    (bounded hv _).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
  refine ⟨?_,rect hs ht B + z • rect hs.compl ht.compl D,?_,?_⟩
  · apply opNorm_le_bound _ (by norm_num)
    intro x
    rw [add_apply,smul_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    have h := mul_le_of_le_one_left (norm_nonneg (rect hs.compl ht.compl C x)) hz
    linarith only [bd a hs ht x, h.trans (bd c hs.compl ht.compl x),mass_split hs x]
  · intro x y e
    rw [add_apply,add_apply,smul_apply,smul_apply]
    exact (Lp.coeFn_add _ _).trans (((link_rect hs ht hb x y e).add
      ((Lp.coeFn_smul z (rect hs.compl ht.compl C x)).trans (((link_rect hs.compl ht.compl hd x y e).fun_comp (z • ·)).trans
        (Lp.coeFn_smul z (rect hs.compl ht.compl D y)).symm))).trans (Lp.coeFn_add _ _).symm)
  · apply opNorm_le_bound _ (by norm_num)
    intro x
    rw [add_apply,smul_apply]
    apply cap_norm _ _ (by positivity)
    let u := B (cut ∞ hs x)
    let v := D (cut ∞ hs.compl x)
    have hu := (B.le_opNorm _).trans (mul_le_mul b (bounded hs x) (norm_nonneg _) (by norm_num))
    have hv := (D.le_opNorm _).trans (mul_le_mul d (bounded hs.compl x) (norm_nonneg _) (by norm_num))
    filter_upwards [Lp.coeFn_add (cut ∞ ht u) (z • cut ∞ ht.compl v),
      Lp.coeFn_smul z (cut ∞ ht.compl v),cut_ae ht u,cut_ae ht.compl v,
      high u,high v] with w he hf hg hh hwu hwv
    change ‖(cut ∞ ht u + z • cut ∞ ht.compl v : Hi) w‖ ≤ _
    simp only [he,Pi.add_apply,hf,Pi.smul_apply,hg,hh]
    by_cases h : w ∈ t
    · simpa [h] using hwu.trans hu
    · simpa [h,norm_smul] using
        (mul_le_of_le_one_left (norm_nonneg (v w)) hz).trans (hwv.trans hv)

end Band
end Beyond

end

/- Module Cutoffs -/
/-! Integral estimates for the two cutoff errors. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Band
def level (f : Lo) (n : ℕ) := {u : ℝ | ‖f u‖ ≤ (n : ℝ)}
theorem meas (f : Lo) (n : ℕ) : MeasurableSet (level f n) :=
  measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const

theorem tail_small (f : Lo) :
    Tendsto (fun n => ‖cut 1 (meas f n).compl f‖) atTop (𝓝 0) := by
  have ha : Antitone (fun n => (level f n)ᶜ) := by
    intro n m h u hu hn
    apply hu
    exact le_trans (show ‖f u‖ ≤ (n:ℝ) from hn) (Nat.cast_le.mpr h)
  have he : (⋂ n, (level f n)ᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨n,hn⟩ := exists_nat_gt ‖f u‖
    exact (Set.mem_iInter.mp hu n) hn.le
  have h := tendsto_setIntegral_of_antitone (fun n => (meas f n).compl) ha
    ⟨0,((Lp.memLp f).integrable le_rfl).norm.integrableOn⟩
  rw [he,setIntegral_empty] at h
  apply h.congr
  intro n
  rw [L1.norm_eq_integral_norm,← integral_indicator (meas f n).compl]
  apply integral_congr_ae
  filter_upwards [cut_ae (meas f n).compl f] with u hu
  rw [hu]
  by_cases hu' : u ∈ (level f n)ᶜ <;> simp [hu']

theorem lo_cut (g : Lo) (m : ℕ) (h : Lo) :
    ‖∫ u, cut 1 (meas g m) h u * g u ∂μ‖ ≤ m * ‖h‖ := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((Lp.memLp h).integrable le_rfl).norm.const_mul _)
  filter_upwards [cut_ae (meas g m) h] with u hu
  rw [hu,norm_mul]
  by_cases e : u ∈ level g m
  · rw [Set.indicator_of_mem e,mul_comm]
    exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
  · rw [Set.indicator_of_notMem e,norm_zero,zero_mul]; positivity

theorem hi_cut (g : Lo) (m : ℕ) (h : Lo) (K : ℝ) (hp : ∀ᵐ u ∂μ, ‖h u‖ ≤ K) :
    ‖∫ u, cut 1 (meas g m).compl h u * g u ∂μ‖ ≤ K * ‖cut 1 (meas g m).compl g‖ := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((Lp.memLp _).integrable le_rfl).norm.const_mul _)
  filter_upwards [cut_ae (meas g m).compl h,cut_ae (meas g m).compl g,hp] with u hu hv hw
  rw [hu,hv,norm_mul]
  by_cases e : u ∈ (level g m)ᶜ
  · rw [Set.indicator_of_mem e,Set.indicator_of_mem e]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · simp [e]

theorem image_clip (f : Lo) (n : ℕ) {A : Op Lo} (h : Good A) :
    ∀ᵐ u ∂μ, ‖A (cut 1 (meas f n) f) u‖ ≤ 2 * n := by
  obtain ⟨_,B,hb,b⟩ := h
  let w := cut 1 (meas f n) f
  have hw : ∀ᵐ u ∂μ, ‖w u‖ ≤ (n:ℝ) := by
    filter_upwards [cut_ae (meas f n) f] with u hu
    change ‖cut 1 (meas f n) f u‖ ≤ _
    rw [hu]
    by_cases e : u ∈ level f n
    · rw [Set.indicator_of_mem e]; exact e
    · rw [Set.indicator_of_notMem e,norm_zero]; positivity
  have hp : MemLp (⇑w) ∞ μ := MemLp.of_bound (Lp.memLp w).aestronglyMeasurable _ hw
  let v := hp.toLp _
  have hv : ‖v‖ ≤ (n:ℝ) := by
    apply cap_norm _ _ (by positivity)
    filter_upwards [hp.coeFn_toLp,hw] with u hu he
    exact (congrArg norm hu).le.trans he
  have eq : w =ᵐ[μ] v := hp.coeFn_toLp.symm
  filter_upwards [hb w v eq,high (B v)] with u he hu
  exact (congrArg norm he).le.trans (hu.trans ((B.le_opNorm _).trans
    (mul_le_mul b hv (norm_nonneg _) (by norm_num))))

theorem rect_good {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {A : Op Lo} (ha : Good A) : Good (rect hs ht A) := by
  simpa using glue hs ht ha good_zero 0 (by simp)

theorem cut_good {s : Set ℝ} (hs : MeasurableSet s) {A : Op Lo} (ha : Good A) :
    Good (cut 1 hs * A) := by
  obtain ⟨a,B,hb,b⟩ := ha
  refine ⟨?_,cut ∞ hs * B,compose_link (cut_link hs) hb,?_⟩
  · exact opNorm_le_bound _ (by norm_num) fun x =>
      (bounded hs _).trans ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _)))
  · exact opNorm_le_bound _ (by norm_num) fun x =>
      (bounded hs _).trans ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)))

end Band
end Beyond

end

/- Module Glide -/
/-! An endpoint argument using two complementary rectangles. Only an integral bound on
the orbit under all endpoint contractions is used. No rearrangement is assumed. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Band

def value (f g : Lo) (A : Op Lo) := ∫ u, A f u * g u ∂μ

structure FinitePair (f g : Lo) : Prop where
  int : ∀ A : Op Lo, Good A → Integrable (fun u => A f u * g u) μ
  bd : BddAbove {r : ℝ | ∃ A, Good A ∧ r = (value f g A).re}

variable {f g : Lo}
theorem plus (h : FinitePair f g) {A B : Op Lo} (a : Good A) (b : Good B) (z : ℂ) :
    value f g (A + z • B) = value f g A + z * value f g B := by
  unfold value
  rw [← integral_const_mul,← integral_add (h.int A a) ((h.int B b).const_mul _)]
  apply integral_congr_ae
  rw [add_apply,smul_apply]
  filter_upwards [Lp.coeFn_add (A f) (z • B f),Lp.coeFn_smul z (B f)] with u hu hv
  simp only [hu,Pi.add_apply,hv,Pi.smul_apply,smul_eq_mul]
  ring

theorem sumval (h : FinitePair f g) {A B : Op Lo} (a : Good A) (b : Good B) :
    value f g (A+B) = value f g A + value f g B := by simpa using plus h a b 1

theorem decomp (h : FinitePair f g) {A : Op Lo} (a : Good A) (s t : Set ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    value f g A = value f g (cut 1 ht * A) + value f g (rect hs ht.compl A) +
      value f g (rect hs.compl ht.compl A) := by
  have e : A = cut 1 ht * A + cut 1 ht.compl * A := by
    apply ContinuousLinearMap.ext
    intro x
    exact (split ht (A x)).symm
  have e' : cut 1 ht.compl * A = rect hs ht.compl A + rect hs.compl ht.compl A := by
    apply ContinuousLinearMap.ext
    intro x
    change cut 1 ht.compl (A x) = cut 1 ht.compl (A (cut 1 hs x)) +
      cut 1 ht.compl (A (cut 1 hs.compl x))
    rw [← map_add,← map_add,split]
  calc
    value f g A = _ := congrArg (value f g) e
    _ = _ := sumval h (cut_good ht a) (cut_good ht.compl a)
    _ = _ := by rw [e',sumval h (rect_good _ _ a) (rect_good _ _ a),add_assoc]

theorem output_limit (h : FinitePair f g) {A : Op Lo} (a : Good A) :
    Tendsto (fun m => value f g (cut 1 (meas g m) * A)) atTop (𝓝 (value f g A)) := by
  have hm : Monotone (level g) := by
    intro n m hn u he
    exact le_trans (show ‖g u‖ ≤ (n:ℝ) from he) (Nat.cast_le.mpr hn)
  have hu : (⋃ m, level g m) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨n,hn⟩ := exists_nat_gt ‖g u‖
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  have t := tendsto_setIntegral_of_monotone (meas g) hm (h.int A a).integrableOn
  rw [hu,setIntegral_univ] at t
  apply t.congr
  intro n
  rw [← integral_indicator (meas g n),value,mul_apply_eq_comp]
  apply integral_congr_ae
  filter_upwards [cut_ae (meas g n) (A f)] with u hu
  rw [hu]
  by_cases he : u ∈ level g n <;> simp [he]

theorem input_limit (h : FinitePair f g) {A : Op Lo} (a : Good A) (m : ℕ) :
    Tendsto (fun n => value f g (rect (meas f n) (meas g m) A)) atTop
      (𝓝 (value f g (cut 1 (meas g m) * A))) := by
  have ht : Tendsto (fun n => (m:ℝ)*(2 * ‖cut 1 (meas f n).compl f‖)) atTop (𝓝 0) := by
    simpa using ((tail_small f).const_mul 2).const_mul (m:ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn
  have eq : cut 1 (meas g m) * A =
      rect (meas f n) (meas g m) A + rect (meas f n).compl (meas g m) A := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply,mul_apply_eq_comp,rect_apply]
    rw [← map_add,← map_add,split]
  rw [dist_comm,dist_eq_norm,eq,sumval h (rect_good _ _ a) (rect_good _ _ a),
    add_sub_cancel_left]
  apply lt_of_le_of_lt _ hn
  apply (lo_cut g m (A (cut 1 (meas f n).compl f))).trans
  exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right a.1 (norm_nonneg _))) (by positivity)

end Band
end Beyond

end

/- Module GlideEnd -/
/-! Near a maximizing rectangle the entire opposite rectangle is small. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Band
variable {f g : Lo}

theorem small_corner (h : FinitePair f g) {ε : ℝ} (he : 0 < ε) :
    ∃ n m : ℕ, ∀ k ≥ m, ∀ A : Op Lo, Good A →
      ‖value f g (rect (meas f n).compl (meas g k).compl A)‖ < ε := by
  let S := {r : ℝ | ∃ A, Good A ∧ r = (value f g A).re}
  have hn : S.Nonempty := ⟨_,0,good_zero,rfl⟩
  obtain ⟨r,⟨A,a,rfl⟩,hr⟩ := exists_lt_of_lt_csSup hn
    (show sSup S - ε < sSup S by linarith)
  obtain ⟨m,hm⟩ := (((Complex.continuous_re.tendsto _).comp (output_limit h a)).eventually
    (lt_mem_nhds hr)).exists
  obtain ⟨n,hn'⟩ := (((Complex.continuous_re.tendsto _).comp (input_limit h a m)).eventually
    (lt_mem_nhds hm)).exists
  refine ⟨n,m,?_⟩
  intro k hk C c
  let U := rect (meas f n) (meas g m) A
  let V := rect (meas f n).compl (meas g k).compl C
  let v := value f g V
  let z := (‖v‖:ℂ)/v
  have hz : ‖z‖ ≤ 1 := by
    by_cases hv : v = 0
    · simp [z,hv]
    · simp [z,(norm_ne_zero_iff.mpr hv)]
  have hv : z*v = (‖v‖:ℂ) := by
    by_cases h0 : v = 0
    · simp [h0]
    · exact div_mul_cancel₀ _ h0
  have eq : rect (meas f n) (meas g k) (cut 1 (meas g m) * A) = U := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    let w := A (cut 1 (meas f n) x)
    change cut 1 (meas g k) (cut 1 (meas g m) w) =ᵐ[μ] cut 1 (meas g m) w
    filter_upwards [cut_ae (meas g k) (cut 1 (meas g m) w),cut_ae (meas g m) w] with u he' hw
    rw [he']
    by_cases hu : u ∈ level g k
    · exact Set.indicator_of_mem hu _
    · have hf : u ∉ level g m :=
        fun h' => hu (le_trans (show ‖g u‖ ≤ (m:ℝ) from h') (Nat.cast_le.mpr hk))
      rw [Set.indicator_of_notMem hu,hw,Set.indicator_of_notMem hf]
  have hb := glue (meas f n) (meas g k) (cut_good (meas g m) a) c z hz
  rw [eq] at hb
  have htop : (value f g (U+z • V)).re ≤ sSup S := le_csSup h.bd ⟨_,hb,rfl⟩
  rw [plus h (rect_good _ _ a) (rect_good _ _ c),Complex.add_re] at htop
  change (value f g U).re + (z*v).re ≤ sSup S at htop
  rw [hv,Complex.ofReal_re] at htop
  change sSup S - ε < (value f g U).re at hn'
  change ‖v‖ < ε
  linarith

theorem automatic (h : FinitePair f g) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A, Good A → ‖A f‖ < δ → ‖value f g A‖ < ε := by
  obtain ⟨n,m,hm⟩ := small_corner h (show 0 < ε/3 by positivity)
  have ht : Tendsto (fun k => (2*(n:ℝ))*‖cut 1 (meas g k).compl g‖) atTop (𝓝 0) := by
    simpa using (tail_small g).const_mul (2*(n:ℝ))
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop m).and
    (ht.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  refine ⟨(ε/3)/(k+1:ℝ),by positivity,?_⟩
  intro A a b
  have h₁ : ‖value f g (cut 1 (meas g k) * A)‖ < ε/3 := by
    apply (lo_cut g k (A f)).trans_lt
    have w := (lt_div_iff₀' (by positivity : 0 < (k:ℝ)+1)).mp b
    linarith [norm_nonneg (A f)]
  have h₂ : ‖value f g (rect (meas f n) (meas g k).compl A)‖ < ε/3 :=
    (hi_cut g k _ _ (image_clip f n a)).trans_lt hk'
  rw [decomp h a _ _ (meas f n) (meas g k)]
  apply lt_of_le_of_lt (norm_add_le _ _)
  exact lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _)
    (by linarith [hm k hk A a])

end Band
end Beyond

end

/- Module Integral -/
/-! An integral functional has the required smallness property automatically. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Scale
open Band
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (D : Scale E)

def Represents (φ : E →L[ℂ] ℂ) (g : Lo) : Prop :=
  ∀ x, Integrable (fun t => D.j x t * g t) μ ∧ φ x = ∫ t, D.j x t * g t ∂μ

theorem finite_pair {φ : E →L[ℂ] ℂ} {g : Lo} (h : D.Represents φ g) (x : E) :
    FinitePair (D.j x) g := by
  have claim (A : Op Lo) (ha : Good A) :
      ∃ y : E, D.j y = A (D.j x) ∧ ‖y‖ ≤ 2 * ‖x‖ := by
    obtain ⟨a,B,b,e⟩ := ha
    obtain ⟨R,hR,hr⟩ := D.exactness A B b 2 a e
    exact ⟨R x,hR x,(R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))⟩
  constructor
  · intro A ha
    obtain ⟨y,hy,_⟩ := claim A ha
    rw [← hy]
    exact (h y).1
  · refine ⟨‖φ‖ * (2 * ‖x‖),?_⟩
    rintro _ ⟨A,a,rfl⟩
    obtain ⟨y,hy,hb⟩ := claim A a
    rw [value,← hy,← (h y).2]
    exact (Complex.re_le_norm _).trans ((φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

theorem automatic_tight {φ : E →L[ℂ] ℂ} {g : Lo} (h : D.Represents φ g) (x : E) :
    D.Tight x φ := by
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := automatic (D.finite_pair h x) he
  refine ⟨δ,hδ,?_⟩
  intro z A B hab ha hc hz hs
  rw [(h z).2,hz]
  rw [hz] at hs
  exact hb A ⟨ha,B,hab,hc⟩ hs

theorem actual_step {φ : E →L[ℂ] ℂ} {g : Lo} (h : D.Represents φ g)
    (n : ℕ) (v : K (dim n)) :
    φ (D.i (render n v)) = pair (weights n) v (values n g) := by
  rw [(h _).2,← integral_render_mul (p := ∞) n v ((Lp.memLp g).integrable le_rfl)]
  apply integral_congr_ae
  filter_upwards [D.represent (render n v)] with t ht
  rw [ht]

def integral_model (B : E →L[ℂ] F →L[ℂ] ℂ) (k : F →L[ℂ] Lo) (hk : Function.Injective k)
    (h : ∀ y, D.Represents (B.flip y) (k y)) : D.DualModel B where
  j := k
  inj := hk
  step y := D.actual_step (h y)
  tight x y := D.automatic_tight (h y) x

end Scale
end Beyond

end

/- Module Symmetry -/
/-! Fully symmetric norms using the decomposition form of the K functional. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Band FiniteLpFunctional

def Decomp (f a : Lo) (b : Hi) : Prop := ∀ᵐ t ∂μ, f t = a t + b t

def Major (f g : Lo) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ a b, Decomp g a b →
    ∃ u v, Decomp f u v ∧ ‖u‖ + t * ‖v‖ ≤ r * (‖a‖ + t * ‖b‖)

structure Symmetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  j : E →L[ℂ] Lo
  inj : Function.Injective j
  i : Hi →L[ℂ] E
  represent : ∀ u, j (i u) =ᵐ[μ] u
  solid : ∀ x y, (∀ᵐ t ∂μ, ‖j y t‖ ≤ ‖j x t‖) → ‖y‖ ≤ ‖x‖
  full : ∀ x f r, 0 ≤ r → Major f (j x) r → ∃ y, j y = f ∧ ‖y‖ ≤ r * ‖x‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Symmetric
variable (X : Symmetric E)
theorem restriction (A : Op Lo) (B : Op Hi) (h : Link A B)
    (r : ℝ) (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) (x : E) :
    ∃ y, X.j y = A (X.j x) ∧ ‖y‖ ≤ r * ‖x‖ := by
  apply X.full _ _ _ ((norm_nonneg _).trans ha)
  intro t ht a b hab
  refine ⟨A a,B b,?_,?_⟩
  · have e : X.j x - a =ᵐ[μ] b := by
      filter_upwards [Lp.coeFn_sub (X.j x) a,hab] with u hu he
      simp only [hu,Pi.sub_apply,he,add_sub_cancel_left]
    have he := h _ _ e
    rw [map_sub] at he
    filter_upwards [Lp.coeFn_sub (A (X.j x)) (A a),he] with u hu hv
    rw [hu,Pi.sub_apply] at hv
    exact (sub_eq_iff_eq_add'.mp hv)
  · have e₁ := (A.le_opNorm a).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    have e₂ := (B.le_opNorm b).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    linarith only [e₁,mul_le_mul_of_nonneg_left e₂ ht]

def scale : Scale E where
  j := X.j
  inj := X.inj
  i := X.i
  represent := X.represent
  exactness := by
    intro A B h r ha hb
    choose R hR b using X.restriction A B h r ha hb
    let V : E →ₗ[ℂ] E :=
      { toFun := R
        map_add' := by
          intro x y
          apply X.inj
          rw [hR,map_add,map_add,map_add,hR,hR]
        map_smul' := by
          intro c x
          apply X.inj
          simp only [hR,map_smul,RingHom.id_apply] }
    exact ⟨V.mkContinuous r b,hR,opNorm_le_bound _ ((norm_nonneg _).trans ha) b⟩

theorem compare {x y : E} {r : ℝ} (hr : 0 ≤ r) (h : Major (X.j y) (X.j x) r) :
    ‖y‖ ≤ r * ‖x‖ := by
  obtain ⟨z,hz,hb⟩ := X.full x _ _ hr h
  rwa [X.inj hz] at hb

theorem lower {s : Set ℝ} (hs : MeasurableSet s) {x : E}
    (hx : ∀ᵐ u ∂μ, u ∈ s → ‖X.j x u‖ = 1)
    {a : Lo} {b : Hi} (h : Decomp (X.j x) a b) :
    μ.real s ≤ ‖a‖ + μ.real s * ‖b‖ := by
  have h₁ : Integrable (fun u => ‖a u‖) μ := ((Lp.memLp a).integrable le_rfl).norm
  have hi : (∫ _ in s, (1:ℝ) ∂μ) ≤ ∫ u in s, ‖a u‖ + ‖b‖ ∂μ := by
    apply integral_mono_ae (integrable_const _) (h₁.integrableOn.add (integrable_const _))
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hx,ae_restrict_of_ae h,
      ae_restrict_of_ae (high b)] with u hu hh he hb
    calc
      (1:ℝ) = ‖X.j x u‖ := (hh hu).symm
      _ = ‖a u + b u‖ := by rw [he]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hb)
  rw [integral_add h₁.integrableOn (integrable_const _),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one] at hi
  rw [L1.norm_eq_integral_norm]
  linarith [setIntegral_le_integral (s := s) h₁ (Eventually.of_forall (fun _ => norm_nonneg _))]

theorem small_input {s : Set ℝ} (hs : MeasurableSet s) {x : E}
    (hx : ∀ᵐ u ∂μ, u ∈ s → ‖X.j x u‖ = 1) (v : Hi)
    {M : ℝ} (hm : 0 ≤ M) (hv : ‖v‖ ≤ M) (hl : ‖X.j (X.i v)‖ ≤ M * μ.real s) :
    ‖X.i v‖ ≤ M * ‖x‖ := by
  apply X.compare hm
  intro t ht a b hab
  have e := X.lower hs hx hab
  by_cases h : 1 ≤ ‖b‖
  · refine ⟨0,v,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ 1 μ,X.represent v] with u hu he
      rw [show (0:Lo) u = 0 from hu,zero_add,he]
    · rw [norm_zero,zero_add]
      have q : t ≤ ‖a‖ + t * ‖b‖ := by nlinarith [norm_nonneg a]
      nlinarith [mul_le_mul_of_nonneg_left q hm,mul_le_mul_of_nonneg_left hv ht]
  rcases le_total t (μ.real s) with h₁|h₁
  · refine ⟨0,v,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ 1 μ,X.represent v] with u hu he
      rw [show (0:Lo) u = 0 from hu,zero_add,he]
    · rw [norm_zero,zero_add]
      have q : t ≤ ‖a‖ + t * ‖b‖ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left q hm,mul_le_mul_of_nonneg_left hv ht]
  · refine ⟨X.j (X.i v),0,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with u hu
      rw [show (0:Hi) u = 0 from hu,add_zero]
    · rw [norm_zero,mul_zero,add_zero]
      exact hl.trans (mul_le_mul_of_nonneg_left
        (e.trans (by gcongr)) hm)
end Symmetric
end Beyond

end

/- Module Boundary -/
/-! The small-set obstruction, independent of any chosen operator. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Band FiniteLpFunctional Set TopologicalSpace
namespace Symmetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Symmetric E)

def SmallSets : Prop := ∀ ε : ℝ, 0 < ε → ∃ (s : Set ℝ) (x : E),
    MeasurableSet s ∧ 0 < μ.real s ∧ (∀ᵐ u ∂μ, u ∈ s → ‖X.j x u‖ = 1) ∧ ‖x‖ < ε

theorem bounded_of_small (h : X.SmallSets) : X.scale.BoundedConvergence := by
  intro I l u v M hb ht
  let K := |M| + ‖v‖ + 1
  have hk : 0 < K := by dsimp [K]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,x,hs,hp,hx,he'⟩ := h (ε/K) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ht (K*μ.real s) (by positivity)] with a ha
  change dist (X.j (X.i (u a))) (X.j (X.i v)) < K * μ.real s at ha
  change dist (X.i (u a)) (X.i v) < _
  rw [dist_eq_norm,← map_sub,← map_sub] at ha
  rw [dist_eq_norm,← map_sub]
  apply lt_of_le_of_lt (X.small_input hs hx _ hk.le _ ha.le)
  · exact (lt_div_iff₀' hk).mp he'
  · exact (norm_sub_le _ _).trans (by dsimp [K]; linarith [hb a,le_abs_self M])

def arc (t : ℝ) : Hi := ind (Set.Ioo (0:ℝ) t) measurableSet_Ioo
theorem arc_ae (t : ℝ) :
    X.j (X.i (arc t)) =ᵐ[μ] (Set.Ioo (0:ℝ) t).indicator (fun _ => (1:ℂ)) :=
  (X.represent (arc t)).trans (indicatorConstLp_coeFn (hs := measurableSet_Ioo)
    (hμs := measure_ne_top μ (Ioo 0 t)))

theorem size_arc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    0 < μ.real (Ioo a b) := by
  have hs : Ioo a b ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨ha.trans h.1.le,h.2.le.trans hb⟩
  rw [Measure.real_def,μ,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr hs,
    Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  exact sub_pos.mpr hab

theorem small_of_separable [SeparableSpace E] : X.SmallSets := by
  intro ε he
  have ex : ∃ a ∈ Ioo (0:ℝ) 1, ∃ b ∈ Ioo (0:ℝ) 1,
      a < b ∧ dist (X.i (arc b)) (X.i (arc a)) < ε := by
    by_contra! hn
    let U := fun t => Metric.ball (X.i (arc t)) (ε/2)
    have hd : (Ioo (0:ℝ) 1).PairwiseDisjoint U := by
      rw [Set.pairwiseDisjoint_iff]
      rintro a ha b hb ⟨x,hx,hy⟩
      have ha' := Metric.mem_ball.mp hx
      have hb' := Metric.mem_ball.mp hy
      rcases lt_trichotomy a b with h|h|h
      · exfalso
        linarith [hn a ha b hb h,dist_triangle_left (X.i (arc b)) (X.i (arc a)) x]
      · exact h
      · exfalso
        linarith [hn b hb a ha h,dist_triangle_left (X.i (arc a)) (X.i (arc b)) x]
    have hz := (hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.nonempty_ball.mpr (by positivity))).measure_zero volume
    simp [Real.volume_Ioo] at hz
  obtain ⟨a,ha,b,hb,hab,hd⟩ := ex
  rw [dist_eq_norm] at hd
  refine ⟨Ioo a b,X.i (arc b) - X.i (arc a),measurableSet_Ioo,
    size_arc ha.1.le hb.2.le hab,?_,hd⟩
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (X.j (X.i (arc b))) (X.j (X.i (arc a))),
    X.arc_ae a,X.arc_ae b] with u hu hv hw
  intro h
  have h₁ : u ∈ Ioo (0:ℝ) b := ⟨ha.1.trans h.1,h.2⟩
  have h₂ : u ∉ Ioo (0:ℝ) a := fun e => h.1.not_ge e.2.le
  rw [hu, Pi.sub_apply,hv,hw,indicator_of_mem h₁,indicator_of_notMem h₂]
  simp

def OrderContinuous : Prop :=
  ∀ v : ℕ → E, (∀ᵐ u ∂μ, Antitone (fun n => ‖X.j (v n) u‖) ∧
    Tendsto (fun n => ‖X.j (v n) u‖) atTop (𝓝 0)) → Tendsto v atTop (𝓝 0)

theorem small_of_order (h : X.OrderContinuous) : X.SmallSets := by
  let b := fun n : ℕ => 1/((n:ℝ)+1)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hd : Antitone b := fun i j hij => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _)
  have ht : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => X.i (arc (b n))) atTop (𝓝 0) := by
    apply h
    filter_upwards [ae_all_iff.mpr (fun n => X.arc_ae (b n))] with u hu
    simp only [hu]
    constructor
    · intro i j hij
      by_cases hj : u ∈ Ioo (0:ℝ) (b j)
      · have hi : u ∈ Ioo (0:ℝ) (b i) := ⟨hj.1,hj.2.trans_le (hd hij)⟩
        simp [hi,hj]
      · simp [hj]
    · apply tendsto_const_nhds.congr'
      by_cases hp : 0 < u
      · filter_upwards [ht.eventually_lt_const hp] with n hn
        have hh : u ∉ Ioo (0:ℝ) (b n) := fun e => hn.not_ge e.2.le
        simp [hh]
      · filter_upwards with n
        simp [hp]
  intro ε he
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hv ε he).exists
  rw [dist_zero_right] at hn
  refine ⟨Ioo 0 (b n),_,measurableSet_Ioo,size_arc le_rfl
    ((hd (Nat.zero_le n)).trans (by simp [b])) (hb n),?_,hn⟩
  filter_upwards [X.arc_ae (b n)] with u hu
  intro he'
  simp [hu,he']

end Symmetric
end Beyond

end

/- Module OrderProof -/
/-! Order continuity expressed by decreasing moduli of actual functions. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Band TopologicalSpace
namespace Symmetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Symmetric E)

theorem clip_exists (x : E) (s : Set ℝ) (hs : MeasurableSet s) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᵐ u ∂μ, u ∈ s → ‖X.j x u‖ ≤ C) :
    ∃ w : Hi, ‖w‖ ≤ C ∧ X.j (X.i w) = cut 1 hs (X.j x) := by
  let v := cut 1 hs (X.j x)
  have hv : ∀ᵐ u ∂μ, ‖v u‖ ≤ C := by
    filter_upwards [cut_ae hs (X.j x),h] with u hu he
    change ‖cut 1 hs (X.j x) u‖ ≤ C
    rw [hu]
    by_cases e : u ∈ s
    · rw [Set.indicator_of_mem e]; exact he e
    · rw [Set.indicator_of_notMem e,norm_zero]; exact hc
  have hw : MemLp (⇑v) ∞ μ := MemLp.of_bound (Lp.memLp v).aestronglyMeasurable _ hv
  refine ⟨hw.toLp _,cap_norm _ _ hc ?_,Lp.ext ((X.represent _).trans hw.coeFn_toLp)⟩
  filter_upwards [hw.coeFn_toLp,hv] with u hu he
  exact (congrArg norm hu).le.trans he

theorem dense_of_order (h : X.OrderContinuous) : DenseRange X.i := by
  intro x
  choose w hw he using fun n : ℕ => X.clip_exists x _ (meas (X.j x) n) n (by positivity)
    (Eventually.of_forall (fun _ e => e))
  have ht : Tendsto (fun n => x-X.i (w n)) atTop (𝓝 0) := by
    apply h
    have e (n : ℕ) : X.j (x-X.i (w n)) =ᵐ[μ]
        (level (X.j x) n)ᶜ.indicator (X.j x) := by
      rw [map_sub,he]
      rw [show X.j x - cut 1 (meas (X.j x) n) (X.j x) =
          cut 1 (meas (X.j x) n).compl (X.j x) from
        sub_eq_iff_eq_add'.mpr (split _ _).symm]
      exact cut_ae _ _
    filter_upwards [ae_all_iff.mpr e] with u hu
    simp only [hu]
    constructor
    · intro i j hij
      by_cases hj : u ∈ level (X.j x) j
      · simp [hj]
      · have hi : u ∉ level (X.j x) i :=
          fun hh => hj (le_trans (show ‖X.j x u‖ ≤ (i:ℝ) from hh) (Nat.cast_le.mpr hij))
        simp [hi,hj]
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖X.j x u‖)]
        with n hn
      have hi : u ∈ level (X.j x) n := hn
      simp [hi]
  apply Metric.mem_closure_range_iff.mpr
  intro ε he'
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε he').exists
  exact ⟨w n,by simpa [dist_eq_norm] using hn⟩

theorem order_of_dense (bc : X.scale.BoundedConvergence) (hd : DenseRange X.i) :
    X.OrderContinuous := by
  intro v hv
  have hl : Tendsto (fun n => X.j (v n)) atTop (𝓝 0) := by
    have t := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n t => ‖X.j (v n) t‖) (f := fun _ => (0:ℝ)) (fun t => ‖X.j (v 0) t‖)
      (fun n => (Lp.memLp _).aestronglyMeasurable.norm)
      ((Lp.memLp _).integrable le_rfl).norm
      (fun n => hv.mono fun u hu => by simpa using hu.1 (Nat.zero_le n))
      (hv.mono fun _ hu => hu.2)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    rw [integral_zero] at t
    simpa only [dist_zero_right,L1.norm_eq_integral_norm] using t.eventually_lt_const he
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨u,hu⟩ := Metric.mem_closure_range_iff.mp (hd (v 0)) (ε/4) (by positivity)
  rw [dist_eq_norm] at hu
  let s := {t | ‖X.j (v 0) t‖ ≤ 2 * ‖u‖}
  have hs : MeasurableSet s := measurableSet_le (Lp.stronglyMeasurable _).measurable.norm
    measurable_const
  choose w hw e using fun n => X.clip_exists (v n) s hs (2 * ‖u‖) (by positivity)
    (hv.mono fun t ht e => (ht.1 (Nat.zero_le n)).trans e)
  have ht : Tendsto (fun n => X.i (w n)) atTop (𝓝 0) := by
    have h0 := (cut 1 hs).continuous.continuousAt.tendsto.comp hl
    have h1 : Tendsto (fun n => X.j (X.i (w n))) atTop (𝓝 (X.j (X.i 0))) := by
      simp only [e,map_zero]
      simpa only [Function.comp_def,map_zero] using h0
    have h2 : Tendsto (fun n => X.i (w n)) atTop (𝓝 (X.i 0)) := bc atTop w 0 _ hw h1
    simpa using h2
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with n hn
  have hb : ‖v n-X.i (w n)‖ ≤ ‖(2:ℂ) • (v 0-X.i u)‖ := by
    apply X.solid
    rw [map_smul,map_sub,map_sub,e]
    filter_upwards [hv,X.represent u,high u,
      Lp.coeFn_smul (2:ℂ) (X.j (v 0)-X.j (X.i u)),Lp.coeFn_sub (X.j (v 0)) (X.j (X.i u)),
      Lp.coeFn_sub (X.j (v n)) (cut 1 hs (X.j (v n))),cut_ae hs (X.j (v n))]
      with t hvt hrep hb hsm hsu hsc hcut
    simp only [hsm,Pi.smul_apply,norm_smul,hsu,hsc,Pi.sub_apply,hrep,hcut]
    by_cases h : t ∈ s
    · rw [Set.indicator_of_mem h,sub_self,norm_zero]; positivity
    · rw [Set.indicator_of_notMem h,sub_zero,Complex.norm_ofNat]
      have h' : ¬ ‖X.j (v 0) t‖ ≤ 2 * ‖u‖ := h
      linarith [hvt.1 (Nat.zero_le n),norm_sub_norm_le (X.j (v 0) t) (u t)]
  rw [norm_smul,Complex.norm_ofNat] at hb
  rw [dist_zero_right] at hn ⊢
  linarith [norm_le_norm_sub_add (v n) (X.i (w n))]

end Symmetric
end Beyond

end

/- Module Adjoint -/
/-! Passing both integral identities from bounded functions to an integral dual pair. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Band Reverse
namespace Band

theorem trim {A : Op Lo} (a : Good A) {s : Set ℝ} (hs : MeasurableSet s) :
    Good (A * cut 1 hs) := by
  obtain ⟨c,B,hb,b⟩ := a
  refine ⟨?_,B * cut ∞ hs,compose_link hb (cut_link hs),?_⟩
  · exact opNorm_le_bound _ (by norm_num) fun x => (A.le_opNorm _).trans
      (mul_le_mul c (bounded hs x) (norm_nonneg _) (by norm_num))
  · exact opNorm_le_bound _ (by norm_num) fun x => (B.le_opNorm _).trans
      (mul_le_mul b (bounded hs x) (norm_nonneg _) (by norm_num))

theorem trim_limit {f g : Lo} (h : FinitePair f g) {A : Op Lo} (a : Good A) :
    Tendsto (fun n => value f g (A * cut 1 (meas f n))) atTop (𝓝 (value f g A)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := automatic h he
  have ht : Tendsto (fun n => (2:ℝ)*‖cut 1 (meas f n).compl f‖) atTop (𝓝 0) := by
    simpa using (tail_small f).const_mul 2
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  have e : A = A * cut 1 (meas f n) + A * cut 1 (meas f n).compl := by
    apply ContinuousLinearMap.ext
    intro x
    rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,← map_add,split]
  rw [dist_comm,dist_eq_norm,congrArg (value f g) e,
    sumval h (trim a _) (trim a _),add_sub_cancel_left]
  exact hb _ (trim a _) ((A.le_opNorm _).trans_lt
    ((mul_le_mul_of_nonneg_right a.1 (norm_nonneg _)).trans_lt hn))

theorem extend_pair {f g : Lo} (h : FinitePair f g) {A : Op Lo} {B : Op Hi} {C : Op Lo}
    (a : Good A) (ab : Link A B)
    (hp : ∀ x : Hi, PositiveWeakLimit.B (B x) g = PositiveWeakLimit.B x (C g))
    (hi : Integrable (fun t => f t * C g t) μ) :
    value f g A = ∫ t, f t * C g t ∂μ := by
  have hm : Monotone (level f) := by
    intro n m hn u he
    exact le_trans (show ‖f u‖ ≤ (n:ℝ) from he) (Nat.cast_le.mpr hn)
  have hu : (⋃ m, level f m) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨n,hn⟩ := exists_nat_gt ‖f u‖
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  have t := tendsto_setIntegral_of_monotone (meas f) hm hi.integrableOn
  rw [hu,setIntegral_univ] at t
  refine tendsto_nhds_unique (trim_limit h a) (t.congr ?_)
  intro n
  let v := cut 1 (meas f n) f
  have hb : ∀ᵐ u ∂μ, ‖v u‖ ≤ (n:ℝ) := by
    filter_upwards [cut_ae (meas f n) f] with u hv
    change ‖cut 1 (meas f n) f u‖ ≤ _
    rw [hv]
    by_cases e : u ∈ level f n
    · rw [Set.indicator_of_mem e]; exact e
    · rw [Set.indicator_of_notMem e,norm_zero]; positivity
  have hw : MemLp (⇑v) ∞ μ := MemLp.of_bound (Lp.memLp v).aestronglyMeasurable _ hb
  let w := hw.toLp _
  have ev : v =ᵐ[μ] w := hw.coeFn_toLp.symm
  rw [← integral_indicator (meas f n)]
  refine Eq.trans ?_ ((hp w).symm.trans ?_)
  · rw [PositiveWeakLimit.B,WeakEndpoint.integralPairing_apply]
    apply integral_congr_ae
    filter_upwards [ev.symm.trans (cut_ae (meas f n) f)] with u hu
    rw [hu]
    by_cases e : u ∈ level f n <;> simp [e]
  · rw [PositiveWeakLimit.B,WeakEndpoint.integralPairing_apply,value,mul_apply_eq_comp]
    exact integral_congr_ae ((ab v w ev).symm.mul (EventuallyEq.rfl))

end Band
namespace Scale
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (D : Scale E) (Y : Scale F)
    {B : E →L[ℂ] F →L[ℂ] ℂ} (h : ∀ y, D.Represents (B.flip y) (Y.j y))

include h in
theorem integral_transpose {W : Tower} {S : Mirror}
    {R : Op E} {V : Op F} (hr : D.Acts W.lo R) (hv : Y.Acts S.lo V)
    (x : E) (y : F) : B (R x) y = B x (V y) := by
  have hi := (h (V y) x).1
  rw [hv] at hi
  have he := extend_pair (D.finite_pair (h y) x)
    ⟨W.nlo.trans (by norm_num),W.hi,W.link,W.nhi.trans (by norm_num)⟩ W.link
    (fun z => paired W S z (Y.j y)) hi
  change B.flip y (R x) = B.flip (V y) x
  rw [(h _ _).2,(h _ _).2,hr,hv]
  exact he

include h in
theorem integral_reverse {W : Tower} {S : Mirror}
    {R : Op E} {V : Op F} (hr : D.Acts S.lo R) (hv : Y.Acts W.lo V)
    (x : E) (y : F) : B (R x) y = B x (V y) := by
  have hi := (h (V y) x).1
  rw [hv] at hi
  have hp (z : Hi) : PositiveWeakLimit.B (S.hi z) (Y.j y) =
      PositiveWeakLimit.B z (W.lo (Y.j y)) := by
    have hh := paired_other W S (Y.j y) z
    simp only [PositiveWeakLimit.B,WeakEndpoint.integralPairing_apply] at hh ⊢
    simpa only [mul_comm] using hh.symm
  have he := extend_pair (D.finite_pair (h y) x)
    ⟨S.nlo.trans (by norm_num),S.hi,S.link,S.nhi.trans (by norm_num)⟩ S.link hp hi
  change B.flip y (R x) = B.flip (V y) x
  rw [(h _ _).2,(h _ _).2,hr,hv]
  exact he

end Scale
end Beyond

end

/- Module Full -/
/-! Simultaneous density, both integral adjoint identities and the exact norm criterion. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open Reverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Symmetric
variable (X : Symmetric E)

theorem order_criterion [Nontrivial E] (T : Op E)
    (h : X.scale.BoundedConvergence → ((Limit.NoInvariant T ↔ DenseRange X.i) ∧
      (NormTails T ↔ DenseRange X.i))) :
    (NormTails T ↔ X.OrderContinuous) ∧ (Limit.NoInvariant T ↔ X.OrderContinuous) := by
  have ht (ho : X.OrderContinuous) : NormTails T :=
    (h (X.bounded_of_small (X.small_of_order ho))).2.mpr (X.dense_of_order ho)
  have hc (hn : Limit.NoInvariant T) : X.OrderContinuous := by
    let := separable_of_noInvariant T hn
    have bc : X.scale.BoundedConvergence := X.bounded_of_small X.small_of_separable
    exact X.order_of_dense bc ((h bc).1.mp hn)
  exact ⟨⟨fun t => hc t.noInvariant,ht⟩,⟨hc, fun ho => (ht ho).noInvariant⟩⟩

def Result (L : Op Lo) (T : Op E) (B : E →L[ℂ] F →L[ℂ] ℂ) : Prop :=
  X.scale.Acts L T ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
    (∀ x, (∀ᵐ t ∂μ, 0 ≤ X.j x t) → ∀ᵐ t ∂μ, 0 ≤ X.j (T x) t) ∧
    (NormTails T ↔ X.OrderContinuous) ∧ (Limit.NoInvariant T ↔ X.OrderContinuous) ∧
    Continuous (WeakEndpoint.weakAction B T) ∧ Tests T B ∧
    ∀ x : E, x ≠ 0 → ∀ m : ℕ, Dense (Set.range (WeakEndpoint.weakOrbit B T ((T^m) x)))

theorem simultaneous [Nontrivial E] [CompleteSpace E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (Y : Scale F) (B : E →L[ℂ] F →L[ℂ] ℂ)
    (hi : ∀ x y, Integrable (fun t => X.j x t * Y.j y t) μ ∧
      B x y = ∫ t, X.j x t * Y.j y t ∂μ) :
    ∃ T S : Op E, ∃ V U : Op F,
      X.Result common.lo T B ∧ X.Result mirror.lo S B ∧
      Y.Acts mirror.lo V ∧ Y.Acts common.lo U ∧
      (∀ x y, B (T x) y = B x (V y)) ∧ (∀ x y, B (S x) y = B x (U y)) := by
  have h : ∀ y, X.scale.Represents (B.flip y) (Y.j y) := fun y x => hi x y
  obtain ⟨T,S,⟨ht,bt,rt,pt,ct,tt⟩,⟨hs,bs,rs,ps,cs,ts⟩⟩ := X.scale.both (F := F)
  obtain ⟨U,hu,_⟩ := Y.lift_limit common
  obtain ⟨V,hv,_⟩ := Y.exactness _ _ mirror.link 1 mirror.nlo mirror.nhi
  have left := X.scale.integral_transpose Y (B := B) h (W := common) (S := mirror) ht hv
  have right := X.scale.integral_reverse Y (B := B) h (W := common) (S := mirror) hs hu
  have yt := X.scale.integral_model B Y.j Y.inj h
  have t := tt B yt
  have s := ts B yt
  obtain ⟨nt,it⟩ := X.order_criterion T ct
  obtain ⟨ns,is'⟩ := X.order_criterion S cs
  exact ⟨T,S,V,U,⟨ht,bt,rt,pt,nt,it,WeakEndpoint.continuous_of_preadjoint B T V left,t,t.tail⟩,
    ⟨hs,bs,rs,ps,ns,is',WeakEndpoint.continuous_of_preadjoint B S U right,s,s.tail⟩,
    hv,hu,left,right⟩

end Symmetric
end Beyond

end

/- Module Strict -/
/-! Strict positivity is an almost everywhere conclusion for the actual functions. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open FiniteLpFunctional
namespace Scale
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (D : Scale E)

def Pos (x : E) := ∀ᵐ t ∂μ, 0 ≤ D.j x t

theorem pos_pow {R : Op E} (p : ∀ x, D.Pos x → D.Pos (R x))
    {x : E} (hx : D.Pos x) (k : ℕ) : D.Pos ((R^k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ',mul_apply_eq_comp]; exact p _ ih

theorem pos_add {x y : E} (h : D.Pos x) (k : D.Pos y) : D.Pos (x+y) := by
  unfold Pos at *
  rw [map_add]
  filter_upwards [h,k,Lp.coeFn_add (D.j x) (D.j y)] with u hu hv he
  rw [he,Pi.add_apply]
  exact add_nonneg hu hv

theorem pos_half {x : E} (h : D.Pos x) : D.Pos ((2:ℂ)⁻¹ • x) := by
  unfold Pos at *
  rw [map_smul]
  filter_upwards [h,Lp.coeFn_smul (2:ℂ)⁻¹ (D.j x)] with u hu he
  rw [he,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (by rw [Complex.nonneg_iff]; norm_num [Complex.inv_re,Complex.inv_im]) hu

theorem pos_improve [CompleteSpace E] {R : Op E} (b : ‖R‖ ≤ 1)
    (p : ∀ x, D.Pos x → D.Pos (R x)) {x : E} (hx : D.Pos x) :
    D.Pos (improve R x) := by
  have ht : HasSum (fun k : ℕ => half R ^ (k+1)) (improve R) := by
    simpa only [pow_succ',improve,geom] using (geom_sum b).hasSum.mul_left (half R)
  have lim := D.j.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum ht)
  apply PositiveCone.isClosed_nonnegative.mem_of_tendsto lim
  apply Eventually.of_forall
  intro s
  change ∀ᵐ t ∂μ, 0 ≤ (∑ i ∈ s, D.j ((half R ^ (i+1)) x) : Lo) t
  rw [← map_sum]
  change D.Pos (∑ i ∈ s, (half R ^ (i+1)) x)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Pos,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 1 μ] with u hu
    exact (show (0:Lo) u = 0 from hu).symm.le
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact D.pos_add (D.pos_pow (R := half R) (fun y hy => D.pos_half (p y hy)) hx _) ih

theorem improving [CompleteSpace E] (Y : Scale F) {B : E →L[ℂ] F →L[ℂ] ℂ}
    (hi : ∀ x y, B x y = ∫ t, D.j x t * Y.j y t ∂μ) {R : Op E} (b : ‖R‖ ≤ 1)
    (p : ∀ x, D.Pos x → D.Pos (R x)) (h : Tests R B)
    {x : E} (hx : D.Pos x) (ne : x ≠ 0) :
    ∀ᵐ t ∂μ, 0 < D.j (improve R x) t := by
  let s := {t | D.j (improve R x) t = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun
    (Lp.stronglyMeasurable _).measurable measurable_const
  let y := Y.i (ind s hs)
  have he : Y.j y =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) :=
    (Y.represent _).trans (indicatorConstLp_coeFn (hs := hs) (hμs := measure_ne_top μ s))
  have hy : y = 0 := by
    by_contra hy
    have hp (k : ℕ) : 0 ≤ B ((R^k) x) y := by
      rw [hi]
      apply integral_nonneg_of_ae
      filter_upwards [D.pos_pow p hx k,he] with t ht hu
      rw [hu]
      by_cases e : t ∈ s
      · rw [Set.indicator_of_mem e,mul_one]; exact ht
      · rw [Set.indicator_of_notMem e,mul_zero];exact le_rfl
    have q := improving_pair b h x ne y hy hp
    have hz : B (improve R x) y = 0 := by
      rw [hi]
      apply integral_eq_zero_of_ae
      filter_upwards [he] with t ht
      rw [ht]
      by_cases e : t ∈ s
      · rw [show D.j (improve R x) t = 0 from e,zero_mul]; rfl
      · rw [Set.indicator_of_notMem e,mul_zero]; rfl
    simp [hz] at q
  rw [hy,map_zero] at he
  filter_upwards [D.pos_improve b p hx,he,Lp.coeFn_zero ℂ 1 μ] with t ht hu hv
  apply ht.lt_of_ne
  intro e
  rw [show (0:Lo) t = 0 from hv, Set.indicator_of_mem (show t ∈ s from e.symm)] at hu
  exact zero_ne_one hu

end Scale
end Beyond

end

/- Module LogPoly -/
/-! Finite logarithms. The remainder has a derivative involving a single power. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Flow
open NormedSpace Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def W (R : Op E) (t : ℝ) := 1 - exp (t • R)
def Q (w : Op E) : ℕ → Op E
  | 0 => 0
  | n+1 => Q w n - ((n+1 : ℕ) : ℝ)⁻¹ • w^(n+1)

omit [CompleteSpace E] in
theorem q_zero (n : ℕ) : Q (0 : Op E) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Q,ih,zero_pow (by omega : n+1 ≠ 0),smul_zero,sub_zero]

omit [CompleteSpace E] in
theorem cw (R : Op E) (t : ℝ) : Commute R (W R t) :=
  (Commute.one_right _).sub_right (((Commute.refl R).smul_right t).exp_right)

theorem dw (R : Op E) (t : ℝ) :
    HasDerivAt (W R) (-(exp (t • R) * R)) t := by
  simpa only [zero_sub,W,Pi.sub_def] using! (hasDerivAt_const t (1 : Op E)).sub
    (hasDerivAt_exp_smul_const R t)

theorem d_pow (R : Op E) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun u => W R u ^ (n+1))
      (((n+1 : ℕ) : ℝ) • (W R t ^ n * (-(exp (t • R) * R)))) t := by
  let L := -(exp (t • R) * R)
  have h : Commute L (W R t) :=
    (((Commute.one_right _).sub_right (Commute.refl (exp (t • R)))).mul_left
      (cw R t)).neg_left
  have e : ∑ i ∈ Finset.range (n+1), W R t ^ ((n+1).pred-i) * L * W R t ^ i =
      ((n+1:ℕ):ℝ) • (W R t ^ n * L) := by
    rw [Nat.cast_smul_eq_nsmul]
    refine Eq.trans ?_ (show ∑ _i ∈ Finset.range (n+1), W R t ^ n * L = _ by rw [Finset.sum_const,Finset.card_range])
    apply Finset.sum_congr rfl
    intro i hi
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [mul_assoc,(h.pow_right i).eq,← mul_assoc,← pow_add,Nat.pred_succ,Nat.sub_add_cancel hle]
  rw [← show _ = ((n+1 : ℕ) : ℝ) • (W R t ^ n * (-(exp (t • R) * R))) from e]
  exact (dw R t).fun_pow' (n+1)

theorem d_error (R : Op E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => Q (W R u) n - u • R) (-(W R t ^ n * R)) t := by
  induction n with
  | zero =>
    simpa only [Q,pow_zero,one_mul,one_smul,zero_sub,Pi.sub_def] using!
      (hasDerivAt_const t (0 : Op E)).sub ((hasDerivAt_id' t).smul_const R)
  | succ n ih =>
    have k := ih.sub ((d_pow R t n).const_smul (((n+1:ℕ):ℝ)⁻¹))
    rw [inv_smul_smul₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)] at k
    have he : -(W R t ^ n * R) - W R t ^ n * (-(exp (t • R) * R)) =
        -(W R t ^ (n+1) * R) := by
      rw [pow_succ,mul_assoc (W R t ^ n),show W R t * R = R - exp (t • R) * R by
        rw [W,sub_mul,one_mul],mul_sub,mul_neg]
      abel
    rw [he] at k
    simp only [Q,sub_right_comm (Q _ n) _ (_ • R)]
    exact k

end Flow
end Beyond

end

/- Module LogConverge -/
/-! Recover the generator from the exponential in operator norm at any positive time. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Flow
open NormedSpace Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem basic_estimate (R Y : Op E) {s C : ℝ} (b : ∀ u ∈ Icc (0:ℝ) s, ‖exp (u • R)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) s) (hc : 0 ≤ C) :
    ‖W R t * Y‖ ≤ (C*s) * ‖R*Y‖ := by
  have m := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (f := fun u => W R u * Y) (f' := fun u => -(exp (u • R) * R) * Y)
    (C := C * ‖R*Y‖) (fun u _ => ((dw R u).mul_const Y).hasDerivWithinAt)
  have bd (u : ℝ) (hu : u ∈ Ico 0 s) : ‖-(exp (u • R) * R) * Y‖ ≤ C * ‖R*Y‖ := by
    rw [neg_mul,norm_neg,mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (b u ⟨hu.1,hu.2.le⟩) (norm_nonneg _))
  have e := m bd t ht
  rw [show W R 0 = 0 from by simp [W],zero_mul,sub_zero,sub_zero] at e
  exact e.trans (by rw [mul_right_comm]; gcongr; exact ht.2)

theorem estimate (R Y : Op E) {s C : ℝ} (b : ∀ u ∈ Icc (0:ℝ) s, ‖exp (u • R)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) s) (hc : 0 ≤ C) (n : ℕ) :
    ‖W R t ^ n * Y‖ ≤ (C*s)^n * ‖R^n * Y‖ := by
  induction n generalizing Y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (W R t),mul_assoc]
    apply (basic_estimate R _ b ht hc).trans
    rw [← mul_assoc R,((cw R t).pow_right n).eq,mul_assoc (W R t ^ n),
      pow_succ' (C*s),mul_assoc (C*s),pow_succ R,mul_assoc (R^n)]
    exact mul_le_mul_of_nonneg_left (ih _) (mul_nonneg hc (ht.1.trans ht.2))

theorem scaled_power (R : Op E) (h : spectralRadius ℂ R = 0) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => a^n * ‖R^n‖) atTop (𝓝 0) := by
  let r := 1/(a+1)
  have hr : radius R < r := by simp [radius,h,r]; positivity
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
    _ (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ a*r by dsimp [r]; positivity)
      (by rw [show a*r = a/(a+1) by dsimp [r]; ring]; exact
        (div_lt_one (by positivity : 0 < a+1)).mpr (by linarith)))
  filter_upwards [power_upper R hr] with n hn
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hn.le (by positivity)

theorem recover (R : Op E) (h : spectralRadius ℂ R = 0) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => Q (W R s) n) atTop (𝓝 (s • R)) := by
  have hcont : Continuous (fun u : ℝ => exp (u • R)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const R t).continuousAt
  obtain ⟨C,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hc := (norm_nonneg _).trans (b 0 ⟨le_rfl,hs.le⟩)
  have hlim : Tendsto (fun n : ℕ => ((C*s)^n * ‖R^n‖ * ‖R‖) * s) atTop (𝓝 0) := by
    simpa using ((scaled_power R h (mul_nonneg hc hs.le)).mul_const ‖R‖).mul_const s
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have e := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (f := fun u => Q (W R u) n - u • R) (f' := fun u => -(W R u ^ n * R))
    (C := (C*s)^n * ‖R^n‖ * ‖R‖)
    (fun u _ => (d_error R n u).hasDerivWithinAt)
  have bd (u : ℝ) (hu : u ∈ Ico 0 s) :
      ‖-(W R u ^ n * R)‖ ≤ (C*s)^n * ‖R^n‖ * ‖R‖ := by
    rw [norm_neg,mul_assoc]
    exact (estimate R R b ⟨hu.1,hu.2.le⟩ hc n).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity))
  simpa only [show W R 0 = 0 from by simp [W],q_zero,zero_smul,sub_zero] using
    e bd s ⟨hs.le,le_rfl⟩

end Flow
end Beyond

end

/- Module TimeMap -/
/-! The normalized exponential time maps, their powers and invariant subspaces. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Flow
open NormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E]

def V (R : Op E) (s : ℝ) : Op E := (Real.exp (-s) : ℂ) • exp (s • R)
def pr (s : ℝ) (n : ℕ) : ℝ := Real.exp (-s) * ((n.factorial:ℝ)⁻¹ * s^n)
theorem weights_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < pr s n := by unfold pr; positivity

theorem weights_sum (s : ℝ) : HasSum (pr s) 1 := by
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) s).mul_left (Real.exp (-s))
  simpa only [expSeries_apply_eq,← Real.exp_eq_exp_ℝ,smul_eq_mul,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,pr] using! h

theorem series (R : Op E) (s : ℝ) :
    HasSum (fun n => (pr s n : ℂ) • R^n) (V R s) := by
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) (s • R)).const_smul (Real.exp (-s) : ℂ)
  simp only [expSeries_apply_eq,smul_pow,smul_smul] at h
  unfold V
  convert h using 1
  funext n
  rw [pr,Complex.ofReal_mul,mul_smul,Complex.coe_smul ((n.factorial:ℝ)⁻¹ * s^n)]

theorem contract [Nontrivial E] {R : Op E} (b : ‖R‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    ‖V R s‖ ≤ 1 := by
  apply (series R s).norm_le_of_bounded (weights_sum s)
  intro n
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weights_pos hs _)]
  exact mul_le_of_le_one_right (weights_pos hs _).le
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) b))

theorem powers (R : Op E) (s : ℝ) (n : ℕ) :
    V R s ^ n = V R (n*s) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  simp only [V,smul_pow,← Complex.ofReal_pow,← Real.exp_nat_mul,
    mul_neg]
  rw [← NormedSpace.exp_nsmul n (s • R),show n • (s • R) = ((n:ℝ)*s) • R by rw [← Nat.cast_smul_eq_nsmul ℝ,mul_smul]]

omit [CompleteSpace E] in
theorem stable_pow {M : Submodule ℂ E} {R : Op E} (h : Stable M R) (n : ℕ) :
    Stable M (R^n) := by
  intro x hx
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact h _ ih

theorem stable {R : Op E} (hR : spectralRadius ℂ R = 0) {s : ℝ} (hs : 0 < s)
    {M : Submodule ℂ E} (hc : IsClosed (M : Set E)) : Stable M (V R s) ↔ Stable M R := by
  constructor
  · intro h
    have hw : Stable M (W R s) := by
      intro x hx
      have hv := M.smul_mem ((Real.exp (-s) : ℂ)⁻¹) (h x hx)
      have ee : (Real.exp (-s):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
      rw [V,smul_apply,inv_smul_smul₀ ee] at hv
      exact M.sub_mem hx hv
    intro x hx
    have he : (s • R) x ∈ M := by
      apply hc.mem_of_tendsto ((ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.tendsto.comp
        (recover R hR hs))
      apply Eventually.of_forall
      intro n
      change Q (W R s) n x ∈ M
      induction n with
      | zero => rw [Q,zero_apply]; exact M.zero_mem
      | succ n ih =>
        rw [Q,sub_apply,smul_apply]
        exact M.sub_mem ih (M.smul_of_tower_mem _ (stable_pow hw _ x hx))
    rw [smul_apply] at he
    simpa only [inv_smul_smul₀ hs.ne'] using M.smul_of_tower_mem s⁻¹ he
  · intro h x hx
    apply hc.mem_of_tendsto ((ContinuousLinearMap.apply ℂ E x).hasSum (series R s))
    apply Eventually.of_forall
    intro u
    exact M.sum_mem (fun n _ => M.smul_mem _ (stable_pow h n x hx))

theorem strict_test {R : Op E} {B : E →L[ℂ] F →L[ℂ] ℂ} (h : Tests R B)
    {x : E} (hx : x ≠ 0) {y : F} (hy : y ≠ 0) (pos : ∀ k : ℕ, 0 ≤ B ((R^k) x) y)
    {s : ℝ} (hs : 0 < s) : 0 < (B (V R s x) y).re := by
  let b := fun k : ℕ => pr s k * (B ((R^k) x) y).re
  have ht : HasSum b (B (V R s x) y).re := by
    have e := Complex.reCLM.hasSum ((B.flip y).hasSum
      ((ContinuousLinearMap.apply ℂ E x).hasSum (series R s)))
    simpa [b,Complex.mul_re] using e
  obtain ⟨j,_,hn⟩ := h.moments x hx y hy 0
  have hp (k : ℕ) : 0 ≤ b k :=
    mul_nonneg (weights_pos hs _).le (Complex.nonneg_iff.mp (pos k)).1
  rw [← ht.tsum_eq]
  apply lt_of_lt_of_le _ (ht.summable.le_tsum j (fun k _ => hp k))
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (pos j)
  exact mul_pos (weights_pos hs _) (hr.lt_of_ne fun e => hn (Complex.ext e.symm hi.symm))

end Flow
end Beyond

end

/- Module TimePositive -/
/-! Strict positivity of every positive time map and a rank-one obstruction. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

open FiniteLpFunctional
namespace Scale
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (D : Scale E)

theorem pos_V [CompleteSpace E] {R : Op E} {s : ℝ} (hs : 0 < s)
    (p : ∀ x, D.Pos x → D.Pos (R x)) {x : E} (hx : D.Pos x) :
    D.Pos (Flow.V R s x) := by
  have lim := D.j.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum (Flow.series R s))
  apply PositiveCone.isClosed_nonnegative.mem_of_tendsto lim
  apply Eventually.of_forall
  intro a
  change ∀ᵐ t ∂μ, 0 ≤ (∑ i ∈ a, D.j (((Flow.pr s i : ℂ) • R^i) x) : Lo) t
  rw [← map_sum]
  change D.Pos (∑ i ∈ a, ((Flow.pr s i : ℂ) • R^i) x)
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Pos,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 1 μ] with u hu
    exact (show (0:Lo) u = 0 from hu).symm.le
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    apply D.pos_add _ ih
    rw [smul_apply,Pos,map_smul]
    filter_upwards [Lp.coeFn_smul (Flow.pr s i:ℂ) (D.j ((R^i) x)),D.pos_pow p hx i]
      with u hu hp
    rw [hu,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(Flow.weights_pos hs i).le,rfl⟩) hp

theorem improving_V [CompleteSpace E] (Y : Scale F) {B : E →L[ℂ] F →L[ℂ] ℂ}
    (hi : ∀ x y, B x y = ∫ t, D.j x t * Y.j y t ∂μ) {R : Op E} {τ : ℝ} (hs' : 0 < τ)
    (p : ∀ x, D.Pos x → D.Pos (R x)) (h : Tests R B)
    {x : E} (hx : D.Pos x) (ne : x ≠ 0) :
    ∀ᵐ t ∂μ, 0 < D.j (Flow.V R τ x) t := by
  let s := {t | D.j (Flow.V R τ x) t = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun
    (Lp.stronglyMeasurable _).measurable measurable_const
  let y := Y.i (ind s hs)
  have he : Y.j y =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) :=
    (Y.represent _).trans (indicatorConstLp_coeFn (hs := hs) (hμs := measure_ne_top μ s))
  have hy : y = 0 := by
    by_contra hy
    have hp (k : ℕ) : 0 ≤ B ((R^k) x) y := by
      rw [hi]
      apply integral_nonneg_of_ae
      filter_upwards [D.pos_pow p hx k,he] with t ht hu
      rw [hu]
      by_cases e : t ∈ s
      · rw [Set.indicator_of_mem e,mul_one]; exact ht
      · rw [Set.indicator_of_notMem e,mul_zero];exact le_rfl
    have q := Flow.strict_test h ne hy hp hs'
    have hz : B (Flow.V R τ x) y = 0 := by
      rw [hi]
      apply integral_eq_zero_of_ae
      filter_upwards [he] with t ht
      rw [ht]
      by_cases e : t ∈ s
      · rw [show D.j (Flow.V R τ x) t = 0 from e,zero_mul]; rfl
      · rw [Set.indicator_of_notMem e,mul_zero]; rfl
    simp [hz] at q
  rw [hy,map_zero] at he
  filter_upwards [D.pos_V hs' p hx,he,Lp.coeFn_zero ℂ 1 μ] with t ht hu hv
  apply ht.lt_of_ne
  intro e
  rw [show (0:Lo) t = 0 from hv, Set.indicator_of_mem (show t ∈ s from e.symm)] at hu
  exact zero_ne_one hu


theorem no_minorant [CompleteSpace E] {A : Op E} (ha : spectralRadius ℂ A = 0)
    (x : E) (hx : D.Pos x) (φ : E →L[ℂ] ℂ) (hp : ∀ u, D.Pos u → 0 ≤ φ u)
    (hs : 0 < (φ (A x)).re) :
    ¬ ∀ u, D.Pos u → D.Pos ((A - φ.smulRight x) u) := by
  intro h
  let P := A - φ.smulRight x
  have hi (k : ℕ) : 0 ≤ φ ((P^k) x) := hp _ (D.pos_pow h hx k)
  have hh (k : ℕ) (hk : 0 < (φ ((P^k) x)).re) : False := by
    have ht := radius_lower P x φ hi (show (0:ℝ) < 1 by norm_num) k hk
    have e : perturb P x φ 1 = A := by simp [perturb,P]
    rw [e,one_mul,radius,ha,ENNReal.toReal_zero,zero_pow (by omega : k+1 ≠ 0)] at ht
    exact hk.not_ge ht
  obtain ⟨hr,hc⟩ := Complex.nonneg_iff.mp (hp _ hx)
  rcases hr.eq_or_lt with he|he
  · have hz : φ x = 0 := Complex.ext he.symm hc.symm
    apply hh 1
    rw [pow_one]
    simpa only [P,sub_apply,smulRight_apply,hz,zero_smul,sub_zero] using hs
  · exact hh 0 (by simpa using he)

end Scale
end Beyond

end

/- Module Series -/
/-! The entire moment transform, the resolvent identity and eigenvectors. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)

def F (z : ℂ) := φ ((z • Ring.inverse (1 - z • A)) x)

theorem outside (h : spectralRadius ℂ A = 0) {w : ℂ} (hw : w ≠ 0) :
    w ∈ resolventSet ℂ A := by
  apply spectrum.mem_resolventSet_of_spectralRadius_lt
  rw [h]
  exact ENNReal.coe_pos.mpr (nnnorm_pos.mpr hw)

theorem unit (h : spectralRadius ℂ A = 0) (z : ℂ) : IsUnit (1 - z • A) := by
  by_cases hz : z = 0
  · simp [hz]
  have e : 1 - z • A = algebraMap ℂ (Op E) z * (algebraMap ℂ (Op E) z⁻¹ - A) := by
    rw [mul_sub,← map_mul,mul_inv_cancel₀ hz,map_one,Algebra.algebraMap_eq_smul_one z,smul_mul_assoc,one_mul]
  rw [e]
  exact ((isUnit_iff_ne_zero.mpr hz).map _).mul (outside A h (inv_ne_zero hz))

theorem entire [CompleteSpace E] (h : spectralRadius ℂ A = 0) : Differentiable ℂ (F A x φ) := by
  have hd : Differentiable ℂ (fun z : ℂ => Ring.inverse (1 - z • A)) := by
    intro z
    have hg : DifferentiableAt ℂ (fun v : ℂ => 1 - v • A) z := by fun_prop
    exact hg.inverse (unit A h z)
  exact φ.differentiable.comp ((differentiable_id.smul hd).clm_apply (differentiable_const _))

theorem value (h : spectralRadius ℂ A = 0) {w : ℂ} (hw : w ≠ 0) :
    F A x φ w⁻¹ = φ (resolvent A w x) := by
  have hk := outside A h hw
  let K := algebraMap ℂ (Op E) w - A
  let B := 1 - w⁻¹ • A
  have eq : K * (w⁻¹ • Ring.inverse B) = 1 := by
    rw [mul_smul_comm,← smul_mul_assoc,show w⁻¹ • K = B by
      simp only [K,B,smul_sub,Algebra.algebraMap_eq_smul_one,smul_smul,inv_mul_cancel₀ hw,one_smul]]
    exact Ring.mul_inverse_cancel B (unit A h w⁻¹)
  have e := Ring.inverse_mul_cancel_left K (w⁻¹ • Ring.inverse B) hk
  rw [eq,mul_one] at e
  rw [F,← e]
  rfl

variable [CompleteSpace E]

theorem expansion (h : spectralRadius ℂ A = 0) (z : ℂ) :
    HasSum (fun k : ℕ => z^(k+1) * φ ((A^k) x)) (F A x φ z) := by
  let r := 1/(‖z‖+1)
  have hr : radius A < r := by simp [radius,h,r]; positivity
  have hz : ‖z‖*r < 1 := by
    rw [show ‖z‖*r = ‖z‖/(‖z‖+1) by dsimp [r]; ring]
    exact (div_lt_one (by positivity : 0 < ‖z‖+1)).mpr (by linarith)
  have su : Summable (fun k : ℕ => (z • A)^k) := by
    apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (show 0 ≤ ‖z‖*r by dsimp [r]; positivity) hz)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [power_upper A hr] with n hn
    rw [smul_pow,norm_smul,norm_pow,mul_pow]
    gcongr
  have eq := Ring.inverse_mul_cancel_left _ (unit A h z)
    (y := ∑' k : ℕ, (z • A)^k)
  rw [su.one_sub_mul_tsum_pow,mul_one] at eq
  have he := φ.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum (su.hasSum.const_smul z))
  rw [F,eq]
  simpa only [apply_apply,smul_pow,smul_apply,map_smul,smul_eq_mul,pow_succ',mul_assoc] using he

end Transform
end Beyond

end

/- Module Roots -/
/-! A root of the scalar equation gives a nonzero eigenvector. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (h : spectralRadius ℂ A = 0)
include h

theorem roots {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    w ∈ spectrum ℂ (A + s • φ.smulRight x) ↔ s * F A x φ w⁻¹ = 1 := by
  rw [value A x φ h hw]
  exact rank_one_spectrum A x φ s w (by simpa [spectrum] using outside A h hw)

theorem eigen {w s : ℂ} (hw : w ≠ 0) (hm : w ∈ spectrum ℂ (A + s • φ.smulRight x)) :
    ∃ y : E, y ≠ 0 ∧ (A + s • φ.smulRight x) y = w • y := by
  have eq := (roots A x φ h hw s).mp hm
  rw [value A x φ h hw] at eq
  let K := algebraMap ℂ (Op E) w - A
  have hk : IsUnit K := outside A h hw
  let y := resolvent A w x
  have hK : K y = x := by
    change (K * resolvent A w) x = x
    rw [spectrum.resolvent_eq (outside A h hw),show K * ↑hk.unit⁻¹ = 1 from hk.mul_val_inv]
    rfl
  refine ⟨y,fun e => ?_,?_⟩
  · change s * φ y = 1 at eq
    simp [e] at eq
  · change A y + s • (φ y • x) = w • y
    change w • y - A y = x at hK
    rw [smul_smul,show s * φ y = 1 from eq,one_smul,← hK]
    abel

theorem circle [CompleteSpace E] {s : ℂ} (hs : s ≠ 0) {r : ℝ} (hr : 0 < r)
    (hb : ∀ z : ℂ, ‖z‖ = r → 2 * ‖s⁻¹‖ < ‖F A x φ z‖) :
    ∃ w ∈ spectrum ℂ (A + s • φ.smulRight x), w ≠ 0 ∧ r⁻¹ ≤ ‖w‖ := by
  have hz : F A x φ 0 = 0 := by simp [F]
  obtain ⟨z,hle,he⟩ := hits_disk hr (entire A x φ h) hz hb
  have hn : z ≠ 0 := fun e => inv_ne_zero hs (he.symm.trans (by rw [e,hz]))
  refine ⟨z⁻¹, (roots A x φ h (inv_ne_zero hn) s).mpr ?_,inv_ne_zero hn,?_⟩
  · rw [inv_inv,he,mul_inv_cancel₀ hs]
  · rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr hn) hle

end Transform
end Beyond

end

/- Module Axis -/
/-! Comparison on the positive axis and the phase of a peripheral root. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Transform
variable {G : ℂ → ℂ} {a : ℕ → ℂ}
    (su : ∀ z : ℂ, HasSum (fun k : ℕ => z^(k+1) * a k) (G z)) (hp : ∀ k, 0 ≤ a k)
include su hp

theorem axis {r : ℝ} (hr : 0 ≤ r) : 0 ≤ G r := by
  exact (su r).nonneg fun i => mul_nonneg (pow_nonneg
    (Complex.nonneg_iff.mpr ⟨hr,rfl⟩) _) (hp i)

omit su in
theorem term (z : ℂ) (k : ℕ) :
    (z^(k+1) * a k).re ≤ ((‖z‖:ℂ)^(k+1) * a k).re := by
  have hs : 0 ≤ (‖z‖:ℂ) := Complex.nonneg_iff.mpr ⟨norm_nonneg _,rfl⟩
  rw [Complex.re_eq_norm.mpr (mul_nonneg (pow_nonneg hs _) (hp k))]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg (norm_nonneg _)]

theorem compare (z : ℂ) : (G z).re ≤ (G ‖z‖).re :=
  hasSum_le (term hp z) (Complex.reCLM.hasSum (su z)) (Complex.reCLM.hasSum (su ‖z‖))

theorem phase {z : ℂ} (he : (G z).re = (G ‖z‖).re)
    (h₁ : 0 < (a 1).re) (h₂ : 0 < (a 2).re) : z = (‖z‖:ℂ) := by
  have key (k : ℕ) (hk : 0 < (a k).re) : z^(k+1) = (‖z‖:ℂ)^(k+1) := by
    have eq : (z^(k+1) * a k).re = ((‖z‖:ℂ)^(k+1) * a k).re := by
      refine (term hp z k).eq_or_lt.resolve_right fun ht => he.not_lt ?_
      exact hasSum_lt (f := fun j => (z^(j+1) * a j).re)
        (g := fun j => ((‖z‖:ℂ)^(j+1) * a j).re) (i := k) (term hp z) ht (Complex.reCLM.hasSum (su z)) (Complex.reCLM.hasSum (su ‖z‖))
    rw [Complex.mul_re,Complex.mul_re,← (Complex.nonneg_iff.mp (hp k)).2,
      mul_zero,mul_zero,sub_zero,sub_zero] at eq
    have e := mul_right_cancel₀ hk.ne' eq
    rw [← Complex.ofReal_pow,Complex.ofReal_re,← norm_pow] at e
    exact (Complex.eq_re_of_ofReal_le (r := 0) (by
      rw [Complex.ofReal_zero]; exact Complex.re_eq_norm.mp e)).trans
        (by rw [e,norm_pow,Complex.ofReal_pow])
  by_cases hz : z = 0
  · simp [hz]
  have e₃ : z^3 = (‖z‖:ℂ)^3 := key 2 h₂
  rw [pow_succ z 2,pow_succ _ 2,← show z^2 = (‖z‖:ℂ)^2 from key 1 h₁] at e₃
  exact mul_left_cancel₀ (pow_ne_zero 2 hz) e₃

end Transform
end Beyond

end

/- Module AxisMax -/
/-! A maximal scalar root on the positive axis. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem bound {P : Op E} {z : ℂ} (hz : z ∈ spectrum ℂ P) : ‖z‖ ≤ radius P := by
  have hle : (‖z‖₊:ℝ≥0∞) ≤ spectralRadius ℂ P := by
    by_contra! hn
    exact hz (spectrum.mem_resolventSet_of_spectralRadius_lt hn)
  exact ENNReal.toReal_mono (ne_of_lt ((spectralRadius_le_nnnorm (𝕜 := ℂ) P).trans_lt
    ENNReal.coe_lt_top)) hle

theorem real_root {P : Op E} {G : ℂ → ℂ} {a : ℕ → ℂ} {c : ℝ}
    (hc : 0 < c) (hr : 0 < radius P) (hd : Continuous G) (h0 : G 0 = 0)
    (su : ∀ z : ℂ, HasSum (fun k : ℕ => z^(k+1) * a k) (G z)) (hp : ∀ k, 0 ≤ a k)
    (eq : ∀ w : ℂ, w ≠ 0 → (w ∈ spectrum ℂ P ↔ G w⁻¹ = c)) [Nontrivial E] :
    (radius P : ℂ) ∈ spectrum ℂ P := by
  obtain ⟨w,hw,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius P
  have he' : ‖w‖ = radius P := by rw [radius,← he,ENNReal.coe_toReal]; rfl
  have hw' : w ≠ 0 := norm_pos_iff.mp (by rw [he']; exact hr)
  have hc' := compare su hp w⁻¹
  rw [(eq w hw').mp hw,Complex.ofReal_re,norm_inv,he'] at hc'
  have hu : Continuous (fun t : ℝ => (G t).re) := Complex.continuous_re.comp (hd.comp Complex.continuous_ofReal)
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc (inv_pos.mpr hr).le hu.continuousOn
    (show c ∈ Set.Icc (G (↑(0:ℝ))).re (G (↑(radius P)⁻¹)).re from
      ⟨by simp [h0,hc.le],hc'⟩)
  have ht' : 0 < t := ht.1.lt_of_ne fun e => by
    simp [← e,h0] at heq
    exact hc.ne heq
  have hmem : (↑t:ℂ)⁻¹ ∈ spectrum ℂ P := by
    apply (eq _ (inv_ne_zero (Complex.ofReal_eq_zero.not.mpr ht'.ne'))).mpr
    rw [inv_inv]
    exact (Complex.eq_re_of_ofReal_le (r := 0) (by rw [Complex.ofReal_zero];exact axis su hp ht.1)).trans
      (congrArg Complex.ofReal heq)
  have hb := bound hmem
  rw [norm_inv,Complex.norm_of_nonneg ht.1] at hb
  have te := le_antisymm ht.2 ((inv_le_comm₀ ht' hr).mp hb)
  rw [te,Complex.ofReal_inv,inv_inv] at hmem
  exact hmem

end Transform
end Beyond

end

/- Module Periphery -/
/-! The positive spectral radius is an eigenvalue. Two moments give uniqueness on its circle. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (h : spectralRadius ℂ A = 0)
    (hp : ∀ k : ℕ, 0 ≤ φ ((A^k) x)) {s : ℝ} (hs : 0 < s)
include h hs

omit [CompleteSpace E] in
theorem equation {w : ℂ} (hw : w ≠ 0) :
    w ∈ spectrum ℂ (perturb A x φ s) ↔ F A x φ w⁻¹ = (↑(s⁻¹):ℂ) := by
  rw [perturb,roots A x φ h hw,Complex.ofReal_inv]
  have hn := Complex.ofReal_eq_zero.not.mpr hs.ne'
  exact ⟨fun e => mul_left_cancel₀ hn (e.trans (mul_inv_cancel₀ hn).symm),
    fun e => by rw [e,mul_inv_cancel₀ hn]⟩

variable [Nontrivial E]
include hp

theorem principal (hne : ∃ k : ℕ, 0 < (φ ((A^k) x)).re) :
    0 < radius (perturb A x φ s) ∧
    (↑(radius (perturb A x φ s)):ℂ) ∈ spectrum ℂ (perturb A x φ s) ∧
    ∃ y : E, y ≠ 0 ∧ perturb A x φ s y = (↑(radius (perturb A x φ s)):ℂ) • y := by
  obtain ⟨k,hk⟩ := hne
  have hr : 0 < radius (perturb A x φ s) := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
    intro e
    have b := radius_lower A x φ hp hs k hk
    rw [← e,zero_pow (by omega : k+1 ≠ 0)] at b
    exact (mul_pos hs hk).not_ge b
  have hm := real_root (inv_pos.mpr hs) hr (entire A x φ h).continuous (by simp [F])
    (expansion A x φ h) hp (fun _ hw => equation A x φ h hs hw)
  exact ⟨hr,hm,eigen A x φ h (Complex.ofReal_eq_zero.not.mpr hr.ne') hm⟩

theorem peripheral (h₁ : 0 < (φ ((A^1) x)).re) (h₂ : 0 < (φ ((A^2) x)).re)
    {w : ℂ} (hw : w ∈ spectrum ℂ (perturb A x φ s)) (he : ‖w‖ = radius (perturb A x φ s)) :
    w = ↑(radius (perturb A x φ s)) := by
  obtain ⟨hr,hm,_⟩ := principal A x φ h hp hs ⟨1,h₁⟩
  have hn := norm_pos_iff.mp (he.symm ▸ hr : 0 < ‖w‖)
  have eq := (equation A x φ h hs hn).mp hw
  have eq' := (equation A x φ h hs (Complex.ofReal_eq_zero.not.mpr hr.ne')).mp hm
  have e : (F A x φ w⁻¹).re = (F A x φ ‖w⁻¹‖).re := by
    rw [norm_inv,he,Complex.ofReal_inv,eq',eq]
  have ht := phase (expansion A x φ h) hp e h₁ h₂
  rw [norm_inv,he,Complex.ofReal_inv] at ht
  exact inv_injective ht

end Transform
end Beyond

end

/- Module Closure -/
/-! Transfer all integral tests to both strictly positive transforms. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {R U : Op E} {B : E →L[ℂ] F →L[ℂ] ℂ}

theorem Tests.transfer (h : Tests R B) (hc : ∀ M : Submodule ℂ E,
    IsClosed (M : Set E) → Stable M U → Stable M R)
    (hn : ∀ x : E, x ≠ 0 → ∀ y : F, y ≠ 0 → U x ≠ 0) : Tests U B := by
  intro x hx y hy
  let f := B.flip y
  let M : Submodule ℂ E := ⨅ k : ℕ, LinearMap.ker ((f.comp (U^k)).toLinearMap)
  have close : IsClosed (M : Set E) := by
    unfold M
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun k => (f.comp (U^k)).isClosed_ker
  have mem (v : E) : v ∈ M ↔ ∀ k : ℕ, f ((U^k) v) = 0 := Submodule.mem_iInf _
  have st : Stable M R := by
    apply hc M close
    intro v hv
    rw [mem] at hv ⊢
    intro k
    simpa only [pow_succ,mul_apply_eq_comp] using hv (k+1)
  have hv : (U^2) x ∉ M := by
    intro hu
    have ne : (U^2) x ≠ 0 := by rw [pow_two,mul_apply_eq_comp];exact hn _ (hn x hx y hy) y hy
    obtain ⟨k,_,hk⟩ := h.moments _ ne y hy 0
    have e := (mem _).mp (Flow.stable_pow st k _ hu) 0
    apply hk
    simpa [f] using e
  rw [mem] at hv
  push Not at hv
  obtain ⟨k,hk⟩ := hv
  let c := (f ((U^k) ((U^2) x)))⁻¹
  refine ⟨monomial k c,?_⟩
  rw [mul_comm,map_mul,aeval_monomial,map_pow,aeval_X,← Algebra.smul_def,
    smul_mul_assoc,smul_apply,mul_apply_eq_comp,map_smul,smul_apply,smul_eq_mul]
  change 0 < (c * f ((U^k) ((U^2) x))).re
  rw [show c * f ((U^k) ((U^2) x)) = 1 from inv_mul_cancel₀ hk]
  exact zero_lt_one

variable [CompleteSpace E]
theorem Tests.improved [Nontrivial E] (h : Tests R B) (b : ‖R‖ ≤ 1)
    (d : Decay.FastDecay R) : Tests (improve R) B := by
  apply h.transfer (fun _ hc => (stable_iff b d hc).mp)
  intro x hx y hy he
  have hz : geom R x = x := by
    rw [(improve_eq b).1,sub_apply,one_apply_eq_self] at he
    exact sub_eq_zero.mp he
  rw [improve,mul_apply_eq_comp,hz,half,smul_apply] at he
  have hr : R x ≠ 0 := square_ne_zero (φ := B.flip y) (h x hx y hy)
  exact smul_ne_zero (inv_ne_zero (by norm_num : (2:ℂ) ≠ 0)) hr he

theorem Tests.time_map (h : Tests R B) (hr : spectralRadius ℂ R = 0)
    {s : ℝ} (hs : 0 < s) : Tests (Flow.V R s) B := by
  apply h.transfer (fun _ hc => (Flow.stable hr hs hc).mp)
  intro x hx y hy he
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  have hn := Complex.ofReal_eq_zero.not.mpr (Real.exp_pos (-s)).ne'
  rw [Flow.V,smul_apply] at he
  have hz := (smul_eq_zero.mp he).resolve_left hn
  obtain ⟨a,ha⟩ := (NormedSpace.isUnit_exp (s • R)).exists_left_inv
  apply hx
  have e := congrArg (fun W : Op E => W x) ha
  simpa only [mul_apply_eq_comp,hz,map_zero,one_apply_eq_self] using e.symm

end Beyond

end

/- Module Avoid -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

/-- At least one of N+1 radii avoids the moduli of all N roots. -/
theorem avoid {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    (b : Finset ℂ) (hb : b.card ≤ N) :
    ∃ ρ ∈ Set.Icc s (2*s), ∀ u ∈ b, s ≤ 4 * (N:ℝ) * |ρ - ‖u‖| := by
  classical
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let t (i : Fin (N+1)) := s + (i.val:ℝ)*s/N
  have ht (i : Fin (N+1)) : t i ∈ Set.Icc s (2*s) := by
    have hi : (i.val:ℝ) ≤ N := by exact_mod_cast (show i.val ≤ N by omega)
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    have a : (i.val:ℝ)*s/N ≤ s := (div_le_iff₀ hn).mpr (by rw [mul_comm s];gcongr)
    unfold t
    linarith
  by_contra! h
  choose v hv hd using fun i => h (t i) (ht i)
  let f (i : Fin (N+1)) : b := ⟨v i,hv i⟩
  have sep (i j : Fin (N+1)) (hij : i < j) (he : f i = f j) : False := by
    have he' : v i = v j := congrArg Subtype.val he
    have hi := hd i
    rw [he'] at hi
    have hj := hd j
    have hgap : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have d : s ≤ (N:ℝ) * (t j - t i) := by
      rw [show (N:ℝ) * (t j - t i) = ((j.val:ℝ)-i.val)*s by unfold t;field_simp;ring]
      nlinarith only [hs,hgap]
    linarith only [d,hi,hj,hs,
      mul_le_mul_of_nonneg_left (neg_le_abs (t i - ‖v j‖)) hn.le,
      mul_le_mul_of_nonneg_left (le_abs_self (t j - ‖v j‖)) hn.le]
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (sep _ _ h he).elim
    · exact h
    · exact (sep _ _ h he.symm).elim
  have hl := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at hl
  omega

end Beyond.Growth

end

/- Module CirclePoly -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

theorem product_bound {z w : ℂ} {D : ℝ} (hd : 0 ≤ D) (l : Multiset ℂ)
    (h : ∀ u ∈ l, ‖w-u‖ ≤ D * ‖z-u‖) :
    ‖(l.map fun u => w-u).prod‖ ≤ D^l.card * ‖(l.map fun u => z-u).prod‖ := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons u l ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    apply (mul_le_mul (h u (by simp)) (ih fun a ha => h a (by simp [ha]))
      (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).trans
    exact le_of_eq (by ring)

/-- The same circle works for every evaluation on the smaller disc. -/
theorem poly_circle (p : ℂ[X]) {N : ℕ} (hn : 0 < N) (hdeg : p.natDegree ≤ N)
    {s : ℝ} (hs : 0 < s) :
    ∃ ρ ∈ Set.Icc s (2*s), ∀ z w : ℂ, ‖z‖ = ρ → ‖w‖ ≤ s →
      ‖p.eval w‖ ≤ (20 * (N:ℝ))^N * ‖p.eval z‖ := by
  classical
  have hp := IsAlgClosed.splits p
  have hd := hp.natDegree_eq_card_roots
  obtain ⟨ρ,hρ,hu⟩ := avoid hn hs p.roots.toFinset
    (p.roots.toFinset_card_le.trans (hd ▸ hdeg))
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hD : 1 ≤ 20 * (N:ℝ) := by linarith
  refine ⟨ρ,hρ,fun z w hz hw => ?_⟩
  have h (u : ℂ) (hm : u ∈ p.roots) : ‖w-u‖ ≤ (20 * (N:ℝ)) * ‖z-u‖ := by
    have ht := hu u (Multiset.mem_toFinset.mpr hm)
    rw [← hz] at ht
    have b := ht.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z u) (by positivity))
    have a := norm_sub_le w z
    have c : ‖w-u‖ ≤ ‖w-z‖ + ‖z-u‖ := by simpa only [dist_eq_norm] using dist_triangle w z u
    linarith only [hw,hz,hρ.2,b,a,c,
      norm_nonneg (z-u),mul_le_mul_of_nonneg_right hn' (norm_nonneg (z-u))]
  rw [hp.eval_eq_prod_roots,hp.eval_eq_prod_roots,norm_mul,norm_mul]
  have b := product_bound (zero_le_one.trans hD) p.roots h
  rw [← hd] at b
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  gcongr

end Beyond.Growth

end

/- Module PartialSum -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

def truncation (a : ℕ → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range N, monomial (k+1) (a k)

theorem truncation_deg (a : ℕ → ℂ) (N : ℕ) : (truncation a N).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hk)

theorem truncation_eval (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    (truncation a N).eval z = ∑ k ∈ Finset.range N, z^(k+1) * a k := by
  simp only [truncation,eval_finsetSum,eval_monomial,mul_comm]

theorem truncation_err {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hu : ∀ z, HasSum (fun k => z^(k+1) * a k) (F z))
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ k, 1 ≤ k → ‖a k‖ ≤ C * Real.exp (-((k:ℝ)^3)))
    {N : ℕ} (hn : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ Real.exp ((N:ℝ)^2 / 8)) :
    ‖F z - (truncation a N).eval z‖ ≤ C * (1 - Real.exp (-1))⁻¹ := by
  rw [truncation_eval]
  have ht := (hasSum_nat_add_iff' N).mpr (hu z)
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  apply ht.norm_le_of_bounded ((hasSum_geometric_of_lt_one (Real.exp_pos _).le he).mul_left C)
  intro i
  let k := i+N
  have hk : 1 ≤ k := by unfold k;omega
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hi : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by unfold k;omega)
  have hN : (N:ℝ) ≤ k := by exact_mod_cast (show N ≤ k by unfold k;omega)
  rw [norm_mul,norm_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (ha k hk)
    (norm_nonneg _) (by positivity)).trans
  rw [mul_left_comm,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_add,Nat.cast_one]
  have hsq : (N:ℝ)^2 ≤ (k:ℝ)^2 := by gcongr
  have hs : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hk'
  nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hk' (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℝ) by positivity),hi,hk',sq_nonneg ((k:ℝ)-1)]

end Beyond.Growth

end

/- Module Peak -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

/-- Maximum modulus on the circle. The fixed sphere makes continuity immediate. -/
def M (F : ℂ → ℂ) (r : ℝ) := sSup ((fun u : ℂ => ‖F (r • u)‖) '' sphere 0 1)

theorem continuous_M {F : ℂ → ℂ} (hf : Continuous F) : Continuous (M F) := by
  apply (isCompact_sphere (0:ℂ) 1).continuous_sSup (f := fun r : ℝ => fun u : ℂ => ‖F (r • u)‖)
  change Continuous (fun p : ℝ × ℂ => ‖F (p.1 • p.2)‖)
  fun_prop

theorem peak {F : ℂ → ℂ} (hf : Continuous F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖F z‖ = M F r ∧ ∀ w : ℂ, ‖w‖ = r → ‖F w‖ ≤ M F r := by
  let g := fun u : ℂ => ‖F (r • u)‖
  obtain ⟨u,hu,h⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ⟨1,by simp⟩ (f := g) (by unfold g;fun_prop)
  have e : M F r = g u := IsGreatest.csSup_eq
    ⟨⟨u,hu,rfl⟩,by rintro _ ⟨v,hv,rfl⟩;exact h hv⟩
  rw [e]
  have hu' : ‖u‖ = 1 := by simpa using hu
  refine ⟨r • u,by rw [norm_smul,hu',Real.norm_eq_abs,abs_of_nonneg hr,mul_one],rfl,?_⟩
  intro w hw
  rcases hr.eq_or_lt with h0|hp
  · simp [g,← h0,norm_eq_zero.mp (hw.trans h0.symm)]
  have hm : r⁻¹ • w ∈ sphere (0:ℂ) 1 := by
    simp [hw,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  simpa only [g,smul_inv_smul₀ hp.ne'] using (show g (r⁻¹ • w) ≤ g u from h hm)

theorem bound_disc {F : ℂ → ℂ} (hf : Differentiable ℂ F) {r C : ℝ} (hr : 0 < r)
    (hb : ∀ w : ℂ, ‖w‖ = r → ‖F w‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖F z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := r)) hf.diffContOnCl
  · rw [frontier_closedBall _ hr.ne']
    exact fun w hw => hb w (by simpa using hw)
  · exact subset_closure (by simpa using hz)

theorem le_M {F : ℂ → ℂ} (hf : Differentiable ℂ F) {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖F z‖ ≤ M F r :=
  bound_disc hf hr (peak hf.continuous hr.le).choose_spec.2.2 hz

end Beyond.Growth

end

/- Module GrowthData -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

/-- Scalar conditions supplied below by the rank-one moment transform. -/
structure Data (F : ℂ → ℂ) where
  a : ℕ → ℂ
  g : ℕ → ℂ → ℂ
  dg : ∀ k, Differentiable ℂ (g k)
  init : ∀ z, F z = z * g 0 z
  step : ∀ k z, g k z = a k + z * g (k+1) z
  series : ∀ z, HasSum (fun k => z^(k+1) * a k) (F z)
  large : ∀ m, ∃ k ≥ m, a k ≠ 0
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ‖a k‖ ≤ C * Real.exp (-((k:ℝ)^3))

namespace Data
variable {F : ℂ → ℂ} (d : Data F)
include d

theorem diff : Differentiable ℂ F := by
  rw [show F = (fun z => z * d.g 0 z) from funext d.init]
  exact differentiable_id.mul (d.dg 0)
theorem zero : F 0 = 0 := by rw [d.init,zero_mul]
theorem factor (r : ℝ) (hr : 0 < r) : M F r = r * M (d.g 0) r := by
  obtain ⟨z,hz,he,hb⟩ := peak d.diff.continuous hr.le
  obtain ⟨w,hw,he',hb'⟩ := peak (d.dg 0).continuous hr.le
  apply le_antisymm
  · rw [← he,d.init,norm_mul,hz]
    exact mul_le_mul_of_nonneg_left (hb' z hz) hr.le
  · rw [← he',← hw,← norm_mul,← d.init,hw]
    exact hb _ hw

theorem dilate {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    s * M F r ≤ r * M F s := by
  obtain ⟨z,hz,he,_⟩ := peak (d.dg 0).continuous hr.le
  have hb := le_M (d.dg 0) (hr.trans_le hs) (hz.le.trans hs)
  rw [d.factor r hr,d.factor s (hr.trans_le hs),← he,mul_left_comm]
  gcongr
  exact hr.le.trans hs

theorem coeff_bound {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r^(k+1) * ‖d.a k‖ ≤ 2^k * M F r := by
  have hz (j : ℕ) : ‖d.a j‖ ≤ M (d.g j) r := by
    have h := le_M (d.dg j) hr (z := 0) (by simpa using hr.le)
    rwa [d.step,zero_mul,add_zero] at h
  have step (j : ℕ) : r * M (d.g (j+1)) r ≤ 2 * M (d.g j) r := by
    obtain ⟨w,hw,he,_⟩ := peak (d.dg (j+1)).continuous hr.le
    have h := norm_sub_le (d.g j w) (d.a j)
    rw [show d.g j w - d.a j = w * d.g (j+1) w from by rw [d.step,add_sub_cancel_left],
      norm_mul,hw,he] at h
    linarith only [h,hz j,le_M (d.dg j) hr hw.le]
  refine (mul_le_mul_of_nonneg_left (hz k) (by positivity : 0 ≤ r^(k+1))).trans ?_
  induction k with
  | zero => simp [d.factor r hr]
  | succ k ih =>
    rw [pow_succ r (k+1),mul_assoc]
    apply (mul_le_mul_of_nonneg_left (step k) (by positivity : 0 ≤ r^(k+1))).trans
    rw [mul_left_comm,pow_succ' (2:ℝ),mul_assoc]
    gcongr
end Data

end Beyond.Growth

end

/- Module GrowthLower -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

namespace Data
variable {F : ℂ → ℂ} (d : Data F)
include d

theorem positive {r : ℝ} (hr : 0 < r) : 0 < M F r := by
  obtain ⟨k,_,hk⟩ := d.large 0
  exact pos_of_mul_pos_right ((mul_pos (pow_pos hr _) (norm_pos_iff.mpr hk)).trans_le
    (d.coeff_bound hr k)) (by positivity : (0:ℝ) ≤ 2^k)

theorem strict {r s : ℝ} (hr : 0 < r) (hs : r < s) : M F r < M F s := by
  exact lt_of_mul_lt_mul_left
    ((mul_lt_mul_of_pos_right hs (d.positive hr)).trans_le (d.dilate hr hs.le)) hr.le

theorem largeM (m : ℕ) : ∀ᶠ r : ℝ in atTop, r^m < M F r := by
  obtain ⟨k,hk,ha⟩ := d.large m
  have hp := norm_pos_iff.mpr ha
  filter_upwards [eventually_gt_atTop ((2:ℝ)^k / ‖d.a k‖),eventually_ge_atTop (1:ℝ)] with r h hr
  have h₁ := (div_lt_iff₀ hp).mp h
  have h₂ := mul_lt_mul_of_pos_right h₁ (pow_pos (zero_lt_one.trans_le hr) m)
  have h₃ : r ^ (m+1) ≤ r ^ (k+1) := pow_le_pow_right₀ hr (by omega)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^k)
  refine h₂.trans_le (le_trans ?_ (d.coeff_bound (zero_lt_one.trans_le hr) k))
  rw [mul_right_comm,mul_comm r,← pow_succ]
  exact mul_le_mul_of_nonneg_right h₃ hp.le

theorem unbounded : Tendsto (M F) atTop atTop :=
  tendsto_atTop_mono' atTop (by filter_upwards [d.largeM 1] with r h;simpa using h.le) tendsto_id

theorem inverse_exists {t : ℝ} (ht : 0 < t) : ∃! r : ℝ, 0 < r ∧ M F r = t := by
  obtain ⟨u,hu,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (d.unbounded.eventually_ge_atTop t)).exists
  obtain ⟨z,hz,hm,_⟩ := peak d.diff.continuous (le_refl (0:ℝ))
  have hzero : M F 0 = 0 := by rw [← hm,norm_eq_zero.mp hz,d.zero,norm_zero]
  obtain ⟨r,hr,h⟩ := intermediate_value_Icc hu.le (continuous_M d.diff.continuous).continuousOn
    (show t ∈ Set.Icc (M F 0) (M F u) from ⟨hzero.le.trans ht.le,he⟩)
  have hr' := hr.1.lt_of_ne (fun e => ht.ne (hzero.symm.trans (e.symm ▸ h)))
  refine ⟨r,⟨hr',h⟩,fun s hs => ?_⟩
  rcases lt_trichotomy s r with a|a|a
  · exact ((d.strict hs.1 a).ne (hs.2.trans h.symm)).elim
  · exact a
  · exact ((d.strict hr' a).ne (h.trans hs.2.symm)).elim

end Data

end Beyond.Growth

end

/- Module CircleSize -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open Real

/-- On logarithmic scale the cost of choosing a good circle is sublinear. -/
theorem budget : ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, 0 < N → (N:ℝ) ≤ 7*t^2 →
    8 * (20 * (N:ℝ))^N ≤ exp (t^3) := by
  have ev := (tendsto_exp_mul_div_rpow_atTop 2 (1/14) (by norm_num)).eventually_ge_atTop 140
  filter_upwards [ev,eventually_ge_atTop (4:ℝ)] with t ht ht' N _ hN
  have ht0 : 0 < t := by linarith
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast] at ht
  have h : 20 * (N:ℝ) ≤ exp (1/14*t) := by
    linarith only [hN,(le_div_iff₀ (by positivity : 0 < t^2)).mp ht]
  have b : 8 ≤ exp (t^3/2) := by
    have h4 : (4:ℝ)^3 ≤ t^3 := by gcongr
    linarith [add_one_le_exp (t^3/2)]
  refine (mul_le_mul b (pow_le_pow_left₀ (by positivity) h N)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hN ht0.le]

def u (r : ℝ) := √(√(log r))
theorem u_top : Tendsto u atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)

theorem u_four {r : ℝ} (hr : 1 ≤ r) : u r ^ 4 = log r := by
  unfold u
  rw [show 4 = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (sqrt_nonneg _),Real.sq_sqrt (log_nonneg hr)]

theorem sizes : ∀ᶠ r : ℝ in atTop, ∃ N : ℕ, 0 < N ∧
    2 * (r * exp (u r ^ 3)) ≤ exp ((N:ℝ)^2 / 8) ∧
    8 * (20 * (N:ℝ))^N ≤ exp (u r ^ 3) := by
  filter_upwards [u_top.eventually budget,u_top.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with r hb ht hr
  let t := u r
  let N := ⌈6*t^2⌉₊
  have ht' : 2 ≤ t := ht
  have ht2 : 1 ≤ t^2 := one_le_pow₀ (by linarith)
  have hn : 6*t^2 ≤ (N:ℝ) := Nat.le_ceil _
  have hp : 0 < (N:ℝ) := by linarith
  have hu : (N:ℝ) ≤ 7*t^2 := by
    have h : (N:ℝ) < 6*t^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hn' : 0 < N := by exact_mod_cast hp
  refine ⟨N,hn',?_,hb N hn' hu⟩
  have hr0 := zero_lt_one.trans_le hr
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hr0.ne' (by positivity),Real.log_exp,← u_four hr]
  have hsq : (6*t^2)^2 ≤ (N:ℝ)^2 := by gcongr
  have h4 : 1 ≤ t^4 := one_le_pow₀ (by linarith)
  change log 2 + (t^4 + t^3) ≤ _
  nlinarith only [hsq,h4,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right ht' (show 0 ≤ t^3 from pow_nonneg (by linarith) _)]

theorem overhead (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, u r ^ 3 + log 2 ≤ δ * log r := by
  filter_upwards [u_top.eventually_ge_atTop (2/δ),u_top.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with r hu ht hr
  rw [← u_four hr]
  have h := (div_le_iff₀ hd).mp hu
  have h3 : 1 ≤ u r ^ 3 := one_le_pow₀ ht
  nlinarith only [h3,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right h (zero_le_one.trans h3)]

end Beyond.Growth

end

/- Module MinMod -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open Real

namespace Data
variable {F : ℂ → ℂ} (d : Data F)
include d

theorem min_circle :
    ∀ᶠ r : ℝ in atTop, ∃ ρ ∈ Set.Icc r (2 * (r * exp (u r ^ 3))),
      ∀ z : ℂ, ‖z‖ = ρ → 2 * M F r < ‖F z‖ := by
  obtain ⟨C,hc,ha⟩ := d.decay
  let B := C * (1 - exp (-1))⁻¹
  filter_upwards [sizes,d.unbounded.eventually_gt_atTop B,eventually_gt_atTop (0:ℝ)]
    with r hn hm hr
  obtain ⟨N,hN,hb,hd⟩ := hn
  let s := r * exp (u r ^ 3)
  let D := (20 * (N:ℝ))^N
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ D := one_le_pow₀ (by linarith)
  have hrs : r ≤ s := le_mul_of_one_le_right hr.le (by linarith only [hd,hD])
  have hs := hr.trans_le hrs
  have grow : 8 * D * M F r ≤ M F s := by
    apply le_of_mul_le_mul_left _ hr
    apply le_trans _ (d.dilate hr hrs)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hr.le) (d.positive hr).le
  obtain ⟨ρ,hρ,hp⟩ := poly_circle (truncation d.a N) hN (truncation_deg _ _) hs
  obtain ⟨w,hw,he,_⟩ := peak d.diff.continuous hs.le
  refine ⟨ρ,⟨hrs.trans hρ.1,hρ.2⟩,fun z hz => ?_⟩
  have err (v : ℂ) (hv : ‖v‖ ≤ 2*s) : ‖F v - (truncation d.a N).eval v‖ ≤ B :=
    truncation_err d.series hc ha hN (hv.trans hb)
  have h₁ := (norm_sub_norm_le _ _).trans (err w (by linarith))
  have h₂ := norm_sub_norm_le ((truncation d.a N).eval z) (F z)
  rw [norm_sub_rev] at h₂
  have h₂' := h₂.trans (err z (hz.le.trans hρ.2))
  rw [he] at h₁
  by_contra! h
  have e : ‖(truncation d.a N).eval z‖ ≤ 3 * M F r := by linarith
  have a : ‖(truncation d.a N).eval w‖ ≤ D * (3 * M F r) :=
    (hp z w hz hw.le).trans (mul_le_mul_of_nonneg_left e (by positivity))
  linarith only [a,h₁,hm,grow,d.positive hr,mul_le_mul_of_nonneg_right hD (d.positive hr).le]

theorem min_powers (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, ∃ ρ ≥ r, ∀ z : ℂ, ‖z‖ = ρ → ρ^n < ‖F z‖ := by
  filter_upwards [d.min_circle,d.largeM (2*n),overhead 1 zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with r hρ h ho hr
  obtain ⟨ρ,hb,hg⟩ := hρ
  have h' : ρ ≤ r^2 := by
    apply hb.2.trans
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_mul hr.ne' (by positivity),log_exp,log_pow]
    norm_num
    linarith
  refine ⟨ρ,hb.1,fun z hz => ?_⟩
  have h₁ := pow_le_pow_left₀ (hr.le.trans hb.1) h' n
  rw [← pow_mul] at h₁
  linarith [hg z hz,d.positive hr]
end Data

end Beyond.Growth

end

/- Module LargeValues -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

namespace Data
variable {F : ℂ → ℂ} (d : Data F)
include d

/-- A maximum principle on annuli avoids any factorization of an entire function.
If F omits c outside a disc, all powers of z/r divided by F-c have a common
bound at 2r. The good circle used as outer boundary may depend on that power. -/
theorem hits_large (c : ℂ) (b : ℝ) : ∃ z : ℂ, b < ‖z‖ ∧ F z = c := by
  by_contra! h
  let r := max (b+1) 1
  have hr : 1 ≤ r := le_max_right _ _
  have hr0 := zero_lt_one.trans_le hr
  have hrb : b < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let G := fun z => (F z - c)⁻¹
  have dg (z : ℂ) (hz : r ≤ ‖z‖) : DifferentiableAt ℂ G z :=
    ((d.diff z).sub_const c).inv (sub_ne_zero.mpr (h z (hrb.trans_le hz)))
  obtain ⟨K,hK⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn (f := G)
    (fun z hz => (dg z ((show ‖z‖ = r by simpa using hz).ge)).continuousAt.continuousWithinAt)
  let w : ℂ := ↑(2*r)
  have hw : ‖w‖ = 2*r := Complex.norm_of_nonneg (by positivity)
  have hw' : G w ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (h w (by linarith)))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max K 1 / ‖G w‖) (by norm_num : (1:ℝ)<2)
  obtain ⟨a,ha,hg⟩ := ((eventually_ge_atTop (max (2*r) (‖c‖+1))).and (d.min_powers (n+1))).exists
  obtain ⟨ρ,hρ,hp⟩ := hg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (ha.trans hρ)
  have hρ' : 0 < ρ := by linarith
  let U := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ ρ}
  have hu : IsClosed U := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hub : Bornology.IsBounded U := isBounded_closedBall.subset
    (show U ⊆ closedBall (0:ℂ) ρ from fun z hz => by simpa using hz.2)
  let H := fun z : ℂ => (z/(r:ℂ))^n * G z
  have dh : DifferentiableOn ℂ H U := fun z hz =>
    (((differentiableAt_id.div_const (r:ℂ)).pow n).mul (dg z hz.1)).differentiableWithinAt
  have hb (z : ℂ) (hz : z ∈ frontier U) : ‖H z‖ ≤ max K 1 := by
    have hm : z ∈ U := hu.closure_eq ▸ (show z ∈ closure U from frontier_subset_closure hz)
    have bd : ‖z‖ = r ∨ ‖z‖ = ρ := by
      by_contra! he
      have ht : z ∈ interior U := mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset (inter_mem (continuous_norm.continuousAt.eventually
          (lt_mem_nhds (hm.1.lt_of_ne he.1.symm))) (continuous_norm.continuousAt.eventually
          (gt_mem_nhds (hm.2.lt_of_ne he.2)))) (fun u hu => ⟨hu.1.le,hu.2.le⟩)
      exact hz.2 ht
    unfold H
    rw [norm_mul,norm_pow,norm_div,Complex.norm_of_nonneg hr0.le]
    rcases bd with hi|ho
    · rw [hi,div_self hr0.ne',one_pow,one_mul]
      exact (hK z (by simpa using hi)).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      have e : ρ^n ≤ ‖F z-c‖ := by
        have h₃ := hp z ho
        rw [pow_succ] at h₃
        have hl := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hρ'.le n)
        nlinarith only [h₃,hl,norm_sub_norm_le (F z) c,
          mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ ρ by linarith) (n := n)) (norm_nonneg c)]
      unfold G
      rw [ho,norm_inv,← div_eq_mul_inv]
      exact (div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr (h z (hrb.trans_le hm.1))))).mpr
        ((pow_le_pow_left₀ (by positivity) (div_le_self hρ'.le hr) _).trans e)
  have e := Complex.norm_le_of_forall_mem_frontier_norm_le hub
    (show DiffContOnCl ℂ H U from ⟨dh,by rw [hu.closure_eq];exact dh.continuousOn⟩)
    hb (z := w) (subset_closure ⟨by linarith,hw.le.trans h₁⟩)
  unfold H at e
  rw [norm_mul,norm_pow,norm_div,hw,Complex.norm_of_nonneg hr0.le,mul_div_cancel_right₀ _ hr0.ne'] at e
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hw')).mp hn).not_ge e
end Data

end Beyond.Growth

end

/- Module InfiniteSpectrum -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open ContinuousLinearMap Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}

def fromDecay (h : spectralRadius ℂ A = 0)
    (large : ∀ n : ℕ, ∃ k ≥ n, φ ((A^k) x) ≠ 0)
    (rapid : ∀ k : ℕ, 1 ≤ k → ‖A^k‖ ≤ Real.exp (-((k:ℝ)^3))) : Data (F A x φ) where
  a k := φ ((A^k) x)
  g k z := φ (Ring.inverse (1-z • A) ((A^k) x))
  dg k := by
    have hd : Differentiable ℂ (fun z : ℂ => Ring.inverse (1 - z • A)) := by
      intro z
      have hg : DifferentiableAt ℂ (fun v : ℂ => 1 - v • A) z := by fun_prop
      exact hg.inverse (Transform.unit A h z)
    exact φ.differentiable.comp (hd.clm_apply (differentiable_const _))
  init z := by simp [F]
  step k z := by
    have e := Ring.inverse_mul_cancel _ (Transform.unit A h z)
    rw [mul_sub,mul_one,mul_smul_comm] at e
    have b := congrArg (fun L : Op E => φ (L ((A^k) x))) e
    simp only [sub_apply,smul_apply,mul_apply_eq_comp,map_sub,map_smul,smul_eq_mul,
      one_apply_eq_self] at b
    rw [pow_succ',mul_apply_eq_comp]
    exact sub_eq_iff_eq_add.mp b
  series := expansion A x φ h
  large := large
  decay := by
    refine ⟨‖φ‖ * ‖x‖,by positivity,fun k hk => ?_⟩
    have b := ((A^k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (rapid k hk) (norm_nonneg _))
    refine (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ?_)
    exact le_of_eq (by ring)

def perturbC (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℂ) := A + s • φ.smulRight x

def Eigenvalues (P : Op E) := {w : ℂ | w ≠ 0 ∧ ∃ y : E, y ≠ 0 ∧ P y = w • y}

omit [CompleteSpace E] in
theorem infinitely_many (d : Data (F A x φ)) (h : spectralRadius ℂ A = 0)
    {s : ℂ} (hs : s ≠ 0) : (Eigenvalues (perturbC A x φ s)).Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := (hf.image (fun z : ℂ => ‖z⁻¹‖)).bddAbove
  obtain ⟨z,hz,he⟩ := d.hits_large s⁻¹ (max b 0)
  have hn := norm_pos_iff.mp ((le_max_right b 0).trans_lt hz)
  have hm := (roots A x φ h (inv_ne_zero hn) s).mpr (by rw [inv_inv,he,mul_inv_cancel₀ hs])
  have hx : z⁻¹ ∈ Eigenvalues (perturbC A x φ s) :=
    ⟨inv_ne_zero hn,eigen A x φ h (inv_ne_zero hn) hm⟩
  have hu := hb (Set.mem_image_of_mem (fun z : ℂ => ‖z⁻¹‖) hx)
  simp only [inv_inv] at hu
  exact ((le_max_left b 0).trans_lt hz).not_ge hu

end Beyond.Growth

end

/- Module InverseM -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open Real
open scoped Classical

def R (F : ℂ → ℂ) (s : ℂ) : ℝ :=
  if h : ∃ r, 0 < r ∧ M F r = ‖s‖⁻¹ then h.choose else 0

theorem norm_inv_top : Tendsto (fun s : ℂ => ‖s‖⁻¹) (𝓝[≠] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero

theorem nonzero : ∀ᶠ s : ℂ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin

namespace Data
variable {F : ℂ → ℂ} (d : Data F)
include d

theorem inverse_spec {s : ℂ} (hs : s ≠ 0) :
    0 < R F s ∧ M F (R F s) = ‖s‖⁻¹ := by
  have h := (d.inverse_exists (inv_pos.mpr (norm_pos_iff.mpr hs))).exists
  simp only [R,h,↓reduceDIte]
  exact h.choose_spec

theorem R_top : Tendsto (R F) (𝓝[≠] 0) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [nonzero,norm_inv_top.eventually_ge_atTop (M F b)] with s hs ht
  obtain ⟨hr,he⟩ := d.inverse_spec hs
  exact le_of_not_gt fun h => (d.strict hr h).not_ge (ht.trans he.ge)

theorem little_log :
    Tendsto (fun s : ℂ => log (R F s) / log (‖s‖⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,he⟩ := exists_nat_one_div_lt hε
  filter_upwards [nonzero,d.R_top.eventually (d.largeM (n+1)),d.R_top.eventually_gt_atTop 1,
    norm_inv_top.eventually_gt_atTop 1] with s hs hm hr ht
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (div_pos (log_pos hr) (log_pos ht))]
  have hr' := zero_lt_one.trans hr
  rw [(d.inverse_spec hs).2] at hm
  have hx := Real.log_lt_log (pow_pos hr' (n+1)) hm
  rw [log_pow,Nat.cast_add,Nat.cast_one] at hx
  apply lt_trans _ he
  rw [div_lt_div_iff₀ (log_pos ht) (by positivity),one_mul,mul_comm]
  exact hx
end Data

end Beyond.Growth

end

/- Module Sandwich -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open ContinuousLinearMap Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}

open Real

theorem upper_radius [Nontrivial E] (d : Data (F A x φ)) (h : spectralRadius ℂ A = 0)
    {s : ℂ} (hs : s ≠ 0) : radius (perturbC A x φ s) ≤ (R (F A x φ) s)⁻¹ := by
  obtain ⟨w,hw,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius (perturbC A x φ s)
  rw [radius,← he,ENNReal.coe_toReal]
  change ‖w‖ ≤ _
  obtain ⟨hr,hm⟩ := d.inverse_spec hs
  by_cases hn : w = 0
  · rw [hn,norm_zero];exact (inv_pos.mpr hr).le
  have e := (roots A x φ h hn s).mp hw
  have hF : F A x φ w⁻¹ = s⁻¹ := mul_left_cancel₀ hs (e.trans (mul_inv_cancel₀ hs).symm)
  have hl := le_M d.diff (norm_pos_iff.mpr (inv_ne_zero hn)) le_rfl
  rw [hF,norm_inv,norm_inv,← hm] at hl
  have hrw := norm_pos_iff.mpr hn
  exact le_of_not_gt fun hw' => (d.strict (inv_pos.mpr hrw) ((inv_lt_comm₀ hrw hr).mpr hw')).not_ge hl

theorem sandwich [Nontrivial E] (d : Data (F A x φ)) (h : spectralRadius ℂ A = 0) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0,
      let r := R (F A x φ) s
      let p := radius (perturbC A x φ s)
      0 < p ∧ log r ≤ log p⁻¹ ∧ log p⁻¹ ≤ log r + (u r ^ 3 + log 2) := by
  filter_upwards [nonzero,d.R_top.eventually d.min_circle] with s hs hc
  obtain ⟨ρ,hρ,hb⟩ := hc
  obtain ⟨hr,hm⟩ := d.inverse_spec hs
  have hp := hr.trans_le hρ.1
  obtain ⟨w,hw,_,he⟩ := Transform.circle A x φ h hs hp (fun z hz => by
    rw [norm_inv,← hm];exact hb z hz)
  have hl : ρ⁻¹ ≤ radius (perturbC A x φ s) := he.trans (bound hw)
  have hpos := (inv_pos.mpr hp).trans_le hl
  refine ⟨hpos,log_le_log hr ((le_inv_comm₀ hr hpos).mpr (upper_radius d h hs)),?_⟩
  have b := ((inv_le_comm₀ hpos hp).mpr hl).trans hρ.2
  have e := log_le_log (inv_pos.mpr hpos) b
  rw [log_mul (by norm_num) (by positivity),log_mul hr.ne' (by positivity),log_exp] at e
  exact e.trans_eq (by ring)

end Beyond.Growth

end

/- Module ComplexLimits -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open ContinuousLinearMap Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}

open Real
variable [Nontrivial E] (d : Data (F A x φ)) (h : spectralRadius ℂ A = 0)
include h d

theorem log_equivalent :
    Tendsto (fun s : ℂ => log (radius (perturbC A x φ s))⁻¹ / log (R (F A x φ) s))
      (𝓝[≠] 0) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [sandwich d h,d.R_top.eventually (overhead (ε/2) (by positivity)),
    d.R_top.eventually_gt_atTop 1] with s hb ho hr
  obtain ⟨_,hl,hu⟩ := hb
  have hp := log_pos hr
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((one_le_div hp).mpr hl)),sub_lt_iff_lt_add,
    div_lt_iff₀ hp]
  linarith only [hu,ho,mul_pos hε hp]

theorem radius_zero :
    Tendsto (fun s : ℂ => radius (perturbC A x φ s)) (𝓝[≠] 0) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) _
    (tendsto_inv_atTop_zero.comp d.R_top)
  exact nonzero.mono fun _ hs => upper_radius d h hs

theorem radius_slow {α : ℝ} (ha : 0 < α) :
    Tendsto (fun s : ℂ => radius (perturbC A x φ s) / ‖s‖^α) (𝓝[≠] 0) atTop := by
  have small := (log_equivalent d h).mul d.little_log
  rw [one_mul] at small
  have ht := (tendsto_log_atTop.comp norm_inv_top).atTop_mul_const
    (by positivity : 0 < α/2)
  apply tendsto_atTop_mono' _ _ (Real.tendsto_exp_atTop.comp ht)
  filter_upwards [small.eventually_lt_const (show 0 < α/2 by positivity),sandwich d h,
    d.R_top.eventually_gt_atTop 1,norm_inv_top.eventually_gt_atTop 1,nonzero]
    with s hb hs hr ht' hn
  have hp := hs.1
  have hr' := (log_pos hr).ne'
  rw [div_mul_div_cancel₀ hr',div_lt_iff₀ (log_pos ht')] at hb
  simp only [Function.comp_apply]
  rw [← Real.le_log_iff_exp_le (div_pos hp (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) α)),
    log_div hp.ne' (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) α).ne',
    log_rpow (norm_pos_iff.mpr hn),log_inv]
  rw [log_inv,log_inv] at hb
  linarith only [hb]


end Beyond.Growth

end

/- Module AllDirections -/
open Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace Beyond.Growth
set_option maxHeartbeats 600000
open Metric

open Real Transform
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- All limits use the punctured complex neighbourhood, with unrestricted phase. -/
def Response (A : Op E) (B : E →L[ℂ] Y →L[ℂ] ℂ) : Prop :=
  ∀ x, x ≠ 0 → ∀ y, y ≠ 0 →
    let f := F A x (B.flip y)
    let P := perturbC A x (B.flip y)
    (∀ s : ℂ, s ≠ 0 → (Eigenvalues (P s)).Infinite ∧
      0 < R f s ∧ M f (R f s) = ‖s‖⁻¹) ∧
    Tendsto (fun s => log ((radius (P s))⁻¹) / log (R f s)) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun s => log (R f s) / log (‖s‖⁻¹)) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun s => radius (P s)) (𝓝[≠] 0) (𝓝 0) ∧
    ∀ α : ℝ, 0 < α → Tendsto (fun s => radius (P s) / ‖s‖^α) (𝓝[≠] 0) atTop

theorem all_directions [Nontrivial E] [CompleteSpace E] {A : Op E}
    {B : E →L[ℂ] Y →L[ℂ] ℂ} (h : spectralRadius ℂ A = 0) (ht : Tests A B)
    (rapid : ∀ k : ℕ, 1 ≤ k → ‖A^k‖ ≤ exp (-((k:ℝ)^3))) : Response A B := by
  intro x hx y hy
  let d := fromDecay (x := x) (φ := B.flip y) h (ht.moments x hx y hy) rapid
  exact ⟨fun _ hs => ⟨infinitely_many d h hs,d.inverse_spec hs⟩,log_equivalent d h,
    d.little_log,radius_zero d h,fun _ ha => radius_slow d h ha⟩

theorem invisible [CompleteSpace E] {A : Op E} (h : spectralRadius ℂ A = 0)
    (x : E) (φ : E →L[ℂ] ℂ) (hz : ∀ k : ℕ, φ ((A^k) x) = 0) (s : ℂ)
    {w : ℂ} (hw : w ≠ 0) : w ∉ spectrum ℂ (perturbC A x φ s) := by
  intro hm
  have ht := expansion A x φ h w⁻¹
  simp only [hz,mul_zero] at ht
  have e := (roots A x φ h hw s).mp hm
  rw [ht.unique hasSum_zero,mul_zero] at e
  exact zero_ne_one e

end Beyond.Growth

end

/- Module FalseDual -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

/-- Without the integral restriction a nontrivial closed invariant subspace gives
a whole rank-one line with no nonzero spectral values. -/
theorem singular_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : Op E} (h : spectralRadius ℂ A = 0) (hi : ¬ Limit.NoInvariant A) :
    ∃ x : E, x ≠ 0 ∧ ∃ φ : E →L[ℂ] ℂ, φ ≠ 0 ∧
      (∀ k : ℕ, φ ((A^k) x) = 0) ∧
      ∀ s w : ℂ, w ≠ 0 → w ∉ spectrum ℂ (Growth.perturbC A x φ s) := by
  have hs := mt (Limit.noInvariant_of_separates A) hi
  push Not at hs
  obtain ⟨x,φ,hx,hφ,hd⟩ := hs
  have hz (k : ℕ) : φ ((A^k) x) = 0 := by
    by_contra hn
    have ht := hd (monomial k (φ ((A^k) x))⁻¹)
    rw [aeval_monomial,← Algebra.smul_def,smul_apply,map_smul,smul_eq_mul,inv_mul_cancel₀ hn] at ht
    exact not_lt.mpr ht zero_lt_one
  exact ⟨x,hx,φ,hφ,hz,fun s _ hw => Growth.invisible h x φ hz s hw⟩
end Beyond

end

/- Module AssociateBound -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Associate
open Band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Symmetric E)

def isTest (g : Lo) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x, Integrable (fun t => D.j x t * g t) μ ∧
    (∫ t, ‖D.j x t * g t‖ ∂μ) ≤ C * ‖x‖

def matchesBounded (g : Lo) (φ : E →L[ℂ] ℂ) : Prop :=
  ∀ v : Hi, φ (D.i v) = ∫ t, v t * g t ∂μ

theorem cut_test {g : Lo} {φ : E →L[ℂ] ℂ} (h : matchesBounded D g φ)
    (x : E) (n : ℕ) :
    ∫⁻ t, (level (D.j x) n).indicator (fun u => ‖D.j x u * g u‖ₑ) t ∂μ ≤
      ENNReal.ofReal (‖φ‖ * ‖x‖) := by
  let f := D.j x
  let S := level f n
  let v := S.indicator (fun u => (↑‖f u * g u‖ : ℂ) / g u)
  have hm : Measurable v := (Measurable.div
    (Complex.measurable_ofReal.comp ((Lp.stronglyMeasurable f).measurable.mul
      (Lp.stronglyMeasurable g).measurable).norm)
        (Lp.stronglyMeasurable g).measurable).indicator (meas f n)
  have hv (u : ℝ) : ‖v u‖ ≤ ‖f u‖ ∧ ‖v u‖ ≤ n := by
    by_cases hu : u ∈ S
    · have hu' : ‖f u‖ ≤ n := hu
      suffices hl : ‖v u‖ ≤ ‖f u‖ from ⟨hl,hl.trans hu'⟩
      by_cases hg : g u = 0
      · simp [v,hu,hg]
      · rw [show v u = _ from Set.indicator_of_mem hu _,norm_div,
          Complex.norm_of_nonneg (norm_nonneg _),norm_mul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hg)]
    · simp [v,hu]
  have hi : MemLp v ∞ μ := MemLp.of_bound hm.aestronglyMeasurable (n:ℝ)
    (Eventually.of_forall fun u => (hv u).2)
  let w := hi.toLp v
  have hw : (w : ℝ → ℂ) =ᵐ[μ] v := hi.coeFn_toLp
  have hb : ‖D.i w‖ ≤ ‖x‖ := by
    apply D.solid
    filter_upwards [(D.represent w).trans hw] with u he
    rw [he]
    exact (hv u).1
  let p := fun u => v u * g u
  have hp : Integrable p μ := ((Lp.memLp g).integrable le_rfl).bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun u => (hv u).2)
  have eq (u : ℝ) : p u = ↑(S.indicator (fun y => ‖f y * g y‖) u) := by
    by_cases hu : u ∈ S
    · by_cases hg : g u = 0
      · simp [p,v,hu,hg]
      · simp [p,v,hu,div_mul_cancel₀ _ hg]
    · simp [p,v,hu]
  have pos (u : ℝ) : 0 ≤ S.indicator (fun y => ‖f y * g y‖) u := by
    by_cases hu : u ∈ S <;> simp [hu]
    positivity
  have realp (u : ℝ) : p u = (↑‖p u‖:ℂ) := by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq,Complex.norm_of_nonneg (pos u)]
  have he : φ (D.i w) = ↑(∫ u, ‖p u‖ ∂μ) := by
    rw [h,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hw] with u hu
    rw [hu]
    exact realp u
  have hu : (∫ u, ‖p u‖ ∂μ) ≤ ‖φ‖ * ‖x‖ := by
    have hx := (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    rwa [he,Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hx
  have hz := ENNReal.ofReal_le_ofReal hu
  rw [integral_norm_eq_lintegral_enorm hp.aestronglyMeasurable,
    ENNReal.ofReal_toReal hp.hasFiniteIntegral.ne] at hz
  refine le_trans (lintegral_mono fun u => ?_) hz
  change S.indicator (fun t => ‖f t * g t‖ₑ) u ≤ ‖p u‖ₑ
  rw [eq]
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,← ofReal_norm,← ofReal_norm (↑‖f u * g u‖:ℂ),Complex.norm_of_nonneg (norm_nonneg _)]
  · simp [hu]

end Associate
end Beyond

end

/- Module AssociateDual -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Associate
open Band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Symmetric E)

theorem dual_bound {g : Lo} {φ : E →L[ℂ] ℂ} (h : matchesBounded D g φ) :
    isTest D g ‖φ‖ := by
  refine ⟨norm_nonneg _,fun x => ?_⟩
  let v := fun u => D.j x u * g u
  have hv : Measurable v := (Lp.stronglyMeasurable _).measurable.mul (Lp.stronglyMeasurable _).measurable
  let p := fun n : ℕ => (level (D.j x) n).indicator (fun t => ‖v t‖ₑ)
  have hm : Monotone p := by
    intro m n hmn u
    by_cases hu : u ∈ level (D.j x) m
    · have hu' : u ∈ level (D.j x) n := le_trans (show ‖D.j x u‖ ≤ (m:ℝ) from hu) (Nat.cast_le.mpr hmn)
      simp [p,hu,hu']
    · simp [p,hu]
  have b : (∫⁻ t, ‖v t‖ₑ ∂μ) ≤ ENNReal.ofReal (‖φ‖ * ‖x‖) := by
    apply le_trans _ ((lintegral_iSup (fun n => hv.enorm.indicator (meas (D.j x) n)) hm).le.trans
      (iSup_le (cut_test D h x)))
    apply lintegral_mono
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt ‖D.j x t‖
    exact le_iSup_of_le n (by simp [show t ∈ level (D.j x) n from hn.le])
  refine ⟨⟨hv.aestronglyMeasurable,b.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [integral_norm_eq_lintegral_enorm hv.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) b

theorem restrict {g : Lo} {φ : E →L[ℂ] ℂ} (h : D.scale.Represents φ g) :
    matchesBounded D g φ := by
  intro w
  rw [(h _).2]
  exact integral_congr_ae ((D.represent w).mul EventuallyEq.rfl)

theorem exists_form {g : Lo} {C : ℝ} (hg : isTest D g C) :
    ∃ φ, D.scale.Represents φ g ∧ ‖φ‖ ≤ C := by
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∫ t, D.j x t * g t ∂μ
      map_add' := by
        intro x y
        rw [map_add,← integral_add (hg.2 x).1 (hg.2 y).1]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (D.j x) (D.j y)] with t ht
        simp only [ht,Pi.add_apply,add_mul]
      map_smul' := by
        intro c x
        rw [map_smul,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c (D.j x)] with t ht
        simp only [ht,Pi.smul_apply,smul_eq_mul,mul_assoc] }
  have hb (x : E) : ‖L x‖ ≤ C * ‖x‖ := (norm_integral_le_integral_norm _).trans (hg.2 x).2
  exact ⟨L.mkContinuous C hb,fun x => ⟨(hg.2 x).1,rfl⟩,opNorm_le_bound _ hg.1 hb⟩

end Associate
end Beyond

end

/- Module AssociateSpace -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Associate
open Band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Symmetric E)

/-- The graph norm keeps the function and its integral functional together.
Its second component has exactly the associate norm. -/
def graph : Submodule ℂ (Lo × (E →L[ℂ] ℂ)) where
  carrier := {p | D.scale.Represents p.2 p.1}
  zero_mem' := by
    intro x
    have h : (fun t => D.scale.j x t * (0:Lo) t) =ᵐ[μ] (fun _ => (0:ℂ)) := by
      filter_upwards [Lp.coeFn_zero ℂ 1 μ] with t ht
      rw [ht,Pi.zero_apply,mul_zero]
    exact ⟨(integrable_zero _ _ _).congr h.symm,by rw [Prod.fst_zero,integral_congr_ae h];simp⟩
  add_mem' := by
    intro p q hp hq x
    have ep : D.scale.Represents p.2 p.1 := hp
    have eq : D.scale.Represents q.2 q.1 := hq
    have h : (fun t => D.scale.j x t * (p.1+q.1) t) =ᵐ[μ]
        (fun t => D.scale.j x t * p.1 t + D.scale.j x t * q.1 t) := by
      filter_upwards [Lp.coeFn_add p.1 q.1] with t ht
      rw [ht,Pi.add_apply,mul_add]
    refine ⟨((ep x).1.add (eq x).1).congr h.symm,?_⟩
    rw [Prod.fst_add,integral_congr_ae h,integral_add (ep x).1 (eq x).1,← (ep x).2,← (eq x).2]
    rfl
  smul_mem' := by
    intro c p hp x
    have ep : D.scale.Represents p.2 p.1 := hp
    have h : (fun t => D.scale.j x t * (c • p.1) t) =ᵐ[μ]
        (fun t => c * (D.scale.j x t * p.1 t)) := by
      filter_upwards [Lp.coeFn_smul c p.1] with t ht
      rw [ht,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    refine ⟨((ep x).1.const_mul c).congr h.symm,?_⟩
    change (c • p.2) x = ∫ t, D.scale.j x t * (c • p.1) t ∂μ
    rw [integral_congr_ae h,integral_const_mul,← (ep x).2]
    rfl

def Space := ↥(graph D)
instance : NormedAddCommGroup (Space D) := by unfold Space;infer_instance
instance : NormedSpace ℂ (Space D) := by unfold Space;infer_instance
def point (x : Space D) : graph D := x

def j : Space D →L[ℂ] Lo := (fst ℂ _ _).comp (graph D).subtypeL
def test : Space D →L[ℂ] E →L[ℂ] ℂ := (snd ℂ _ _).comp (graph D).subtypeL
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000
def pairing : E →L[ℂ] Space D →L[ℂ] ℂ := (test D).flip

theorem rep (y : Space D) : D.scale.Represents ((pairing D).flip y) (j D y) := (point D y).property

theorem unique {g : Lo} {φ ψ : E →L[ℂ] ℂ}
    (h : D.scale.Represents φ g) (k : D.scale.Represents ψ g) : φ = ψ := by
  ext x
  exact (h x).2.trans (k x).2.symm

theorem inj : Function.Injective (j D) := by
  intro x y e
  change point D x = point D y
  apply Subtype.ext
  apply Prod.ext e
  have b := rep D y
  rw [← e] at b
  exact unique D (rep D x) b

theorem associate_norm (y : Space D) (C : ℝ) :
    isTest D (j D y) C ↔ ‖test D y‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨φ,hφ,b⟩ := exists_form D h
    rw [show test D y = φ from unique D (rep D y) hφ]
    exact b
  · intro h
    have hf := dual_bound D (restrict D (rep D y))
    exact ⟨hf.1.trans h,fun x => ⟨(hf.2 x).1,
      (hf.2 x).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))⟩⟩

theorem associate_iff (g : Lo) : (∃ C, isTest D g C) ↔ g ∈ Set.range (j D) := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨φ,hφ,_⟩ := exists_form D h
    exact ⟨(⟨(g,φ),hφ⟩ : graph D),rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(associate_norm D y _).mpr le_rfl⟩

end Associate
end Beyond

end

/- Module AssociateAdjoint -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Associate
open Band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Symmetric E)

theorem dual_action {A C : Op Lo} {B : Op Hi} {T : Op E} (ht : D.scale.Acts A T)
    (ha : Good A) (hab : Link A B)
    (hp : ∀ u g, PositiveWeakLimit.B (B u) g = PositiveWeakLimit.B u (C g)) :
    ∃ V : Op (Space D), (∀ y, j D (V y) = C (j D y)) ∧
      (∀ x y, pairing D (T x) y = pairing D x (V y)) ∧
      Continuous (WeakEndpoint.weakAction (pairing D) T) := by
  let L := (C.comp (j D)).prod (((compL ℂ E E ℂ).flip T).comp (test D))
  have hm (y : Space D) : L y ∈ graph D := by
    change D.scale.Represents ((test D y).comp T) (C (j D y))
    have hr : D.scale.Represents (test D y) (j D y) := rep D y
    have bh : matchesBounded D (C (j D y)) ((test D y).comp T) := by
      intro w
      rw [comp_apply,(hr _).2,ht]
      have ew := hab _ _ (D.represent w)
      have b := hp w (j D y)
      simp only [PositiveWeakLimit.B,WeakEndpoint.integralPairing_apply] at b
      refine Eq.trans ?_ b
      exact integral_congr_ae (ew.mul EventuallyEq.rfl)
    intro x
    have hi := ((dual_bound D bh).2 x).1
    refine ⟨hi,?_⟩
    rw [comp_apply,(hr _).2,ht]
    exact extend_pair (D.scale.finite_pair hr x) ha hab (fun w => hp w _) hi
  let V : Op (Space D) := L.codRestrict (graph D) hm
  have e (x : E) (y : Space D) : pairing D (T x) y = pairing D x (V y) := rfl
  exact ⟨V,fun y => rfl,e,WeakEndpoint.continuous_of_preadjoint (pairing D) T V e⟩

end Associate
end Beyond

end

/- Module AssociateMain -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Associate
open Band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Symmetric E)

open Reverse
/-- Theorem 1.1 in the decomposition formulation. The only input is the
function space itself. Its full integral testing space is constructed above. -/
theorem simultaneous [Nontrivial E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    ∃ T S : Op E, ∃ V U : Op (Space D),
      D.Result common.lo T (pairing D) ∧ D.Result mirror.lo S (pairing D) ∧
      (∀ y, j D (V y) = mirror.lo (j D y)) ∧ (∀ y, j D (U y) = common.lo (j D y)) ∧
      (∀ x y, pairing D (T x) y = pairing D x (V y)) ∧
      (∀ x y, pairing D (S x) y = pairing D x (U y)) := by
  obtain ⟨T,S,⟨ht,bt,rt,pt,ct,tt⟩,⟨hs,bs,rs,ps,cs,ts⟩⟩ := D.scale.both (F := Space D)
  obtain ⟨V,hv,et,wt⟩ := dual_action D ht
    ⟨common.nlo.trans (by norm_num),common.hi,common.link,common.nhi.trans (by norm_num)⟩
      common.link (paired common mirror)
  have flip (z : Hi) (g : Lo) :
      PositiveWeakLimit.B (mirror.hi z) g = PositiveWeakLimit.B z (common.lo g) := by
    have hh := paired_other common mirror g z
    simp only [PositiveWeakLimit.B,WeakEndpoint.integralPairing_apply] at hh ⊢
    simpa only [mul_comm] using hh.symm
  obtain ⟨U,hu,es,ws⟩ := dual_action D hs
    ⟨mirror.nlo.trans (by norm_num),mirror.hi,mirror.link,mirror.nhi.trans (by norm_num)⟩
      mirror.link flip
  let model := D.scale.integral_model (pairing D) (j D) (inj D) (rep D)
  have t := tt _ model
  have s := ts _ model
  obtain ⟨nt,it⟩ := D.order_criterion T ct
  obtain ⟨ns,is'⟩ := D.order_criterion S cs
  exact ⟨T,S,V,U,⟨ht,bt,rt,pt,nt,it,wt,t,t.tail⟩,⟨hs,bs,rs,ps,ns,is',ws,s,s.tail⟩,hv,hu,et,es⟩

end Associate
end Beyond

end

/- Module RealSpace -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open PositiveRealLimit Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (D : Symmetric E)

def pr {p : ℝ≥0∞} [Fact (1 ≤ p)] : PositiveLebesgueTower.Space p →L[ℝ] PositiveLebesgueTower.Space p := embed.comp realPart

theorem re_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : PositiveLebesgueTower.Space p) :
    ∀ᵐ t ∂μ, pr x t = ↑(x t).re := by
  filter_upwards [embed_ae (realPart x),realPart_ae x] with t ht hu
  exact ht.trans (congrArg Complex.ofReal hu)

theorem re_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : PositiveLebesgueTower.Space p) : ‖pr x‖ ≤ ‖x‖ := by
  have hb : ‖pr (p := p)‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) norm_embed_le).trans norm_realPart_le)
  exact (pr.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hb)

def fixed (k : E →L[ℂ] Lo) : Submodule ℝ E :=
  ((pr.comp (k.restrictScalars ℝ)) - k.restrictScalars ℝ).ker

theorem fixed_iff (k : E →L[ℂ] Lo) (x : E) : x ∈ fixed k ↔ ∀ᵐ t ∂μ, (k x t).im = 0 := by
  change pr (k x) - k x = 0 ↔ _
  rw [sub_eq_zero]
  refine ⟨fun e => ?_,embed_realPart_of_real⟩
  filter_upwards [re_ae (k x)] with t ht
  rw [e] at ht
  exact congrArg Complex.im ht

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem project (x : E) : ∃ y, D.j y = pr (D.j x) ∧ ‖y‖ ≤ ‖x‖ := by
  have h : Major (pr (D.j x)) (D.j x) 1 := by
    intro t ht a b hab
    refine ⟨pr a,pr b,?_,?_⟩
    · filter_upwards [re_ae (D.j x),re_ae a,re_ae b,hab] with u hx ha hb he
      rw [hx,ha,hb,he,Complex.add_re,Complex.ofReal_add]
    · rw [one_mul]
      exact add_le_add (re_le _) (mul_le_mul_of_nonneg_left (re_le _) ht)
  simpa using D.full x _ 1 zero_le_one h

def realP : E →L[ℝ] E :=
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => (project D x).choose
      map_add' := fun x y => D.inj (by
        rw [(project D _).choose_spec.1,map_add,map_add,map_add,
          (project D x).choose_spec.1,(project D y).choose_spec.1])
      map_smul' := fun a x => D.inj (by
        rw [(project D _).choose_spec.1,RingHom.id_apply,D.j.map_smul_of_tower,
          D.j.map_smul_of_tower,map_smul,(project D x).choose_spec.1]) }
  L.mkContinuous 1 fun x => (project D x).choose_spec.2.trans_eq (one_mul _).symm

theorem realP_ae (x : E) : ∀ᵐ t ∂μ, D.j (realP D x) t = ↑(D.j x t).re := by
  rw [show D.j (realP D x) = pr (D.j x) from (project D x).choose_spec.1]
  exact re_ae _

end Realization
end Beyond

end

/- Module RealProjection -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open PositiveRealLimit Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (D : Symmetric E)

def form : Form (fixed D.j) E where
  inc := (fixed D.j).subtypeL
  takeRe := (realP D).codRestrict (fixed D.j) (fun x => by
    apply (fixed_iff _ _).mpr
    filter_upwards [realP_ae D x] with t ht
    rw [ht,Complex.ofReal_im])
  left := by
    intro z x
    apply Subtype.ext
    change realP D (z • x.val) = z.re • x.val
    apply D.inj
    apply Lp.ext
    rw [D.j.map_smul_of_tower]
    have he := realP_ae D (z • x.val)
    rw [map_smul D.j] at he
    filter_upwards [he,Lp.coeFn_smul z (D.j x.val),Lp.coeFn_smul z.re (D.j x.val),
      (fixed_iff _ _).mp x.property] with t ht ha hb hr
    rw [ht,ha,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re,hr]
  inc_bound := opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul];exact le_rfl)
  re_bound := opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul];exact (project D x).choose_spec.2)

theorem decompose (x : E) : ∃ a b : fixed D.j, x = a.val + Complex.I • b.val := by
  refine ⟨(form D).takeRe x,(form D).takeRe (-Complex.I • x),?_⟩
  change x = realP D x + Complex.I • realP D (-Complex.I • x)
  apply D.inj
  rw [map_add,map_smul]
  apply Lp.ext
  have ei := realP_ae D (-Complex.I • x)
  rw [map_smul D.j] at ei
  filter_upwards [Lp.coeFn_add (D.j (realP D x)) (Complex.I • D.j (realP D (-Complex.I • x))),
    Lp.coeFn_smul Complex.I (D.j (realP D (-Complex.I • x))),Lp.coeFn_smul (-Complex.I) (D.j x),
    realP_ae D x,ei] with t ht ha hb hr hi
  rw [ht,Pi.add_apply,ha,Pi.smul_apply,hr,hi,hb,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

instance real_nontrivial [Nontrivial E] : Nontrivial (fixed D.j) := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  obtain ⟨a,b,e⟩ := decompose D x
  by_contra! h
  rw [Subsingleton.elim a 0,Subsingleton.elim b 0] at e
  simp [hx] at e

end Realization
end Beyond

end

/- Module Preserve -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open PositiveRealLimit Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (D : Symmetric E)

def Positive (L : Op Lo) : Prop := ∀ f : Lo, (∀ᵐ t ∂μ, 0 ≤ f t) → ∀ᵐ t ∂μ, 0 ≤ L f t

theorem preserves {L : Op Lo} (p : Positive L) {f : Lo} (hf : ∀ᵐ t ∂μ, (f t).im = 0) :
    ∀ᵐ t ∂μ, (L f t).im = 0 := by
  let a := realPart f
  let g := embed |a|
  have hg : ∀ᵐ t ∂μ, g t = (↑|(f t).re| : ℂ) := by
    filter_upwards [embed_ae |a|,Lp.coeFn_abs a,realPart_ae f] with t ht hu he
    change g t = ↑(|a| t) at ht
    rw [ht,hu,show a t = (f t).re from he]
  have h₁ := p g (by
    filter_upwards [hg] with t ht
    rw [ht,Complex.nonneg_iff];exact ⟨abs_nonneg _,rfl⟩)
  have h₂ := p (f + g) (by
    filter_upwards [Lp.coeFn_add f g,hg,hf] with t ht hu he
    rw [ht,Pi.add_apply,hu,Complex.nonneg_iff]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,he,zero_add]
    exact ⟨by linarith [neg_le_abs (f t).re],trivial⟩)
  rw [map_add] at h₂
  filter_upwards [h₁,h₂,Lp.coeFn_add (L f) (L g)] with t ht hu he
  rw [he,Pi.add_apply,Complex.nonneg_iff,Complex.add_im,← (Complex.nonneg_iff.mp ht).2,add_zero] at hu
  exact hu.2.symm

def realOp {k : E →L[ℂ] Lo} {T : Op E} {L : Op Lo} (p : Positive L)
    (h : ∀ x, k (T x) = L (k x)) : fixed k →L[ℝ] fixed k :=
  ((T.restrictScalars ℝ).comp (fixed k).subtypeL).codRestrict (fixed k) (fun x => by
    apply (fixed_iff _ _).mpr
    change ∀ᵐ t ∂μ, (k (T x.val) t).im = 0
    rw [h]
    exact preserves p ((fixed_iff k x.val).mp x.property))

theorem intertwines {T : Op E} {L : Op Lo} (p : Positive L) (h : D.scale.Acts L T)
    (x : fixed D.j) :
    (form D).inc (realOp (k := D.j) (T := T) p h x) = T ((form D).inc x) := rfl

end Realization
end Beyond

end

/- Module RealTails -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem realSeparable [Nontrivial E] (R : E →L[ℝ] E) (h : Limit.NoInvariant R) :
    SeparableSpace E := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hd := Limit.dense_orbit_of_noInvariant R h x hx
  let L := Submodule.span ℝ (Set.range (fun n : ℕ => (R^n) x))
  have hL : Set.range (Limit.orbitMap R x) ⊆ (L : Set E) := by
    rintro _ ⟨q,rfl⟩
    change aeval R q x ∈ L
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add,add_apply]; exact L.add_mem hq hr
    | monomial i c =>
      rw [aeval_monomial,← Algebra.smul_def,smul_apply]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hs : IsSeparable (L : Set E) := (Set.countable_range _).isSeparable.span
  have hd' : Dense (Set.range (Limit.orbitMap R x)) := hd
  exact hd'.isSeparable_iff.mp (hs.mono hL)

def RealTails (R : E →L[ℝ] E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ m : ℕ, DenseRange (Limit.orbitMap R ((R^m) x))

theorem RealTails.noInvariant {R : E →L[ℝ] E} (h : RealTails R) : Limit.NoInvariant R := by
  intro M hc hm
  by_cases H : M = ⊥
  · exact Or.inl H
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot H
  have hd : DenseRange (Limit.orbitMap R x) := by simpa using h x hne 0
  have hsub : Set.range (Limit.orbitMap R x) ⊆ (M : Set E) := by
    rintro _ ⟨q,rfl⟩
    change aeval R q x ∈ M
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add,add_apply]; exact M.add_mem hq hr
    | monomial i c =>
      rw [aeval_monomial,← Algebra.smul_def,smul_apply]
      apply M.smul_mem
      induction i with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hm _ ih
  exact top_unique fun y _ => closure_minimal hsub hc (hd y)


end Realization
end Beyond

end

/- Module RealCriterion -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open PositiveRealLimit Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (D : Symmetric E)

open TopologicalSpace
theorem real_dense {T : Op E} {V : fixed D.j →L[ℝ] fixed D.j}
    (hv : ∀ x, (form D).inc (V x) = T ((form D).inc x)) (hn : NormTails T) :
    RealTails V := by
  intro x hx n
  have hs : Function.Surjective (form D).takeRe := fun y => ⟨(form D).inc y,(form D).retract y⟩
  have h := hn _ ((form D).ne hx) n
  apply (hs.denseRange.comp h (form D).takeRe.continuous).mono
  rintro _ ⟨q,rfl⟩
  obtain ⟨p,hp⟩ := (form D).shadow hv q ((V^n) x)
  rw [(form D).powers hv] at hp
  exact ⟨p,hp⟩

theorem one_vector :
    ∃ x : fixed D.j, x ≠ 0 ∧ x.val ∈ Set.range D.i := by
  let w := Symmetric.arc 1
  have hw : D.i w ∈ fixed D.j := by
    apply (fixed_iff _ _).mpr
    filter_upwards [D.arc_ae 1] with t ht
    change D.j (D.i w) t = _ at ht
    rw [ht]
    by_cases e : t ∈ Set.Ioo (0:ℝ) 1 <;> simp [e]
  have hne : μ (Set.Ioo (0:ℝ) 1) ≠ 0 := by
    intro h
    have e := Symmetric.size_arc le_rfl le_rfl zero_lt_one
    simp [Measure.real,h] at e
  refine ⟨⟨D.i w,hw⟩,?_,w,rfl⟩
  intro hx
  have e : D.i w = 0 := congrArg Subtype.val hx
  have a := D.represent w
  rw [e,map_zero] at a
  have h0 : w = 0 := Lp.ext (a.symm.trans ((Lp.coeFn_zero ℂ 1 μ).trans (Lp.coeFn_zero ℂ ∞ μ).symm))
  have h1 : ‖w‖ = 1 := by
    unfold w Symmetric.arc FiniteLpFunctional.ind
    rw [norm_indicatorConstLp_top hne,norm_one]
  simp [h0] at h1

theorem real_order [Nontrivial E] {T : Op E} {L : Op Lo} {H : Op Hi} (h : D.scale.Acts L T)
    (hl : Link L H) {V : fixed D.j →L[ℝ] fixed D.j}
    (hv : ∀ x, (form D).inc (V x) = T ((form D).inc x)) (hn : Limit.NoInvariant V) :
    D.OrderContinuous := by
  let := real_nontrivial D
  let := realSeparable _ hn
  let f := fun p : fixed D.j × fixed D.j => p.1.val + Complex.I • p.2.val
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a,b,e⟩ := decompose D x
    exact ⟨(a,b),e.symm⟩
  let := hf.denseRange.separableSpace (by unfold f;fun_prop)
  apply D.order_of_dense (D.bounded_of_small D.small_of_separable)
  let M := D.i.toLinearMap.range
  have hi : Set.MapsTo T (M : Set E) (M : Set E) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨H u,(D.scale.on_bounded h hl u).symm⟩
  let N := M.topologicalClosure
  have hm : Set.MapsTo T (N : Set E) (N : Set E) := hi.closure T.continuous
  let U := (N.restrictScalars ℝ).comap (form D).inc.toLinearMap
  have hu : IsClosed (U : Set (fixed D.j)) :=
    M.isClosed_topologicalClosure.preimage (form D).inc.continuous
  have stable (x : fixed D.j) (hx : x ∈ U) : V x ∈ U := by
    change (form D).inc (V x) ∈ N
    rw [hv]
    exact hm hx
  obtain ⟨x,hx,hb⟩ := one_vector D
  have hne : U ≠ ⊥ := by
    intro e
    have hx' : x ∈ U := M.le_topologicalClosure hb
    exact hx (by simpa [e] using hx')
  have htop := (hn U hu stable).resolve_left hne
  have all (a : fixed D.j) : a.val ∈ N := show a ∈ U by rw [htop];trivial
  intro z
  obtain ⟨a,b,e⟩ := decompose D z
  rw [e]
  exact N.add_mem (all a) (N.smul_mem _ (all b))

end Realization
end Beyond

end

/- Module RealDual -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open PositiveRealLimit Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (D : Symmetric E)

instance : NormedSpace ℝ (Associate.Space D) := NormedSpace.restrictScalars ℝ ℂ _
instance : IsScalarTower ℝ ℂ (Associate.Space D) := IsScalarTower.restrictScalars ℝ ℂ _

def pairR : fixed D.j →L[ℝ] fixed (j D) →L[ℝ] ℝ :=
  (compL ℝ _ _ _ Complex.reCLM).comp
    (((pairing D).bilinearRestrictScalars ℝ).bilinearComp
      (fixed D.j).subtypeL (fixed (j D)).subtypeL)

theorem projection_pair (x : E) (y : fixed (j D)) :
    pairR D ((form D).takeRe x) y = (pairing D x y.val).re := by
  change ((test D y.val) (realP D x)).re = ((test D y.val) x).re
  have hp : D.scale.Represents (test D y.val) (j D y.val) := rep D _
  rw [(hp _).2,(hp x).2]
  refine (integral_re (hp (realP D x)).1).symm.trans (Eq.trans ?_ (integral_re (hp x).1))
  apply integral_congr_ae
  filter_upwards [realP_ae D x,(fixed_iff _ _).mp y.property] with t ht hu
  change (D.j (realP D x) t * j D y.val t).re = (D.j x t * j D y.val t).re
  simp [ht,Complex.mul_re,hu]

theorem weak_tail {T : Op E} {V : fixed D.j →L[ℝ] fixed D.j}
    (hv : ∀ x, (form D).inc (V x) = T ((form D).inc x)) (h : Tests T (pairing D))
    (x : fixed D.j) (hx : x ≠ 0) (m : ℕ) :
    Dense (Set.range (WeakEndpoint.weakOrbit (pairR D) V ((V^m) x))) := by
  apply WeakEndpoint.dense_orbit_of_separates
  intro y hy
  have hy' : y.val ≠ 0 := fun e => hy (Subtype.ext e)
  have hn : (T^m) ((form D).inc x) ≠ 0 := by
    induction m with
    | zero => simpa using (form D).ne hx
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact square_ne_zero (φ := (pairing D).flip y.val) (h _ ih _ hy')
  obtain ⟨q,hq⟩ := h _ hn _ hy'
  obtain ⟨p,hp⟩ := (form D).shadow hv (X^2*q) ((V^m) x)
  refine ⟨p,?_⟩
  change 0 < pairR D (aeval V p ((V^m) x)) y
  rw [hp,projection_pair,(form D).powers hv]
  exact hq

end Realization
end Beyond

end

/- Module RealMain -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Realization
open PositiveRealLimit Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (D : Symmetric E)

open Reverse

def Result (L K : Op Lo) (V : fixed D.j →L[ℝ] fixed D.j)
    (W : fixed (j D) →L[ℝ] fixed (j D)) : Prop :=
  (∀ x, D.j (V x).val = L (D.j x.val)) ∧
  (∀ y, j D (W y).val = K (j D y.val)) ∧
  ‖V‖ ≤ 1 ∧ spectralRadius ℝ V = 0 ∧
  (∀ x : fixed D.j, (∀ᵐ u ∂μ, 0 ≤ D.j x.val u) → ∀ᵐ u ∂μ, 0 ≤ D.j (V x).val u) ∧
  (∀ x y, pairR D (V x) y = pairR D x (W y)) ∧
  Continuous (WeakEndpoint.weakAction (pairR D) V) ∧
  (∀ x : fixed D.j, x ≠ 0 → ∀ m : ℕ,
    Dense (Set.range (WeakEndpoint.weakOrbit (pairR D) V ((V^m) x)))) ∧
  (RealTails V ↔ D.OrderContinuous) ∧ (Limit.NoInvariant V ↔ D.OrderContinuous)

theorem lift [Nontrivial E] [CompleteSpace E] {L K : Op Lo} {H : Op Hi} (hl : Link L H)
    (p : Positive L) (q : Positive K) {T : Op E} (hd : Decay.FastDecay T)
    (ht : D.Result L T (pairing D)) {S : Op (Associate.Space D)}
    (hs : ∀ y, j D (S y) = K (j D y))
    (he : ∀ x y, pairing D (T x) y = pairing D x (S y)) :
    ∃ V W, Result D L K V W := by
  obtain ⟨h,b,_,hp,hn,_,_,hB,_⟩ := ht
  let V := realOp (k := D.j) (T := T) p h
  let W := realOp (k := j D) (T := S) q hs
  have ev : ∀ x, (form D).inc (V x) = T ((form D).inc x) := intertwines D p h
  have et (x y) : pairR D (V x) y = pairR D x (W y) := congrArg Complex.re (he x.val y.val)
  have nt (o : D.OrderContinuous) : RealTails V := real_dense D ev (hn.mpr o)
  have no (i : Limit.NoInvariant V) : D.OrderContinuous := real_order D h hl ev i
  have hc : IsClosed (fixed D.j : Set E) :=
    ((pr.comp (D.j.restrictScalars ℝ)) - D.j.restrictScalars ℝ).isClosed_ker
  let : CompleteSpace (fixed D.j) := hc.completeSpace_coe
  let := real_nontrivial D
  exact ⟨V,W,fun x => h x.val,fun y => hs y.val,((form D).norm_bound ev).trans b,
    (form D).real_decay ev hd,fun x => hp x.val,et,
    WeakEndpoint.continuous_of_preadjoint (pairR D) V W et,weak_tail D ev hB,
    ⟨fun t => no t.noInvariant,nt⟩,⟨no,fun o => (nt o).noInvariant⟩⟩

theorem simultaneous [Nontrivial E] [CompleteSpace E] :
    ∃ T S V U, Result D common.lo mirror.lo T V ∧ Result D mirror.lo common.lo S U := by
  obtain ⟨T,S,V,U,ht,hs,hv,hu,et,es⟩ := Associate.simultaneous D
  have p : Positive common.lo := norm_limit_nonneg 1 common.lo common.hlo
  have q : Positive mirror.lo := Reverse.positive mirror
  obtain ⟨a,b,h⟩ := lift D common.link p q (D.scale.decay (W := common) ht.1) ht hv et
  obtain ⟨c,e,k⟩ := lift D mirror.link q p (D.scale.reverse_decay (W := mirror) hs.1) hs hu es
  exact ⟨a,c,b,e,h,k⟩

end Realization
end Beyond

end

/- Module Quantile -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def tail (f : Lo) (s : ℝ) := {u | s < ‖f u‖}
def distFn (f : Lo) (s : ℝ) := μ.real (tail f s)
def cuts (f : Lo) (t : ℝ) := {s : ℝ | 0 ≤ s ∧ distFn f s ≤ t}
def rearr (f : Lo) (t : ℝ) := if 0 < t then sInf (cuts f t) else 0

theorem dist_anti (f : Lo) : Antitone (distFn f) :=
  fun _ _ h => measureReal_mono fun _ hu => h.trans_lt hu

theorem tail_meas (f : Lo) (s : ℝ) : MeasurableSet (tail f s) :=
  measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm

theorem dist_le (f : Lo) (s : ℝ) : distFn f s ≤ 1 := by
  have he : μ.real Set.univ = 1 := by simp [Measure.real,μ]
  exact (measureReal_mono (Set.subset_univ _)).trans he.le

theorem cuts_nonempty (f : Lo) {t : ℝ} (ht : 0 < t) : (cuts f t).Nonempty := by
  let s := (‖f‖+1)/t
  have hs : 0 < s := by unfold s;positivity
  refine ⟨s,hs.le,le_of_mul_le_mul_left ?_ hs⟩
  have h : s * distFn f s ≤ ‖f‖ := by
    rw [L1.norm_eq_integral_norm]
    apply le_trans _ (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((Lp.memLp f).integrable le_rfl).norm s)
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun u hu => (show s < ‖f u‖ from hu).le)) hs.le
  rw [show s*t = ‖f‖+1 from div_mul_cancel₀ _ ht.ne']
  linarith

theorem nonneg (f : Lo) (t : ℝ) : 0 ≤ rearr f t := by
  rw [rearr]
  split
  · exact le_csInf (cuts_nonempty f ‹_›) fun _ h => h.1
  · exact le_rfl

theorem cut_bound (f : Lo) {s t : ℝ} (ht : 0 < t) (h : rearr f t ≤ s) :
    distFn f s ≤ t := by
  let a := fun n : ℕ => s + 1/((n:ℝ)+1)
  have lim : Tendsto a atTop (𝓝 s) := by simpa [a] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
  have hm : Monotone (fun n : ℕ => tail f (a n)) := by
    intro i j hij u hu
    have e : a j ≤ a i := by unfold a;gcongr
    exact e.trans_lt hu
  have eq : (⋃ n, tail f (a n)) = tail f s := by
    ext u
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_trans (show s < a n by unfold a; simp; positivity) hn
    · intro hu
      exact (lim.eventually_lt_const hu).exists
  have hb (n : ℕ) : distFn f (a n) ≤ t := by
    rw [rearr,ite_eq_left ht] at h
    obtain ⟨b,hb,he⟩ := exists_lt_of_csInf_lt (cuts_nonempty f ht)
      (h.trans_lt (show s < a n by unfold a; simp; positivity))
    exact (dist_anti f he.le).trans hb.2
  have he := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  rw [eq] at he
  exact le_of_tendsto he (Eventually.of_forall hb)

theorem level_eq (f : Lo) {s : ℝ} (hs : 0 ≤ s) :
    {t | s < rearr f t} = Ioo 0 (distFn f s) := by
  ext t
  change s < rearr f t ↔ 0 < t ∧ t < distFn f s
  by_cases ht : 0 < t
  · rw [and_iff_right ht,← not_le,← not_le (a := distFn f s)]
    apply not_congr
    refine ⟨cut_bound f ht,fun h => ?_⟩
    rw [rearr,ite_eq_left ht]
    exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨hs,h⟩
  · simp [rearr,ht,hs.not_gt]

theorem measurable (f : Lo) : Measurable (rearr f) := by
  apply measurable_of_Ioi
  intro s
  change MeasurableSet {t | s < rearr f t}
  rcases le_or_gt 0 s with h|h
  · rw [level_eq f h];exact measurableSet_Ioo
  · rw [show {t | s < rearr f t} = Set.univ from Set.eq_univ_of_forall (fun t => h.trans_le (nonneg f t))]
    exact MeasurableSet.univ

end Rearrange
end Beyond

end

/- Module Layers -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem equidistribution (f : Lo) {s : ℝ} (hs : 0 ≤ s) :
    volume {t | s < rearr f t} = μ (tail f s) := by
  rw [level_eq _ hs,Real.volume_Ioo,sub_zero,distFn,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem rearr_integrable (f : Lo) : Integrable (rearr f) volume := by
  have h : 0 ≤ᵐ[volume] rearr f := Eventually.of_forall (nonneg f)
  refine ⟨(measurable f).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr ?_⟩
  have hf := ((Lp.memLp f).integrable le_rfl).norm
  have hn : 0 ≤ᵐ[μ] (fun t => ‖f t‖) := Eventually.of_forall fun _ => norm_nonneg _
  have he : ∫⁻ t, ENNReal.ofReal (rearr f t) = ∫⁻ t, ENNReal.ofReal ‖f t‖ ∂μ := by
    rw [lintegral_eq_lintegral_meas_lt volume h (measurable f).aemeasurable,
      lintegral_eq_lintegral_meas_lt μ hn hf.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact equidistribution f (le_of_lt ht)
  rw [he]
  exact hf.lintegral_lt_top

theorem decreasing (f : Lo) {s t : ℝ} (hs : 0 < s) (h : s ≤ t) :
    rearr f t ≤ rearr f s := by
  by_contra! b
  have e : t ∈ {u | rearr f s < rearr f u} := b
  rw [level_eq _ (nonneg _ _)] at e
  exact (h.trans_lt e.2).not_ge (cut_bound _ hs le_rfl)

def H (f : Lo) (t : ℝ) : ℝ := ∫ u in Ioo 0 t, rearr f u
def excess (f : Lo) (c : ℝ) : ℝ := ∫ u, max (‖f u‖ - c) 0 ∂μ

theorem integrable_excess {v : ℝ → ℝ} {ν : Measure ℝ} (hv : Integrable v ν)
    {c : ℝ} (hc : 0 ≤ c) : Integrable (fun t => max (v t-c) 0) ν := by
  apply hv.norm.mono' ((hv.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
    aestronglyMeasurable_const)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
  exact max_le ((sub_le_self _ hc).trans (le_abs_self _)) (abs_nonneg _)

theorem excess_eq (f : Lo) {c : ℝ} (hc : 0 ≤ c) :
    excess f c = ∫ t, max (rearr f t-c) 0 := by
  have hi := integrable_excess ((Lp.memLp f).integrable le_rfl).norm hc
  have hv := integrable_excess (rearr_integrable f) hc
  rw [excess,hi.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _),
    hv.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  simp only [lt_max_iff,not_lt.mpr hu'.le,or_false,lt_sub_iff_add_lt,Measure.real]
  exact congrArg ENNReal.toReal (equidistribution f (add_nonneg hu'.le hc)).symm

end Rearrange
end Beyond

end

/- Module LayerCost -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem height_le (f : Lo) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    H f t ≤ excess f c + t*c := by
  have he := integrable_excess (rearr_integrable f) hc
  have hv : IntegrableOn (fun _ => c) (Ioo 0 t) volume := by simp
  have hi : H f t ≤ ∫ u in Ioo 0 t, max (rearr f u-c) 0 + c := by
    apply integral_mono_ae (rearr_integrable f).integrableOn (he.integrableOn.add hv)
    filter_upwards with u
    change rearr f u ≤ max (rearr f u - c) 0 + c
    linarith [le_max_left (rearr f u-c) 0]
  rw [integral_add he.integrableOn hv,setIntegral_const,Real.volume_real_Ioo,sub_zero,
    max_eq_left ht,smul_eq_mul] at hi
  rw [excess_eq f hc]
  exact hi.trans (add_le_add_left
    (setIntegral_le_integral he (Eventually.of_forall fun _ => le_max_right _ _)) _)

theorem height_eq (f : Lo) {t : ℝ} (ht : 0 < t) :
    H f t = excess f (rearr f t) + t * rearr f t := by
  let c := rearr f t
  have he := integrable_excess (rearr_integrable f) (nonneg f t)
  have hv : IntegrableOn (fun _ => c) (Ioo 0 t) volume := by simp
  have h : H f t = ∫ u in Ioo 0 t, max (rearr f u-c) 0 + c := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    change rearr f u = max (rearr f u - rearr f t) 0 + rearr f t
    rw [max_eq_left (sub_nonneg.mpr (decreasing f hu.1 hu.2.le)),sub_add_cancel]
  have hz (u : ℝ) (hu : u ∉ Ioo 0 t) : max (rearr f u-c) 0 = 0 := by
    apply max_eq_right
    apply sub_nonpos.mpr
    by_cases hv : 0 < u
    · exact decreasing f ht (le_of_not_gt fun a => hu ⟨hv,a⟩)
    · rw [rearr,ite_eq_right hv]; exact nonneg f t
  rw [h,integral_add he.integrableOn hv,setIntegral_const,Real.volume_real_Ioo,sub_zero,
    max_eq_left ht.le,smul_eq_mul,setIntegral_eq_integral_of_forall_compl_eq_zero hz,excess_eq f (nonneg f t)]

theorem decomp_bound {f a : Lo} {b : Hi} (h : Decomp f a b) {t : ℝ} (ht : 0 ≤ t) :
    H f t ≤ ‖a‖ + t * ‖b‖ := by
  apply (height_le f ht (norm_nonneg b)).trans
  gcongr
  rw [L1.norm_eq_integral_norm]
  apply integral_mono_ae (integrable_excess ((Lp.memLp f).integrable le_rfl).norm (norm_nonneg b))
    ((Lp.memLp a).integrable le_rfl).norm
  filter_upwards [h,high b] with u hu hb
  rw [hu]
  exact max_le (sub_le_iff_le_add.mpr ((norm_add_le _ _).trans (add_le_add le_rfl hb))) (norm_nonneg _)

end Rearrange
end Beyond

end

/- Module Truncation -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def clip (c : ℝ) (z : ℂ) := (min c ‖z‖ / ‖z‖) • z

theorem clip_values {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖clip c z‖ ≤ c ∧ ‖z - clip c z‖ = max (‖z‖ - c) 0 := by
  by_cases hz : z = 0
  · simp [clip,hz,hc,neg_nonpos.mpr hc]
  have hn := norm_pos_iff.mpr hz
  have hv := min_le_right c ‖z‖
  constructor
  · rw [clip,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_min hc hn.le) hn.le),
      div_mul_cancel₀ _ hn.ne']
    exact min_le_left _ _
  · rw [clip,show z - (min c ‖z‖ / ‖z‖) • z = (1 - min c ‖z‖ / ‖z‖) • z by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr hv)),sub_mul,
      one_mul,div_mul_cancel₀ _ hn.ne']
    rcases le_total c ‖z‖ with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h,sub_self,max_eq_right (sub_nonpos.mpr h)]

theorem clip_decomp (f : Lo) {c : ℝ} (hc : 0 ≤ c) :
    ∃ a b, Decomp f a b ∧ ‖a‖ = excess f c ∧ ‖b‖ ≤ c := by
  let v := fun u => clip c (f u)
  have hm : Measurable v := by
    have h := (Lp.stronglyMeasurable f).measurable
    exact ((measurable_const.min h.norm).div h.norm).smul h
  have htop : MemLp v ∞ μ := MemLp.of_bound hm.aestronglyMeasurable c
    (Eventually.of_forall fun t => (clip_values hc _).1)
  have h1 : MemLp v 1 μ := htop.mono_exponent le_top
  let a := f - h1.toLp v
  have ha : a =ᵐ[μ] (fun u => f u - v u) :=
    (Lp.coeFn_sub f (h1.toLp v)).trans (EventuallyEq.rfl.sub h1.coeFn_toLp)
  refine ⟨a,htop.toLp v,?_,?_,cap_norm _ c hc ?_⟩
  · filter_upwards [ha,htop.coeFn_toLp] with u hu hb
    rw [hu,hb,sub_add_cancel]
  · rw [L1.norm_eq_integral_norm,excess]
    apply integral_congr_ae
    filter_upwards [ha] with u hu
    rw [hu]
    exact (clip_values hc _).2
  · filter_upwards [htop.coeFn_toLp] with u hu
    rw [hu]
    exact (clip_values hc _).1

theorem attain (f : Lo) {t : ℝ} (ht : 0 < t) :
    ∃ a b, Decomp f a b ∧ ‖a‖ + t * ‖b‖ = H f t := by
  obtain ⟨a,b,h,ha,hb⟩ := clip_decomp f (nonneg f t)
  refine ⟨a,b,h,le_antisymm ?_ (decomp_bound h ht.le)⟩
  rw [ha,height_eq f ht]
  gcongr

end Rearrange
end Beyond

end

/- Module KFunctional -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem height_one (f : Lo) {t : ℝ} (ht : 1 ≤ t) : H f t = ‖f‖ := by
  have ht' := zero_lt_one.trans_le ht
  have hz : rearr f t = 0 := by
    apply le_antisymm _ (nonneg _ _)
    rw [rearr,ite_eq_left ht']
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl,(dist_le f _).trans ht⟩
  rw [height_eq f ht',hz,mul_zero,add_zero,L1.norm_eq_integral_norm,excess]
  simp

theorem almost_bounded (f : Lo) {ε : ℝ} (he : 0 < ε) :
    ∃ a b, Decomp f a b ∧ ‖a‖ < ε := by
  obtain ⟨n,hn⟩ := ((tail_small f).eventually_lt_const he).exists
  let v := cut 1 (meas f n) f
  have hb : ∀ᵐ u ∂μ, ‖v u‖ ≤ (n:ℝ) := by
    filter_upwards [cut_ae (meas f n) f] with u hu
    change ‖cut 1 (meas f n) f u‖ ≤ _
    rw [hu]
    by_cases e : u ∈ level f n
    · rw [Set.indicator_of_mem e];exact e
    · rw [Set.indicator_of_notMem e,norm_zero];positivity
  have hw : MemLp (⇑v) ∞ μ := MemLp.of_bound (Lp.memLp v).aestronglyMeasurable _ hb
  refine ⟨_,hw.toLp _,?_,hn⟩
  filter_upwards [hw.coeFn_toLp.trans (cut_ae (meas f n) f),cut_ae (meas f n).compl f] with u h₁ h₂
  rw [h₁,h₂]
  by_cases e : u ∈ level f n <;> simp [e]

theorem k_formula (f : Lo) {t : ℝ} (ht : 0 ≤ t) :
    sInf {v : ℝ | ∃ a b, Decomp f a b ∧ v = ‖a‖ + t * ‖b‖} = H f t := by
  have hf : Decomp f f 0 := by
    filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with u h
    rw [show (0:Hi) u = 0 from h,add_zero]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_,f,0,hf,rfl⟩ ?_ ?_
  · rintro _ ⟨a,b,h,rfl⟩
    exact decomp_bound h ht
  intro w hw
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [H] at hw
    obtain ⟨a,b,hab,hb⟩ := almost_bounded f hw
    exact ⟨_,⟨a,b,hab,rfl⟩,by simpa using hb⟩
  · obtain ⟨a,b,hab,he⟩ := attain f h
    exact ⟨_,⟨a,b,hab,rfl⟩,he.trans_lt hw⟩

theorem major_le {f g : Lo} {r : ℝ} (h : Major f g r) {t : ℝ} (ht : 0 ≤ t) :
    H f t ≤ r * H g t := by
  rcases ht.eq_or_lt with e|e
  · simp [← e,H]
  obtain ⟨a,b,hd,hc⟩ := attain g e
  obtain ⟨u,v,hu,hv⟩ := h t ht a b hd
  rw [← hc]
  exact (decomp_bound hu ht).trans hv

end Rearrange
end Beyond

end

/- Module Fully -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def Submajorized (f g : Lo) := ∀ t ∈ Icc (0:ℝ) 1, H f t ≤ H g t

theorem height_mono {f g : Lo} (h : ∀ᵐ u ∂μ, ‖f u‖ ≤ ‖g u‖) : Submajorized f g := by
  intro t ht
  rcases ht.1.eq_or_lt with h0|h0
  · simp [← h0,H]
  rw [height_eq g h0]
  have hp := nonneg g t
  apply (height_le f h0.le hp).trans
  gcongr
  apply integral_mono_ae (integrable_excess ((Lp.memLp f).integrable le_rfl).norm hp)
    (integrable_excess ((Lp.memLp g).integrable le_rfl).norm hp)
  filter_upwards [h] with u hu
  exact max_le_max (sub_le_sub_right hu _) le_rfl

theorem scale_lower (f : Lo) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    r * H f t ≤ H ((r:ℂ) • f) t := by
  rcases ht.eq_or_lt with e|e
  · simp [← e,H]
  obtain ⟨a,b,h,he⟩ := attain ((r:ℂ) • f) e
  have h' : Decomp f ((r:ℂ)⁻¹ • a) ((r:ℂ)⁻¹ • b) := by
    filter_upwards [h,Lp.coeFn_smul (r:ℂ) f,Lp.coeFn_smul (r:ℂ)⁻¹ a,Lp.coeFn_smul (r:ℂ)⁻¹ b]
      with u hu hf ha hb
    rw [ha,hb,Pi.smul_apply,Pi.smul_apply,← smul_add,← hu,hf,Pi.smul_apply,
      inv_smul_smul₀ (Complex.ofReal_eq_zero.not.mpr hr.ne')]
  have hx := decomp_bound h' ht
  rw [norm_smul,norm_smul,norm_inv,Complex.norm_of_nonneg hr.le] at hx
  refine (mul_le_mul_of_nonneg_left hx hr.le).trans ?_
  rw [← he,mul_add,mul_inv_cancel_left₀ hr.ne',mul_left_comm r t,mul_inv_cancel_left₀ hr.ne']

/-- Classical definition, using integrals of the decreasing rearrangements. -/
structure Fully (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  j : E →L[ℂ] Lo
  inj : Function.Injective j
  i : Hi →L[ℂ] E
  represent : ∀ u, j (i u) =ᵐ[μ] u
  full : ∀ x f, Submajorized f (j x) → ∃ y, j y = f ∧ ‖y‖ ≤ ‖x‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
def Fully.symmetric : Symmetric E where
  j := X.j
  inj := X.inj
  i := X.i
  represent := X.represent
  solid := by
    intro x y h
    obtain ⟨v,hv,b⟩ := X.full x _ (height_mono h)
    rwa [← X.inj hv]
  full := by
    intro x f r hr hm
    rcases hr.eq_or_lt with e|e
    · have ht := major_le hm (show (0:ℝ) ≤ 1 by norm_num)
      rw [height_one f le_rfl,← e,zero_mul] at ht
      exact ⟨0,by rw [map_zero,norm_le_zero_iff.mp ht],by simp [← e]⟩
    have h : Submajorized f (X.j ((r:ℂ) • x)) := by
      rw [map_smul]
      intro t ht
      exact (major_le hm ht.1).trans (scale_lower _ e ht.1)
    obtain ⟨y,hy,hb⟩ := X.full _ _ h
    rw [norm_smul,Complex.norm_of_nonneg e.le] at hb
    exact ⟨y,hy,hb⟩

end Rearrange
end Beyond

end

/- Module Hardy -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def J (f g : Lo) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (rearr f t) * ENNReal.ofReal (rearr g t)
def pairedMass (f g : Lo) : ℝ≥0∞ := ∫⁻ t, ‖f t * g t‖ₑ ∂μ

theorem layer {ν : Measure ℝ} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hn : ∀ t, 0 ≤ g t) :
    ∫⁻ t, ENNReal.ofReal (f t) * ENNReal.ofReal (g t) ∂ν =
      ∫⁻ s in Ioi (0:ℝ), ∫⁻ t in {t | s < g t}, ENNReal.ofReal (f t) ∂ν := by
  have e := lintegral_eq_lintegral_meas_lt (ν.withDensity fun t => ENNReal.ofReal (f t))
    (f := g) (Eventually.of_forall hn) hg.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul ν hf.ennreal_ofReal hg.ennreal_ofReal] at e
  refine e.trans (lintegral_congr fun s => ?_)
  exact withDensity_apply _ (measurableSet_lt measurable_const hg)

theorem layers_J (f g : Lo) :
    J f g = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (H f (distFn g s)) := by
  unfold J
  rw [layer (measurable f) (measurable g) (nonneg g)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [level_eq g (le_of_lt hs),H,ofReal_integral_eq_lintegral_ofReal
    (rearr_integrable f).integrableOn (Eventually.of_forall (nonneg f))]

theorem layers_mass (f g : Lo) :
    pairedMass f g = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (∫ t in tail g s, ‖f t‖ ∂μ) := by
  rw [pairedMass]
  simp only [← ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  rw [layer (Lp.stronglyMeasurable f).measurable.norm
    (Lp.stronglyMeasurable g).measurable.norm (fun _ => norm_nonneg _)]
  apply lintegral_congr
  intro s
  rw [ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable le_rfl).norm.integrableOn
    (Eventually.of_forall fun _ => norm_nonneg _)]
  rfl

theorem set_le (f : Lo) (s : Set ℝ) : ∫ u in s, ‖f u‖ ∂μ ≤ H f (μ.real s) := by
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with he|he
  · have h : μ s = 0 := (measureReal_eq_zero_iff (measure_ne_top μ s)).mp he.symm
    simp [h,← he,H]
  let c := rearr f (μ.real s)
  have hi := integrable_excess ((Lp.memLp f).integrable le_rfl).norm (nonneg f (μ.real s))
  have ht := (integrable_const (μ := μ) c).integrableOn (s := s)
  have h : ∫ u in s, ‖f u‖ ∂μ ≤ ∫ u in s, max (‖f u‖-c) 0 + c ∂μ := by
    apply integral_mono_ae ((Lp.memLp f).integrable le_rfl).norm.integrableOn (hi.integrableOn.add ht)
    filter_upwards with u
    change ‖f u‖ ≤ max (‖f u‖-c) 0 + c
    linarith [le_max_left (‖f u‖-c) 0]
  rw [integral_add hi.integrableOn ht,setIntegral_const,smul_eq_mul] at h
  rw [height_eq f he]
  exact h.trans (add_le_add_left
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => le_max_right _ _)) _)

theorem hardy (f g : Lo) : pairedMass f g ≤ J f g := by
  rw [layers_mass,layers_J]
  exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (set_le f (tail g s))

theorem mono_J {f h : Lo} (hh : Submajorized f h) (g : Lo) : J f g ≤ J h g := by
  rw [layers_J,layers_J]
  exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal
    (hh _ ⟨measureReal_nonneg,dist_le g s⟩)

theorem flip_J (f g : Lo) : J f g = J g f := by
  apply lintegral_congr
  intro t
  exact mul_comm _ _

end Rearrange
end Beyond

end

/- Module Tie -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def tie (f : Lo) (c : ℝ) := {u | ‖f u‖ = c}
def frac (f : Lo) (c t : ℝ) := (t - distFn f c) / μ.real (tie f c)

theorem tie_meas (f : Lo) (c : ℝ) : MeasurableSet (tie f c) :=
  measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable.norm measurable_const

theorem dist_lower (f : Lo) {t : ℝ} (_ht : 0 < t) (ht' : t ≤ 1) :
    t ≤ distFn f (rearr f t) + μ.real (tie f (rearr f t)) := by
  let c := rearr f t
  have e : distFn f c + μ.real (tie f c) = μ.real {u | c ≤ ‖f u‖} := by
    have hd : Disjoint (tail f c) (tie f c) :=
      disjoint_left.mpr fun u hu he => (show c < ‖f u‖ from hu).ne' he
    rw [distFn,← measureReal_union hd (tie_meas _ _)]
    congr 1
    ext u
    exact show c < ‖f u‖ ∨ ‖f u‖ = c ↔ c ≤ ‖f u‖ by grind
  rw [e]
  let a (n : ℕ) := c - 1/((n:ℝ)+1)
  have hlim : Tendsto a atTop (𝓝 c) := by simpa [a] using (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have ha (n : ℕ) : a n < c := sub_lt_self _ (by positivity)
  have hm : Antitone (fun n => tail f (a n)) := by
    intro i j hij u hu
    exact lt_of_le_of_lt (show a i ≤ a j by unfold a;gcongr) hu
  have he : (⋂ n, tail f (a n)) = {u | c ≤ ‖f u‖} := by
    ext u
    rw [mem_iInter]
    refine ⟨fun h => le_of_tendsto hlim (Eventually.of_forall fun n => (show a n < ‖f u‖ from h n).le),
      fun h n => (ha n).trans_le h⟩
  have hl := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (μ := μ) (fun n => (tail_meas _ _).nullMeasurableSet)
      hm ⟨0,measure_ne_top _ _⟩)
  rw [he] at hl
  apply ge_of_tendsto hl
  filter_upwards with n
  change t ≤ distFn f (a n)
  rcases le_or_gt 0 (a n) with h|h
  · have hh : t ∈ {u | a n < rearr f u} := ha n
    rw [level_eq f h] at hh
    exact hh.2.le
  · have h' : tail f (a n) = univ := eq_univ_of_forall fun u => h.trans_le (norm_nonneg _)
    simpa [distFn,h',Measure.real,μ] using ht'

end Rearrange
end Beyond

end

/- Module Selectors -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open scoped Classical
def pick (f : Lo) (t : ℝ) (u : ℝ) : ℝ :=
  if 0 < t then (tail f (rearr f t)).indicator (fun _ => (1:ℝ)) u +
    (tie f (rearr f t)).indicator (fun _ => frac f (rearr f t) t) u else 0

theorem frac_spec (f : Lo) {t : ℝ} (h : 0 < t) (ht : t ≤ 1) :
    let c := rearr f t
    0 ≤ frac f c t ∧ frac f c t ≤ 1 ∧
    distFn f c + μ.real (tie f c) * frac f c t = t := by
  dsimp only
  have ha := cut_bound f h le_rfl
  have hb := dist_lower f h ht
  unfold frac
  rcases (measureReal_nonneg (μ := μ) (s := tie f (rearr f t))).eq_or_lt with he|he
  · rw [← he,div_zero,zero_mul,add_zero]
    exact ⟨le_rfl,zero_le_one,by linarith⟩
  · rw [mul_div_cancel₀ _ he.ne']
    exact ⟨div_nonneg (sub_nonneg.mpr ha) he.le,(div_le_one he).mpr (by linarith),by ring⟩

theorem pick_meas (f : Lo) (t : ℝ) : Measurable (pick f t) := by
  unfold pick
  by_cases h : 0 < t
  · simp only [h,↓reduceIte]
    exact (measurable_const.indicator (tail_meas _ _)).add
      (measurable_const.indicator (tie_meas _ _))
  · simp [h]

theorem pick_val (f : Lo) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    pick f t u = if rearr f t < ‖f u‖ then 1 else
      if ‖f u‖ = rearr f t then frac f (rearr f t) t else 0 := by
  unfold pick tail tie
  simp only [ht,↓reduceIte,Set.indicator,Set.mem_ofPred_eq]
  split_ifs <;> simp_all

theorem pick_bound (f : Lo) {t : ℝ} (ht : t ≤ 1) (u : ℝ) :
    0 ≤ pick f t u ∧ pick f t u ≤ 1 := by
  by_cases h : 0 < t
  · obtain ⟨a,b,_⟩ := frac_spec f h ht
    rw [pick_val f h u]
    split_ifs <;> simp [a,b]
  · simp [pick,h]

theorem pick_mono (f : Lo) {t r : ℝ} (hr : t ≤ r) (h : r ≤ 1) (u : ℝ) :
    pick f t u ≤ pick f r u := by
  by_cases ht : 0 < t
  · have he := decreasing f ht hr
    have hf : frac f (rearr f t) t ≤ frac f (rearr f t) r :=
      div_le_div_of_nonneg_right (sub_le_sub_right hr _) measureReal_nonneg
    have b := (pick_bound f (hr.trans h) u).2
    have a := (pick_bound f h u).1
    rw [pick_val f ht u] at b ⊢
    rw [pick_val f (ht.trans_le hr) u] at a ⊢
    grind
  · simpa [pick,ht] using (pick_bound f h u).1

theorem pick_integral (f : Lo) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) : ∫ u, pick f t u ∂μ = t := by
  rcases ht.eq_or_lt with e|e
  · simp [← e,pick]
  simp only [pick,e,↓reduceIte]
  rw [integral_add ((integrable_const _).indicator (tail_meas _ _))
    ((integrable_const _).indicator (tie_meas _ _)),integral_indicator (tail_meas _ _),
    integral_indicator (tie_meas _ _),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one]
  exact (frac_spec f e h).2.2

end Rearrange
end Beyond

end

/- Module Weights -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

structure Weight (w : ℝ → ℝ) : Prop where
  meas : Measurable w
  bound : ∀ t, 0 ≤ w t ∧ w t ≤ 1

theorem selected (f : Lo) {t : ℝ} (ht : t ≤ 1) : Weight (pick f t) :=
  ⟨pick_meas _ _,pick_bound _ ht⟩

theorem Weight.int {w : ℝ → ℝ} (h : Weight w) : Integrable w μ :=
  (integrable_const (1:ℝ)).mono' h.meas.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.bound t).1];exact (h.bound t).2)

def mass (w : ℝ → ℝ) (x : Lo) := ∫ u, w u * ‖x u‖ ∂μ

theorem Weight.weighted {w : ℝ → ℝ} (h : Weight w) (x : Lo) :
    Integrable (fun u => w u * ‖x u‖) μ :=
  ((Lp.memLp x).integrable le_rfl).norm.bdd_mul h.meas.aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.bound u).1]; exact (h.bound u).2)

theorem pick_mass (f : Lo) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) : mass (pick f t) f = H f t := by
  rcases ht.eq_or_lt with e|e
  · simp [← e,pick,mass,H]
  let c := rearr f t
  have he := integrable_excess ((Lp.memLp f).integrable le_rfl).norm (nonneg f t)
  rw [height_eq f e,mass]
  have a : t*c = ∫ u, pick f t u * c ∂μ := by rw [integral_mul_const,pick_integral f e.le h]
  rw [show t * rearr f t = _ from a,excess,← integral_add he ((selected f h).int.mul_const c)]
  apply integral_congr_ae
  filter_upwards with u
  rw [pick_val f e u]
  unfold c
  split_ifs <;> grind

end Rearrange
end Beyond

end

/- Module WeightedForm -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

variable {w : ℝ → ℝ} (h : Weight w)
include h

theorem mass_le (x : Lo) : mass w x ≤ ‖x‖ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_mono_ae (h.weighted x) ((Lp.memLp x).integrable le_rfl).norm
    (Eventually.of_forall fun u => mul_le_of_le_one_left (norm_nonneg _) (h.bound u).2)

theorem mass_pos (x : Lo) : 0 ≤ mass w x :=
  integral_nonneg (fun u => mul_nonneg (h.bound u).1 (norm_nonneg _))

theorem weighted_form (f : Lo) :
    ∃ φ : Lo →L[ℂ] ℂ, (∀ x, ‖φ x‖ ≤ mass w x) ∧ ‖φ f‖ = mass w f := by
  let g := fun u => (↑(w u * ‖f u‖):ℂ) / f u
  have hm : Measurable g := (Complex.measurable_ofReal.comp
    (h.meas.mul (Lp.stronglyMeasurable f).measurable.norm)).div (Lp.stronglyMeasurable f).measurable
  have hg (u : ℝ) : ‖g u‖ ≤ w u := by
    by_cases e : f u = 0
    · simp [g,e,(h.bound u).1]
    · unfold g
      rw [norm_div,
        Complex.norm_of_nonneg (mul_nonneg (h.bound u).1 (norm_nonneg _)),
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr e)]
  have hi (x : Lo) : Integrable (fun u => g u * x u) μ :=
    ((Lp.memLp x).integrable le_rfl).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun u => (hg u).trans (h.bound u).2)
  let L : Lo →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∫ u, g u * x u ∂μ
      map_add' := by
        intro x y
        rw [← integral_add (hi x) (hi y)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add x y] with t ht
        rw [ht,Pi.add_apply,mul_add]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c x] with t ht
        rw [ht,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  have hb (x : Lo) : ‖L x‖ ≤ mass w x := by
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hi x).norm (h.weighted x)
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg u) (norm_nonneg _)
  refine ⟨L.mkContinuous 1 (fun x => (hb x).trans (by rw [one_mul];exact mass_le h x)),hb,?_⟩
  have he : L f = (↑(mass w f) : ℂ) := by
    unfold mass
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    by_cases e : f t = 0
    · simp [e]
    · exact div_mul_cancel₀ _ e
  change ‖L f‖ = _
  rw [he,Complex.norm_of_nonneg (mass_pos h f)]

end Rearrange
end Beyond

end

/- Module Transport -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

abbrev Map := Lo →L[ℂ] Hi
def size (x : Hi) := ∫ t, ‖x t‖ ∂μ
theorem int_hi (x : Hi) : Integrable (⇑x) μ := (Lp.memLp x).integrable le_top

structure Block (A : Map) (w : ℝ → ℝ) (s : Set ℝ) (f : Lo) : Prop where
  finite : ∃ M : Submodule ℂ Hi, M.FG ∧ ∀ x, A x ∈ M
  supp : ∀ x, ∀ᵐ u ∂μ, u ∉ s → A x u = 0
  one : ∀ x, size (A x) ≤ mass w x
  high : ∀ (x : Lo) (C : ℝ), 0 ≤ C → (∀ᵐ u ∂μ, ‖x u‖ ≤ C) → ‖A x‖ ≤ C
  reach : size (A f) = mass w f

theorem zeroBlock (f : Lo) (s : Set ℝ) : Block 0 (fun _ => 0) s f := by
  have he : size 0 = 0 := by
    unfold size
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with u h
    rw [h,Pi.zero_apply,norm_zero];rfl
  refine ⟨⟨⊥,Submodule.fg_bot,by simp⟩,?_,by simp [he,mass],?_,by simp [he,mass]⟩
  · intro x
    filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with u h
    exact fun _ => h
  · intro x C hc _
    simpa using hc

theorem single {w : ℝ → ℝ} (h : Weight w) (f : Lo) {s : Set ℝ} (hs : MeasurableSet s)
    (he : ∫ u, w u ∂μ = μ.real s) : ∃ A, Block A w s f := by
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with e|e
  · have hw := (integral_eq_zero_iff_of_nonneg (fun t => (h.bound t).1) h.int).mp (he.trans e.symm)
    have hz : mass w f = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hw] with t ht
      rw [ht,Pi.zero_apply,zero_mul]
    have a := zeroBlock f s
    exact ⟨0,a.finite,a.supp,fun x => (a.one x).trans (by simpa [mass] using mass_pos h x),
      a.high,a.reach.trans (by rw [hz];simp [mass])⟩
  obtain ⟨φ,hφ,hf⟩ := weighted_form h f
  let y : Hi := indicatorConstLp ∞ hs (measure_ne_top μ s) (1:ℂ)
  let A := φ.smulRight ((μ.real s:ℂ)⁻¹ • y)
  have ay (x : Lo) : A x = (φ x / (μ.real s:ℂ)) • y := by
    rw [div_eq_mul_inv,mul_smul];rfl
  have hy : (y : ℝ → ℂ) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have sz (x : Lo) : size (A x) = ‖φ x‖ := by
    rw [size,ay]
    have v : (fun t => ‖((φ x / (μ.real s:ℂ)) • y : Hi) t‖) =ᵐ[μ]
        s.indicator (fun _ => ‖φ x‖ / μ.real s) := by
      filter_upwards [hy,Lp.coeFn_smul (φ x / (μ.real s:ℂ)) y] with t ht ha
      rw [ha,Pi.smul_apply,norm_smul,norm_div,Complex.norm_of_nonneg e.le,ht]
      by_cases hm : t ∈ s <;> simp [hm]
    rw [integral_congr_ae v,integral_indicator hs,setIntegral_const,smul_eq_mul,
      mul_div_cancel₀ _ e.ne']
  refine ⟨A,⟨Submodule.span ℂ {y},Submodule.fg_span_singleton y,?_⟩,?_,fun x => (sz x).le.trans (hφ x),?_,(sz f).trans hf⟩
  · intro x
    rw [ay]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton y))
  · intro x
    rw [ay]
    filter_upwards [hy,Lp.coeFn_smul (φ x / (μ.real s:ℂ)) y] with u hu ha hn
    rw [ha,Pi.smul_apply,hu,indicator_of_notMem hn,smul_zero]
  · intro x C hc hx
    have hb : mass w x ≤ μ.real s * C := by
      rw [← he,← integral_mul_const]
      exact integral_mono_ae (h.weighted x) (h.int.mul_const C)
        (hx.mono fun u hu => mul_le_mul_of_nonneg_left hu (h.bound u).1)
    have hn : μ s ≠ 0 := by intro h0;simp [Measure.real,h0] at e
    rw [ay,norm_smul,norm_div,Complex.norm_of_nonneg e.le,
      show ‖y‖ = 1 by unfold y;rw [norm_indicatorConstLp_top hn,norm_one],mul_one]
    exact (div_le_iff₀ e).mpr ((hφ _).trans (hb.trans_eq (mul_comm _ _)))

end Rearrange
end Beyond

end

/- Module JoinBlock -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

variable {f : Lo} {s t : Set ℝ} {A B : Map} {w v : ℝ → ℝ}

theorem glue_mass (hw : Weight w) (_hv : Weight v) (h : Weight (v-w)) (x : Lo) :
    mass w x + mass (v-w) x = mass v x := by
  rw [mass,mass,← integral_add (hw.weighted x) (h.weighted x),mass]
  apply integral_congr_ae
  filter_upwards with u
  rw [Pi.sub_apply,sub_mul,add_sub_cancel]

theorem join (a : Block A w s f) (b : Block B (v-w) (t \ s) f) (hst : s ⊆ t)
    (hw : Weight w) (hv : Weight v) (hd : Weight (v-w)) : Block (A+B) v t f := by
  have split (x : Lo) : size ((A+B) x) = size (A x) + size (B x) := by
    rw [size,size,size,← integral_add (int_hi _).norm (int_hi _).norm,add_apply]
    apply integral_congr_ae
    filter_upwards [a.supp x,b.supp x,Lp.coeFn_add (A x) (B x)] with u ha hb he
    rw [he,Pi.add_apply]
    by_cases e : u ∈ s
    · simp [hb (by simp [e])]
    · simp [ha e]
  obtain ⟨M,hm,h₁⟩ := a.finite
  obtain ⟨N,hn,h₂⟩ := b.finite
  refine ⟨⟨M ⊔ N,hm.sup hn,fun x => Submodule.add_mem_sup (h₁ x) (h₂ x)⟩,?_,?_,?_,?_⟩
  · intro x
    rw [add_apply]
    filter_upwards [a.supp x,b.supp x,Lp.coeFn_add (A x) (B x)] with u ha hb he hu
    rw [he,Pi.add_apply,ha (fun h => hu (hst h)),hb (fun h => hu h.1),zero_add]
  · intro x
    rw [split,← glue_mass hw hv hd]
    exact add_le_add (a.one x) (b.one x)
  · intro x C hc hx
    rw [add_apply]
    apply cap_norm _ _ hc
    filter_upwards [a.supp x,b.supp x,Lp.coeFn_add (A x) (B x),high (A x),high (B x)]
      with u ha hb he hA hB
    rw [he,Pi.add_apply]
    by_cases e : u ∈ s
    · rw [hb (fun h => h.2 e),add_zero]
      exact hA.trans (a.high x C hc hx)
    · rw [ha e,zero_add]
      exact hB.trans (b.high x C hc hx)
  · rw [split,a.reach,b.reach,glue_mass hw hv hd]

def area (A : Map) (f : Lo) (s : Set ℝ) := ∫ u in s, ‖A f u‖ ∂μ

theorem area_eq (a : Block A w s f) (hs : MeasurableSet s) : area A f s = mass w f := by
  rw [area,← integral_indicator hs,← a.reach,size]
  apply integral_congr_ae
  filter_upwards [a.supp f] with u hu
  by_cases e : u ∈ s <;> simp [e,hu]

theorem area_preserve (A : Map) {b : ℝ → ℝ} (hb : Block B b (t \ s) f)
    {r : Set ℝ} (hr : MeasurableSet r) (he : r ⊆ s) :
    area (A+B) f r = area A f r := by
  rw [area,area,add_apply]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hr,ae_restrict_of_ae (hb.supp f),
    ae_restrict_of_ae (Lp.coeFn_add (A f) (B f))] with u hu h₁ h₂
  rw [h₂,Pi.add_apply,h₁ (fun h => h.2 (he hu)),add_zero]

end Rearrange
end Beyond

end

/- Module Grid -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem grid (f g : Lo) {δ : ℝ} (hδ : 0 < δ) (n k : ℕ) :
    ∃ A, Block A (pick f (distFn g (k*δ))) (tail g (k*δ)) f ∧
      ∀ i : ℕ, k ≤ i → i ≤ k+n → area A f (tail g (i*δ)) = H f (distFn g (i*δ)) := by
  have piece (j : ℕ) (A : Map) (h : Block A (pick f (distFn g (j*δ))) (tail g (j*δ)) f) :
      area A f (tail g (j*δ)) = H f (distFn g (j*δ)) :=
    (area_eq h (tail_meas _ _)).trans (pick_mass f measureReal_nonneg (dist_le _ _))
  induction n generalizing k with
  | zero =>
    obtain ⟨A,hA⟩ := single (selected f (dist_le g (k*δ))) f (tail_meas g (k*δ))
      (pick_integral f measureReal_nonneg (dist_le _ _))
    refine ⟨A,hA,fun i hi hi' => ?_⟩
    have e : i = k := by omega
    rw [e]
    exact piece _ _ hA
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih (k+1)
    let u := ((k+1:ℕ):ℝ)*δ
    let v := (k:ℝ)*δ
    have h : v ≤ u := by unfold u v;gcongr;omega
    have ht : tail g u ⊆ tail g v := fun _ e => h.trans_lt e
    have hw := selected f (dist_le g u)
    have hv := selected f (dist_le g v)
    have hd : Weight (pick f (distFn g v) - pick f (distFn g u)) := by
      refine ⟨hv.meas.sub hw.meas,fun t => ?_⟩
      rw [Pi.sub_apply]
      exact ⟨sub_nonneg.mpr (pick_mono f (dist_anti g h) (dist_le _ _) t),
        (sub_le_self _ (hw.bound t).1).trans (hv.bound t).2⟩
    obtain ⟨B,hB⟩ := single hd f ((tail_meas g v).diff (tail_meas g u)) (by
      simp only [Pi.sub_apply]
      rw [integral_sub hv.int hw.int,pick_integral f (t := distFn g v) measureReal_nonneg (dist_le g v),
        pick_integral f (t := distFn g u) measureReal_nonneg (dist_le g u),measureReal_sdiff ht (tail_meas _ _)]
      rfl)
    have b := join hA hB ht hw hv hd
    refine ⟨A+B,b,fun i hi hi' => ?_⟩
    rcases hi.eq_or_lt with e|e
    · rw [← e]
      exact piece k _ b
    have he : u ≤ i*δ := by unfold u;gcongr;omega
    exact (area_preserve A hB (tail_meas _ _) (fun _ hu => he.trans_lt hu)).trans (ha i e (by omega))

end Rearrange
end Beyond

end

/- Module EndBall -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def down (x : Hi) : Lo := ((Lp.memLp x).mono_exponent (show (1:ℝ≥0∞) ≤ ∞ from le_top)).toLp _

theorem down_eq (x : Hi) : down x =ᵐ[μ] x := MemLp.coeFn_toLp _
theorem down_size (x : Hi) : ‖down x‖ = size x := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((down_eq x).fun_comp norm)

def incl : Hi →L[ℂ] Lo :=
  let f : Hi →ₗ[ℂ] Lo := {
    toFun := down
    map_add' := fun x y => Lp.ext ((down_eq _).trans ((Lp.coeFn_add x y).trans
      (((down_eq x).symm.add (down_eq y).symm).trans (Lp.coeFn_add _ _).symm)))
    map_smul' := fun c x => Lp.ext ((down_eq _).trans ((Lp.coeFn_smul c x).trans
      (((down_eq x).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c _).symm))) }
  f.mkContinuous 1 fun x => by
    change ‖down x‖ ≤ _
    rw [down_size,one_mul]
    have h := integral_mono_ae (int_hi x).norm (integrable_const _) (high x)
    simpa [size,Measure.real,μ] using h

def ball (A : Op Lo) : Prop := ‖A‖ ≤ 1 ∧ ∃ B : Op Hi, Link A B ∧ ‖B‖ ≤ 1
def finite (A : Op Lo) : Prop :=
  ∃ V : Submodule ℂ Hi, V.FG ∧ ∀ x, ∃ y : Hi, y ∈ V ∧ (A x : ℝ → ℂ) =ᵐ[μ] (y : ℝ → ℂ)

theorem block_ball {A : Map} {w : ℝ → ℝ} {f : Lo} {s : Set ℝ}
    (hw : Weight w) (a : Block A w s f) : ball (incl.comp A) ∧ finite (incl.comp A) := by
  obtain ⟨V,hV,h⟩ := a.finite
  refine ⟨⟨opNorm_le_bound _ zero_le_one ?_,A.comp incl,?_,opNorm_le_bound _ zero_le_one ?_⟩,
    V,hV,fun x => ⟨A x,h x,down_eq _⟩⟩
  · intro x
    change ‖down (A x)‖ ≤ _
    rw [down_size,one_mul]
    exact (a.one x).trans (mass_le hw x)
  · intro x y e
    have he : x = incl y := Lp.ext (e.trans (down_eq _).symm)
    rw [he]
    exact down_eq _
  · intro y
    rw [one_mul]
    apply a.high _ _ (norm_nonneg _)
    filter_upwards [down_eq y,high y] with t ht hb
    exact (congrArg norm ht).le.trans hb

theorem ball_major {A : Op Lo} (h : ball A) (f : Lo) : Submajorized (A f) f := by
  obtain ⟨ha,B,hl,hb⟩ := h
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · simp [← e,H]
  obtain ⟨a,b,hab,he⟩ := attain f e
  have hu : f-a =ᵐ[μ] b := by
    filter_upwards [Lp.coeFn_sub f a,hab] with u hu hv
    rw [hu,Pi.sub_apply,hv,add_sub_cancel_left]
  have h₁ := hl _ _ hu
  rw [map_sub] at h₁
  have h₂ : Decomp (A f) (A a) (B b) := by
    filter_upwards [h₁,Lp.coeFn_sub (A f) (A a)] with u hu hv
    rw [hv,Pi.sub_apply] at hu
    exact sub_eq_iff_eq_add'.mp hu
  rw [← he]
  exact (decomp_bound h₂ ht.1).trans (add_le_add
    ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
    (mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hb)) ht.1))

end Rearrange
end Beyond

end

/- Module GridBound -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem height_inc (f : Lo) : Monotone (H f) := by
  intro a b hab
  exact setIntegral_mono_set (rearr_integrable f).integrableOn
    (Eventually.of_forall (nonneg f)) (Eventually.of_forall fun _ h => ⟨h.1,h.2.trans_le hab⟩)

def curve (f g : Lo) (s : ℝ) := ENNReal.ofReal (H f (distFn g s))

theorem compare_grid (f g : Lo) {δ : ℝ} (hd : 0 < δ) (b : ℝ) :
    ∃ L, ball L ∧ finite L ∧ (∫⁻ s in Ioo δ b, curve f g s) ≤ pairedMass (L f) g := by
  obtain ⟨A,hA,h⟩ := grid f g hd ⌈b/δ⌉₊ 0
  let L := incl.comp A
  obtain ⟨hl,hm⟩ := block_ball (selected f (dist_le _ _)) hA
  refine ⟨L,hl,hm,?_⟩
  let q := fun s => ENNReal.ofReal (∫ t in tail g s, ‖L f t‖ ∂μ)
  have e : pairedMass (L f) g = ∫⁻ t, (Ioi (0:ℝ)).indicator q t := by
    rw [layers_mass,lintegral_indicator measurableSet_Ioi]
  rw [e,← lintegral_sub_right_eq_self ((Ioi (0:ℝ)).indicator q) δ,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro s
  change (Ioo δ b).indicator (curve f g) s ≤ (Ioi (0:ℝ)).indicator q (s-δ)
  by_cases hs : s ∈ Ioo δ b
  · rw [indicator_of_mem hs,indicator_of_mem (show s-δ ∈ Ioi 0 from sub_pos.mpr hs.1)]
    let i := ⌊s/δ⌋₊
    have hi : i ≤ 0 + ⌈b/δ⌉₊ := by
      rw [zero_add]
      exact Nat.floor_le_of_le ((div_le_div_of_nonneg_right hs.2.le hd.le).trans (Nat.le_ceil _))
    have h₁ : i * δ ≤ s := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hd.trans hs.1).le hd.le))
    have h₂ : s-δ ≤ i * δ := by
      have ht : s < ((i:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
      linarith
    apply ENNReal.ofReal_le_ofReal
    apply (height_inc f (dist_anti g h₁)).trans
    rw [← h i (Nat.zero_le _) hi,area]
    have eq : (L f : ℝ → ℂ) =ᵐ[μ] A f := down_eq _
    refine (integral_congr_ae (ae_restrict_of_ae (s := tail g (i*δ)) (eq.symm.fun_comp norm))).le.trans ?_
    exact setIntegral_mono_set ((Lp.memLp _).integrable le_rfl).norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ hu => h₂.trans_lt hu)
  · rw [indicator_of_notMem hs];exact zero_le

end Rearrange
end Beyond

end

/- Module Sharp -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem least (f g : Lo) {B : ℝ≥0∞}
    (b : ∀ L, ball L → finite L → pairedMass (L f) g ≤ B) : J f g ≤ B := by
  let a (n : ℕ) := 1 / ((n:ℝ) + 1)
  let V (n : ℕ) := Ioo (a n) (n:ℝ)
  let q (n : ℕ) := (V n).indicator (curve f g)
  have hm : Measurable (curve f g) :=
    ((height_inc f).measurable.comp (dist_anti g).measurable).ennreal_ofReal
  have hq (i : ℕ) : Measurable (q i) := hm.indicator measurableSet_Ioo
  have hv : Monotone V := by
    intro i j h
    apply Ioo_subset_Ioo
    · unfold a
      gcongr
    · exact Nat.cast_le.mpr h
  have hmono : Monotone q := by
    intro i j h s
    by_cases e : s ∈ V i
    · simp [q,e,hv h e]
    · simp [q,e]
  rw [layers_J,← lintegral_indicator measurableSet_Ioi]
  refine le_trans ?_ ((lintegral_iSup (μ := volume) hq hmono).le.trans (iSup_le ?_))
  · apply lintegral_mono
    intro s
    by_cases hs : s ∈ Ioi (0:ℝ)
    · obtain ⟨i,hi,hs'⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        (show 0 < s from hs)).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop s)).exists
      have e : s ∈ V i := ⟨hi,hs'⟩
      rw [indicator_of_mem hs]
      exact le_iSup_of_le i (by simp only [q,indicator_of_mem e];exact le_rfl)
    · rw [indicator_of_notMem hs]
      exact zero_le
  · intro i
    obtain ⟨L,hl,hf,hb⟩ := compare_grid f g (show 0 < a i by unfold a;positivity) i
    unfold q V
    rw [lintegral_indicator measurableSet_Ioo]
    exact hb.trans (b L hl hf)

theorem sharp (f g : Lo) :
    (⨆ A : Op Lo, ⨆ _ : ball A, pairedMass (A f) g) = J f g ∧
    (⨆ A : Op Lo, ⨆ _ : ball A, ⨆ _ : finite A, pairedMass (A f) g) = J f g := by
  have hu (A : Op Lo) (ha : ball A) : pairedMass (A f) g ≤ J f g :=
    (hardy _ _).trans (mono_J (ball_major ha f) g)
  exact ⟨le_antisymm (iSup_le fun A => iSup_le (hu A))
    (least f g fun A ha _ => le_iSup₂_of_le A ha le_rfl),
    le_antisymm (iSup_le fun A => iSup_le fun ha => iSup_le fun _ => hu A ha)
      (least f g fun A ha hf => le_iSup₂_of_le A ha (le_iSup_of_le hf le_rfl))⟩

end Rearrange
end Beyond

end

/- Module DualJ -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate

theorem mass_iff (f g : Lo) {r : ℝ} (hr : 0 ≤ r) :
    pairedMass f g ≤ ENNReal.ofReal r ↔ Integrable (fun t => f t * g t) μ ∧
      (∫ t, ‖f t * g t‖ ∂μ) ≤ r := by
  have m : AEStronglyMeasurable (fun t => f t * g t) μ := ((Lp.stronglyMeasurable f).mul (Lp.stronglyMeasurable g)).aestronglyMeasurable
    (μ := μ)
  rw [integral_norm_eq_lintegral_enorm m]
  constructor
  · intro h
    exact ⟨⟨m,h.trans_lt ENNReal.ofReal_lt_top⟩,ENNReal.toReal_le_of_le_ofReal hr h⟩
  · rintro ⟨hi,h⟩
    exact (ENNReal.ofReal_toReal hi.hasFiniteIntegral.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)

theorem bound_iff (g : Lo) {C : ℝ} (hC : 0 ≤ C) :
    isTest X.symmetric g C ↔ ∀ x, J (X.j x) g ≤ ENNReal.ofReal (C * ‖x‖) := by
  constructor
  · intro h x
    apply least
    intro A hA _
    obtain ⟨y,hy,by'⟩ := X.full x _ (ball_major hA _)
    rw [← hy]
    exact ((mass_iff _ _ (mul_nonneg hC (norm_nonneg y))).mpr (h.2 y)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left by' hC))
  · exact fun h => ⟨hC,fun x => (mass_iff _ _ (mul_nonneg hC (norm_nonneg x))).mp
      ((hardy (X.j x) g).trans (h x))⟩

theorem dual_estimate (y : Space X.symmetric) (x : E) :
    J (X.j x) (j X.symmetric y) ≤ ENNReal.ofReal (‖test X.symmetric y‖ * ‖x‖) :=
  (bound_iff X _ (norm_nonneg _)).mp ((associate_norm _ y _).mpr le_rfl) x

theorem dual_full (y : Space X.symmetric) (g : Lo) (h : Submajorized g (j X.symmetric y)) :
    ∃ z, j X.symmetric z = g ∧ ‖test X.symmetric z‖ ≤ ‖test X.symmetric y‖ := by
  have hg : isTest X.symmetric g ‖test X.symmetric y‖ := by
    apply (bound_iff X _ (norm_nonneg _)).mpr
    intro x
    apply le_trans _ (dual_estimate X y x)
    rw [flip_J,flip_J (X.j x)]
    exact mono_J h _
  obtain ⟨z,hz⟩ := (associate_iff _ _).mp ⟨_,hg⟩
  exact ⟨z,hz,(associate_norm _ _ _).mp (hz.symm ▸ hg)⟩
end Rearrange
end Beyond

end

/- Module DualSup -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)

theorem dual_sup (y : Space X.symmetric) :
    (⨆ x : E, ⨆ _ : ‖x‖ ≤ 1, J (X.j x) (j X.symmetric y)) =
      ENNReal.ofReal ‖test X.symmetric y‖ := by
  let S := ⨆ x : E, ⨆ _ : ‖x‖ ≤ 1, J (X.j x) (j X.symmetric y)
  have h : S ≤ ENNReal.ofReal ‖test X.symmetric y‖ :=
    iSup_le fun x => iSup_le fun hx => (dual_estimate X y x).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) hx))
  refine le_antisymm h (ENNReal.ofReal_le_of_le_toReal ?_)
  rw [← sSup_unit_ball_eq_norm]
  apply csSup_le
  · exact (Metric.nonempty_ball.mpr zero_lt_one).image _
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_ball,dist_zero_right] at hx
  have hh : pairedMass (X.j x) (j X.symmetric y) ≤ S :=
    (hardy _ _).trans (le_iSup₂_of_le x hx.le le_rfl)
  have eq : test X.symmetric y x = ∫ t, X.j x t * j X.symmetric y t ∂μ :=
    (rep X.symmetric y x).2
  change ‖test X.symmetric y x‖ ≤ S.toReal
  rw [eq]
  apply (norm_integral_le_integral_norm _).trans
  exact ((mass_iff _ _ ENNReal.toReal_nonneg).mp
    (hh.trans (ENNReal.ofReal_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne).symm.le)).2
end Rearrange
end Beyond

end

/- Module JNorm -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem upper {A : Op Lo} (ha : ball A) (f g : Lo) : pairedMass (A f) g ≤ J f g :=
  (hardy _ _).trans (mono_J (ball_major ha _) _)

theorem add_J (f h g : Lo) : J (f+h) g ≤ J f g + J h g := by
  apply least
  intro A ha _
  rw [map_add]
  apply le_trans _ (add_le_add (upper ha f g) (upper ha h g))
  unfold pairedMass
  rw [← lintegral_add_left (f := fun t => ‖A f t * g t‖ₑ) ((Lp.stronglyMeasurable (A f)).measurable.mul
    (Lp.stronglyMeasurable g).measurable).enorm]
  apply lintegral_mono_ae
  filter_upwards [Lp.coeFn_add (A f) (A h)] with t ht
  simp only [ht,Pi.add_apply,add_mul]
  exact enorm_add_le _ _

theorem smul_le_J (c : ℂ) (f g : Lo) : J (c • f) g ≤ ‖c‖ₑ * J f g := by
  apply least
  intro A ha _
  rw [map_smul]
  apply le_trans _ (mul_le_mul_right (upper ha f g) ‖c‖ₑ)
  unfold pairedMass
  rw [← lintegral_const_mul _ (f := fun t => ‖A f t * g t‖ₑ) ((Lp.stronglyMeasurable (A f)).measurable.mul
    (Lp.stronglyMeasurable g).measurable).enorm]
  apply lintegral_mono_ae
  filter_upwards [Lp.coeFn_smul c (A f)] with t ht
  simp only [ht,Pi.smul_apply,smul_eq_mul,mul_assoc,enorm_mul,le_refl]

theorem zero_J (g : Lo) : J 0 g = 0 := by simpa using smul_le_J 0 0 g

theorem smul_J (c : ℂ) (f g : Lo) : J (c • f) g = ‖c‖ₑ * J f g := by
  by_cases h : c = 0
  · simp [h,zero_J]
  apply le_antisymm (smul_le_J _ _ _)
  have a := smul_le_J c⁻¹ (c • f) g
  rw [inv_smul_smul₀ h] at a
  apply (mul_le_mul_right a ‖c‖ₑ).trans
  rw [← mul_assoc,← enorm_mul,mul_inv_cancel₀ h,enorm_one,one_mul]
end Rearrange
end Beyond

end

/- Module JSandwich -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem layer_norm (g : Lo) (a : ℝ) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (distFn g s * a) = ‖g‖ₑ * ENNReal.ofReal a := by
  have eq := lintegral_eq_lintegral_meas_lt μ (f := fun u => ‖g u‖)
    (Eventually.of_forall fun u => norm_nonneg _) (Lp.memLp g).aestronglyMeasurable.norm.aemeasurable
  have e (s : ℝ) : ENNReal.ofReal (distFn g s) = μ (tail g s) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h (s : ℝ) : ENNReal.ofReal (distFn g s * a) = _ := ENNReal.ofReal_mul (show 0 ≤ distFn g s from measureReal_nonneg)
  simp only [h,e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← ofReal_norm,L1.norm_eq_integral_norm,
    ofReal_integral_eq_lintegral_ofReal ((Lp.memLp g).integrable le_rfl).norm
    (Eventually.of_forall fun _ => norm_nonneg _),eq]
  rfl

theorem lower_J (f g : Lo) : ‖g‖ₑ * ‖f‖ₑ ≤ J f g := by
  rw [← ofReal_norm f,← layer_norm,layers_J]
  apply lintegral_mono
  intro s
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ distFn g s := measureReal_nonneg
  rcases hn.eq_or_lt with e|e
  · simp [← e,H]
  obtain ⟨a,b,hab,he⟩ := attain f e
  have hb := decomp_bound hab (show (0:ℝ) ≤ 1 by norm_num)
  rw [height_one _ le_rfl,one_mul] at hb
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hb hn).trans (by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (dist_le _ _)) le_rfl)

theorem high_J (x : Hi) (g : Lo) : J (incl x) g ≤ ‖g‖ₑ * ‖x‖ₑ := by
  rw [← ofReal_norm x,← layer_norm,layers_J]
  have h : Decomp (incl x) 0 x := by
    filter_upwards [down_eq x,Lp.coeFn_zero ℂ 1 μ] with u hu hv
    change down x u = _
    rw [hu,hv,Pi.zero_apply,zero_add]
  apply lintegral_mono
  intro s
  apply ENNReal.ofReal_le_ofReal
  simpa only [norm_zero,zero_add] using decomp_bound h (show 0 ≤ distFn g s from measureReal_nonneg)
end Rearrange
end Beyond

end

/- Module ClosedJ -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem closed_J {v : ℕ → Lo} {f : Lo} (g : Lo) {a : ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 f)) (ha : ∀ᶠ n in atTop, J (v n) g ≤ a) : J f g ≤ a := by
  apply least
  intro A hA _
  obtain ⟨σ,hσ,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((A.continuous.tendsto _).comp hv)).exists_seq_tendsto_ae
  let w (n : ℕ) (u : ℝ) := ‖A (v (σ n)) u * g u‖ₑ
  have hm (n : ℕ) : AEMeasurable (w n) μ :=
    ((Lp.stronglyMeasurable _).measurable.mul (Lp.stronglyMeasurable _).measurable).enorm.aemeasurable
  apply le_trans _ ((lintegral_liminf_le' (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.frequently ?_)))
  · apply lintegral_mono_ae
    filter_upwards [h] with u hu
    exact ((hu.mul tendsto_const_nhds).enorm.liminf_eq).symm.le
  · filter_upwards [hσ.tendsto_atTop.eventually ha] with n hn
    exact (upper hA _ _).trans hn
end Rearrange
end Beyond

end

/- Module Lorentz -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

def domain (g : Lo) : Submodule ℂ Lo where
  carrier := {f | J f g < ∞}
  zero_mem' := by simp [zero_J]
  add_mem' := fun {x y} hx hy => (add_J x y g).trans_lt (ENNReal.add_lt_top.mpr ⟨hx,hy⟩)
  smul_mem' := fun c x hx => (smul_le_J c x g).trans_lt (ENNReal.mul_lt_top enorm_lt_top hx)

def Lambda (g : Lo) := ↥(domain g)
namespace Lambda
variable {g : Lo}

instance : AddCommGroup (Lambda g) := inferInstanceAs (AddCommGroup ↥(domain g))
instance : Module ℂ (Lambda g) := inferInstanceAs (Module ℂ ↥(domain g))
def raw (x : Lambda g) : domain g := x
def val : Lambda g →ₗ[ℂ] Lo := (domain g).subtype
theorem fin (x : Lambda g) : J (val x) g < ∞ := (raw x).property
theorem inj : Function.Injective (val (g := g)) := fun _ _ h => Subtype.ext h

instance : Norm (Lambda g) := ⟨fun x => (J (val x) g).toReal⟩
theorem norm_def (x : Lambda g) : ‖x‖ = (J (val x) g).toReal := rfl
theorem dominates (x : Lambda g) : ‖g‖ * ‖val x‖ ≤ ‖x‖ := by
  simpa [ENNReal.toReal_mul,← ofReal_norm,norm_def] using
    ENNReal.toReal_mono (fin x).ne (lower_J (val x) g)

variable [NeZero g]
theorem core (g : Lo) [NeZero g] : NormedSpace.Core ℂ (Lambda g) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c x := by
    simp [norm_def,smul_J,ENNReal.toReal_mul,← ofReal_norm]
  norm_triangle x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨fin x,fin y⟩).ne
      (add_J (val x) (val y) g)
    rw [ENNReal.toReal_add (fin x).ne (fin y).ne] at h
    simpa only [norm_def,map_add] using h
  norm_eq_zero_iff x := by
    constructor
    · intro h
      apply inj
      rw [map_zero]
      by_contra e
      exact (mul_pos (norm_pos_iff.mpr (NeZero.ne g)) (norm_pos_iff.mpr e)).not_ge
        ((dominates x).trans h.le)
    · rintro rfl
      simp [norm_def,zero_J]

instance : NormedAddCommGroup (Lambda g) := NormedAddCommGroup.ofCore (core g)
instance : NormedSpace ℂ (Lambda g) := NormedSpace.ofCore (core g)
end Lambda
end Rearrange
end Beyond

end

/- Module Pointwise -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem quantile_bound (x : Lo) {t : ℝ} (ht : 0 < t) :
    rearr x t ≤ ‖x‖ / t := by
  rw [le_div_iff₀ ht,mul_comm]
  have e : t * rearr x t ≤ H x t := by
    rw [height_eq x ht]
    exact le_add_of_nonneg_left (integral_nonneg fun u => le_max_right _ _)
  have hu : Decomp x x 0 := by
    filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with u hu
    rw [hu,Pi.zero_apply,add_zero]
  exact e.trans (by simpa using decomp_bound hu ht.le)

theorem quantile_mono {f h : Lo} (hfh : ∀ᵐ u ∂μ, ‖f u‖ ≤ ‖h u‖) (t : ℝ) :
    rearr f t ≤ rearr h t := by
  by_cases ht : 0 < t
  · have hu := cut_bound h ht (le_refl (rearr h t))
    rw [rearr,ite_eq_left ht]
    apply csInf_le ⟨0,fun _ h => h.1⟩
    refine ⟨nonneg h t,le_trans ?_ hu⟩
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hfh] with u he
    exact fun a => lt_of_lt_of_le a he
  · simp [rearr,ht]

theorem quantile_zero {v : ℕ → Lo} (hv : Tendsto (fun n => ‖v n‖) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => rearr (v n) t) atTop (𝓝 0) := by
  by_cases ht : 0 < t
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hv.div_const t)
        (fun n => nonneg (v n) t) (fun n => quantile_bound (v n) ht)
  · simp [rearr,ht]
end Rearrange
end Beyond

end

/- Module LorentzBanach -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Lambda
variable {g : Lo} [NeZero g]

def embed (g : Lo) [NeZero g] : Lambda g →L[ℂ] Lo :=
  (val (g := g)).mkContinuous ‖g‖⁻¹ fun x => by
    rw [le_inv_mul_iff₀ (norm_pos_iff.mpr (NeZero.ne g))]
    exact dominates x

omit [NeZero g] in
theorem of_norm (x : Lambda g) : ENNReal.ofReal ‖x‖ = J (val x) g :=
  ENNReal.ofReal_toReal (fin x).ne

instance : CompleteSpace (Lambda g) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro v hv
  have hc : CauchySeq (fun n => val (v n)) := by
    unfold CauchySeq
    have e := Cauchy.map hv (embed g).uniformContinuous
    unfold CauchySeq at hv
    rw [Filter.map_map] at e
    exact e
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, J (val (v n)-f) g ≤ ENNReal.ofReal ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    apply closed_J g ((tendsto_const_nhds (x := val (v n))).sub hf)
    filter_upwards [eventually_ge_atTop N] with m hm
    have e := hN n hn m hm
    rw [dist_eq_norm] at e
    rw [← map_sub,← of_norm]
    exact ENNReal.ofReal_le_ofReal e.le
  obtain ⟨n,hn⟩ := (hb 1 zero_lt_one).exists
  have hd : val (v n) - f ∈ domain g := hn.trans_lt ENNReal.ofReal_lt_top
  have h : f ∈ domain g := by
    have e : val (v n) ∈ domain g := (raw (v n)).property
    simpa only [sub_sub_cancel] using (domain g).sub_mem e hd
  let y : Lambda g := (⟨f,h⟩ : domain g)
  refine ⟨y,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hb (ε/2) (half_pos hε)] with i hi
  rw [dist_eq_norm,norm_def,map_sub]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hi).trans_lt (half_lt_self hε)

end Lambda
end Rearrange
end Beyond

end

/- Module LorentzFull -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 125000

namespace Rearrange
open Set Band

namespace Lambda
variable {g : Lo} [NeZero g]

def liftHi (g : Lo) [NeZero g] : Hi →L[ℂ] Lambda g :=
  let i : Hi →ₗ[ℂ] Lambda g := {
    toFun := fun x => (⟨incl x,(high_J x g).trans_lt
      (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)⟩ : domain g)
    map_add' := fun x y => inj (map_add incl x y)
    map_smul' := fun c x => inj (map_smul incl c x) }
  i.mkContinuous ‖g‖ fun x => by
    change (J (incl x) g).toReal ≤ _
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]
    exact high_J x g

def fully (g : Lo) [NeZero g] : Fully (Lambda g) where
  j := embed g
  inj := inj
  i := liftHi g
  represent := down_eq
  full := by
    intro x f h
    have e := mono_J h g
    exact ⟨(⟨f,e.trans_lt (fin x)⟩ : domain g),rfl,ENNReal.toReal_mono (fin x).ne e⟩

theorem test_weight (g : Lo) [NeZero g] : Associate.isTest (fully g).symmetric g 1 := by
  apply (bound_iff (fully g) _ zero_le_one).mpr
  intro x
  rw [one_mul,of_norm]
  exact le_rfl

end Lambda
end Rearrange
end Beyond

end

/- Module LorentzOrder -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem order_J (g : Lo) (v : ℕ → Lo) (hv : J (v 0) g < ∞)
    (h : ∀ᵐ u ∂μ, Antitone (fun n => ‖v n u‖) ∧
      Tendsto (fun n => ‖v n u‖) atTop (𝓝 0)) :
    Tendsto (fun n => J (v n) g) atTop (𝓝 0) := by
  have hb (n : ℕ) : ∀ᵐ u ∂μ, ‖v n u‖ ≤ ‖v 0 u‖ := h.mono fun _ hh => hh.1 (Nat.zero_le n)
  have hl : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    have a := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n u => ‖v n u‖) (f := fun _ => 0) (fun u => ‖v 0 u‖)
      (fun n => (Lp.memLp (v n)).aestronglyMeasurable.norm) ((Lp.memLp _).integrable le_rfl).norm
      (fun n => by simpa only [norm_norm] using hb n) (h.mono fun _ hh => hh.2)
    simpa only [L1.norm_eq_integral_norm,integral_zero] using a
  let w (n : ℕ) (t : ℝ) := ENNReal.ofReal (rearr (v n) t) * ENNReal.ofReal (rearr g t)
  have ht (t : ℝ) : Tendsto (fun n => w n t) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,zero_mul] using
      ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (rearr g t))
        (ENNReal.tendsto_ofReal (quantile_zero hl t)) (.inr ENNReal.ofReal_ne_top)
  have he := tendsto_lintegral_of_dominated_convergence (μ := volume) (F := w)
    (f := fun _ => 0) (w 0)
    (fun n => (measurable _).ennreal_ofReal.mul (measurable _).ennreal_ofReal)
    (fun n => Eventually.of_forall fun t => mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (quantile_mono (hb n) t)) _) hv.ne (Eventually.of_forall ht)
  rw [lintegral_zero] at he
  exact he

theorem Lambda.order (g : Lo) [NeZero g] : (fully g).symmetric.OrderContinuous := by
  intro v h
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (order_J g (fun n => val (v n)) (fin _) h)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [ENNReal.toReal_zero] at he
  exact he
end Rearrange
end Beyond

end

/- Module PairJ -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
theorem finite_J {f g : Lo} (h : J f g < ∞) : FinitePair f g := by
  by_cases e : g = 0
  · subst g
    have he (v : Lo) : (fun t => v t * (0:Lo) t) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 1 μ] with t ht
      rw [ht,Pi.zero_apply,mul_zero]
    refine ⟨fun A _ => (integrable_zero _ _ _).congr (he (A f)).symm,0,?_⟩
    rintro _ ⟨A,_,rfl⟩
    rw [value,integral_congr_ae (he (A f)),integral_zero,Complex.zero_re]
  let _ : NeZero g := ⟨e⟩
  obtain ⟨φ,hφ,_⟩ := exists_form _ (Lambda.test_weight g)
  exact (Lambda.fully g).symmetric.scale.finite_pair hφ (⟨f,h⟩ : domain g)

theorem tight_J {f g : Lo} (h : J f g < ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ A, Good A → ‖A f‖ < δ → ‖value f g A‖ < ε :=
  automatic (finite_J h) he

theorem separation (W : Tower) {f g : Lo} (hf : f ≠ 0) (hg : g ≠ 0) (h : J f g < ∞) :
    ∃ q : ℂ[X], 0 < (value f g (aeval W.lo (X^2 * q))).re := by
  let _ : NeZero g := ⟨hg⟩
  let D := (Lambda.fully g).symmetric
  let x : Lambda g := (⟨f,h⟩ : domain g)
  have hx : x ≠ 0 := fun he => hf (show D.j x = 0 by rw [he,map_zero])
  obtain ⟨y,hy⟩ := (associate_iff D g).mp ⟨_,Lambda.test_weight g⟩
  have hny : y ≠ 0 := fun e => hg (hy.symm.trans (by rw [e,map_zero]))
  obtain ⟨R,hr,_⟩ := D.scale.lift_limit W
  let m := D.scale.integral_model (pairing D) (j D) (inj D) (rep D)
  obtain ⟨q,hq⟩ := D.scale.tests (W := W) hr _ m x hx y hny
  refine ⟨q,?_⟩
  have e := (rep D y ((aeval R (X^2*q)) x)).2
  rw [D.scale.poly hr _ x,hy] at e
  exact lt_of_lt_of_eq hq (congrArg Complex.re e)
end Rearrange
end Beyond

end

/- Module UniformJ -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem uniform_J {f g : Lo} (h : J f g < ∞) {P : ℕ → Op Lo}
    (a : ∀ n, ball (P n)) (b : Tendsto (fun n => P n f) atTop (𝓝 f)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ A, ball A → ‖value (f-P n f) g A‖ < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := tight_J h hε
  have ht : Tendsto (fun n => ‖f - P n f‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := f)).sub b).norm
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  rintro A ⟨ha,B,hl,hB⟩
  obtain ⟨hp,Q,he,hQ⟩ := a n
  have bd {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
      {C Z : Op G} (hc : ‖C‖ ≤ 1) (hz : ‖Z‖ ≤ 1) : ‖C-C*Z‖ ≤ 2 := by
    have hcz := (norm_mul_le C Z).trans (mul_le_mul hc hz (norm_nonneg _) zero_le_one)
    exact (norm_sub_le _ _).trans (by linarith)
  have hu : (A - A * P n) f = A (f - P n f) := by rw [map_sub]; rfl
  have hv := hb _ ⟨bd ha hp,B-B*Q,hl.sub (compose_link hl he),bd hB hQ⟩
    (by rw [hu]; exact (A.le_opNorm _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hn))
  rw [value,hu] at hv
  exact hv

open Reverse
theorem transpose_J {f g : Lo} (h : J f g < ∞) :
    value f g common.lo = ∫ t, f t * mirror.lo g t ∂μ := by
  apply extend_pair (finite_J h)
    ⟨common.nlo.trans (by norm_num),common.hi,common.link,common.nhi.trans (by norm_num)⟩
    common.link (fun x => paired common mirror x g)
  have h₁ : J (mirror.lo g) f < ∞ :=
    (mono_J (ball_major ⟨mirror.nlo,mirror.hi,mirror.link,mirror.nhi⟩ g) f).trans_lt
      (by rwa [flip_J])
  rw [flip_J] at h₁
  exact ⟨((Lp.stronglyMeasurable _).mul (Lp.stronglyMeasurable _)).aestronglyMeasurable,
    (hardy _ _).trans_lt h₁⟩
end Rearrange
end Beyond

end

/- Module LogWeight -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
def L (t : ℝ) := 2 - log t
def f (t : ℝ) := 1 / (√t * √(L t))
def g (t : ℝ) := 1 / (√t * L t)
def k (t : ℝ) := 1 / √t

theorem window : μ = volume.restrict (Ioo (0:ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

theorem large {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 2 ≤ L t :=
  by unfold L; linarith [log_nonpos ht.1.le ht.2]

theorem Lpos {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < L t :=
  lt_of_lt_of_le (by norm_num) (large ht)

theorem derivL {x : ℝ} (hx : 0 < x) : HasDerivAt L (-x⁻¹) x :=
  (Real.hasDerivAt_log hx.ne').const_sub _

theorem anti {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) (h : x ≤ y) :
    f y ≤ f x ∧ g y ≤ g x := by
  have ax := hx.1
  have ay := hy.1
  have lx := Lpos hx
  have ly := Lpos hy
  have hm : MonotoneOn (fun u => √u * L u) (Ioc (0:ℝ) 1) := by
    have hd (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
        HasDerivAt (fun v => √v * L v) ((L u - 2) / (2 * √u)) u := by
      have hp := hu.1
      have hs := Real.sqrt_pos.mpr hp
      convert (Real.hasDerivAt_sqrt hp.ne').mul (derivL hp) using 1
      field_simp
      nlinarith [Real.sq_sqrt hp.le]
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have e := interior_subset hu
    rw [(hd u e).deriv]
    exact div_nonneg (sub_nonneg.mpr (large e)) (by positivity)
  have hb := hm hx hy h
  have hv : x * L x ≤ y * L y := by
    have he := mul_le_mul (sqrt_le_sqrt h) hb (by positivity) (by positivity)
    simpa only [← mul_assoc,mul_self_sqrt ax.le,mul_self_sqrt ay.le] using he
  have he := sqrt_le_sqrt hv
  rw [Real.sqrt_mul ax.le,Real.sqrt_mul ay.le] at he
  exact ⟨one_div_le_one_div_of_le (by positivity) he,one_div_le_one_div_of_le (by positivity) hb⟩
end Example
end Rearrange
end Beyond

end

/- Module LogIntegral -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
def primitive (x : ℝ) := if 0 < x then 2 / √(L x) else 0

theorem growthL : Tendsto L (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (2-b)] with x hx
  unfold L
  linarith

theorem derivP {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    HasDerivAt primitive (f x * g x) x := by
  have hp := hx.1
  have hl := Lpos hx
  have hs := Real.sqrt_pos.mpr hl
  have ht := Real.sqrt_pos.mpr hp
  have hi : HasDerivAt (fun t => 2 / √(L t)) (f x * g x) x := by
    convert (hasDerivAt_const x (2:ℝ)).div ((derivL hp).sqrt hl.ne') hs.ne' using 1
    unfold f g
    field_simp
    simp only [sq_sqrt hp.le,sq_sqrt hl.le]
    ring
  apply hi.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with t ht'
  exact ite_eq_left ht'

theorem product :
    Integrable (fun t => f t * g t) μ ∧ (∫ t, f t * g t ∂μ) = √2 := by
  have hc : ContinuousOn primitive (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x
      apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
      apply continuousWithinAt_Ioi_iff_Ici.mp
      have he := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp growthL)
      rw [ContinuousWithinAt,show primitive 0 = 0 by simp [primitive]]
      exact he.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht;exact (ite_eq_left ht).symm)
    exact (derivP ⟨e,hx.2⟩).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := derivP (Ioo_subset_Ioc_self hx)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (by
    intro x hx
    have hl := Lpos (Ioo_subset_Ioc_self hx)
    unfold f g
    positivity)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi'
  rw [show μ = volume.restrict (Ioc (0:ℝ) 1) from Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,he]
  simp [primitive,L]
end Example
end Rearrange
end Beyond

end

/- Module LogMembers -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
theorem ae_window : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 := by
  rw [window]; exact ae_restrict_mem measurableSet_Ioo

theorem model_k {t : ℝ} (ht : 0 < t) :
    IntegrableOn k (Ioo 0 t) ∧ (∫ x in Ioo 0 t, k x) = 2 * √t := by
  have he : k =ᵐ[volume.restrict (Ioo 0 t)] (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [k,Real.rpow_neg hx.1.le,one_div,Real.sqrt_eq_rpow]
  rw [IntegrableOn,integrable_congr he,integral_congr_ae he]
  have hp : -1 < -(1 / 2 : ℝ) := by norm_num
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp),?_⟩
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := t)),← intervalIntegral.integral_of_le ht.le,integral_rpow (.inl hp),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.zero_rpow (by norm_num),Real.sqrt_eq_rpow]
  ring

theorem mf : Measurable f := by unfold f L;fun_prop
theorem mg : Measurable g := by unfold g L;fun_prop

theorem fpos {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : 0 < f x := by
  have h := hx.1
  have hl := Lpos hx
  unfold f
  positivity

theorem gpos {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : 0 < g x := by
  have h := hx.1
  have hl := Lpos hx
  unfold g
  positivity

theorem cap {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : f x ≤ k x ∧ g x ≤ k x := by
  have h := hx.1
  have hl : 1 ≤ L x := by linarith [large hx]
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_one] at hs
  exact ⟨one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hs),
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hl)⟩

theorem ik : Integrable k μ := by rw [window]; exact (model_k zero_lt_one).1

theorem fi : Integrable f μ := ik.mono' mf.aestronglyMeasurable (by
  filter_upwards [ae_window] with x hx
  have h := Ioo_subset_Ioc_self hx
  rw [Real.norm_of_nonneg (fpos h).le];exact (cap h).1)

theorem gi : Integrable g μ := ik.mono' mg.aestronglyMeasurable (by
  filter_upwards [ae_window] with x hx
  have h := Ioo_subset_Ioc_self hx
  rw [Real.norm_of_nonneg (gpos h).le];exact (cap h).2)
end Example
end Rearrange
end Beyond

end

/- Module LogRearr -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
def asLo {v : ℝ → ℝ} (h : Integrable v μ) : Lo :=
  (memLp_one_iff_integrable.mpr (h.ofReal (𝕜 := ℂ))).toLp _

theorem asLo_ae {v : ℝ → ℝ} (h : Integrable v μ) :
    ∀ᵐ x ∂μ, asLo h x = (v x : ℂ) := MemLp.coeFn_toLp _

theorem length {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : μ.real (Ioo 0 t) = t := by
  rw [window,measureReal_restrict_apply measurableSet_Ioo,inter_eq_left.mpr
    (Ioo_subset_Ioo_right ht.2),Real.volume_real_Ioo,sub_zero,max_eq_left ht.1.le]

theorem identify {v : ℝ → ℝ} (h : Integrable v μ)
    (hv : ∀ x ∈ Ioc (0:ℝ) 1, 0 < v x) (ha : AntitoneOn v (Ioc 0 1))
    (hc : ∀ x ∈ Ioo (0:ℝ) 1, ContinuousAt v x) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    rearr (asLo h) t = v t := by
  have e := Ioo_subset_Ioc_self ht
  have hh : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 ∧ ‖asLo h x‖ = v x := by
    filter_upwards [ae_window,asLo_ae h] with x hx he
    have h' := Ioo_subset_Ioc_self hx
    exact ⟨h',by rw [he,Complex.norm_of_nonneg (hv x h').le]⟩
  apply le_antisymm
  · rw [rearr,ite_eq_left ht.1]
    apply csInf_le ⟨0,fun _ h => h.1⟩
    refine ⟨(hv _ e).le,?_⟩
    have hm : tail (asLo h) (v t) ≤ᵐ[μ] Ioo 0 t := by
      filter_upwards [hh] with x hx
      intro hu
      exact ⟨hx.1.1,lt_of_not_ge fun a =>
        (show v t < ‖asLo h x‖ from hu).not_ge (hx.2.le.trans (ha e hx.1 a))⟩
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hm)).trans (length e).le
  · by_contra! he
    have hi := (hc _ ht).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))
    obtain ⟨y,hy,hy',hyt⟩ := ((hi.eventually_const_lt he).and
      ((eventually_lt_nhds ht.2).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    have hy₁ : y ∈ Ioc (0:ℝ) 1 := ⟨ht.1.trans hyt,hy'.le⟩
    have hm : Ioo 0 y ≤ᵐ[μ] tail (asLo h) (rearr (asLo h) t) := by
      filter_upwards [hh] with x hx
      intro hu
      exact hy.trans_le ((ha hx.1 hy₁ hu.2.le).trans hx.2.ge)
    exact (show t < y from hyt).not_ge ((length hy₁).ge.trans
      ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hm)).trans
        (cut_bound _ ht.1 le_rfl)))
end Example
end Rearrange
end Beyond

end

/- Module LogJ -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
theorem rf {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : rearr (asLo fi) t = f t := by
  apply identify fi (fun _ h => fpos h) (fun _ hx _ hy e => (anti hx hy e).1) _ ht
  intro x hx
  have h := hx.1
  have l := Lpos (Ioo_subset_Ioc_self hx)
  exact continuousAt_const.div ((Real.continuous_sqrt.continuousAt).mul
    (derivL h).continuousAt.sqrt) (by positivity)

theorem rg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : rearr (asLo gi) t = g t := by
  apply identify gi (fun _ h => gpos h) (fun _ hx _ hy e => (anti hx hy e).2) _ ht
  intro x hx
  have h := hx.1
  have l := Lpos (Ioo_subset_Ioc_self hx)
  exact continuousAt_const.div ((Real.continuous_sqrt.continuousAt).mul
    (derivL h).continuousAt) (by positivity)

theorem outside (v : Lo) {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : rearr v t = 0 := by
  by_cases h : 0 < t
  · have he : 1 ≤ t := le_of_not_gt fun a => ht ⟨h,a⟩
    apply le_antisymm _ (nonneg _ _)
    rw [rearr,ite_eq_left h]
    exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨le_rfl,(dist_le _ _).trans he⟩
  simp [rearr,h]

theorem exact_J : J (asLo fi) (asLo gi) = ENNReal.ofReal (√2) := by
  rw [← product.2,ofReal_integral_eq_lintegral_ofReal product.1
    (ae_window.mono fun _ h => mul_nonneg (fpos (Ioo_subset_Ioc_self h)).le
      (gpos (Ioo_subset_Ioc_self h)).le),window,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem h,rf h,rg h,ENNReal.ofReal_mul (fpos (Ioo_subset_Ioc_self h)).le]
  · rw [indicator_of_notMem h,outside _ h,ENNReal.ofReal_zero,zero_mul]

theorem weight : 1/2 ≤ ‖asLo gi‖ := by
  have h : (∫ _ : ℝ, (1/2:ℝ) ∂μ) ≤ ∫ x, ‖asLo gi x‖ ∂μ := by
    apply integral_mono_ae (integrable_const _) ((Lp.memLp _).integrable le_rfl).norm
    filter_upwards [ae_window,asLo_ae gi] with x hx he
    have ha := Ioo_subset_Ioc_self hx
    rw [he,Complex.norm_of_nonneg (gpos ha).le]
    exact le_trans (show 1/2 ≤ g 1 by simp [g,L]) (anti ha ⟨zero_lt_one,le_rfl⟩ ha.2).2
  rw [L1.norm_eq_integral_norm]
  simpa [μ,Measure.real] using h

instance : NeZero (asLo gi) := ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) weight)⟩
theorem member : asLo fi ∈ domain (asLo gi) :=
  exact_J.trans_lt ENNReal.ofReal_lt_top
end Example
end Rearrange
end Beyond

end

/- Module Divergent -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
theorem divergent {v F : ℝ → ℝ} (h : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivAt F (v x) x)
    (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ v x) (hl : Tendsto F (𝓝[>] 0) atBot) :
    ¬ Integrable v μ := by
  intro hi
  obtain ⟨a,ha,hb,hc⟩ := ((hl.eventually_lt_atBot (F 1 - ∫ x, v x ∂μ)).and
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  have e : Icc a 1 ⊆ Ioc (0:ℝ) 1 := fun _ hx => ⟨lt_of_lt_of_le hc hx.1,hx.2⟩
  have he := setIntegral_le_integral (s := Ioc a 1) hi
    (ae_window.mono fun x hx => hp x (Ioo_subset_Ioc_self hx))
  have hu : μ.restrict (Ioc a 1) = volume.restrict (Ioc a 1) :=
    Measure.restrict_restrict_of_subset ((Ioc_subset_Icc_self.trans e).trans Ioc_subset_Icc_self)
  have ht := hi.integrableOn (s := Ioc a 1)
  rw [IntegrableOn,hu] at ht
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le
    (fun x hx => (h x (e hx)).continuousAt.continuousWithinAt)
    (fun x hx => h x (e (Ioo_subset_Icc_self hx)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr ht)
  rw [hu,← intervalIntegral.integral_of_le hb.le,eq] at he
  linarith

theorem not_square : ¬ MemLp (asLo fi : ℝ → ℂ) 2 μ := by
  intro h
  have hi : Integrable (fun t => f t ^ 2) μ := by
    have e : MemLp (asLo fi : ℝ → ℂ) ↑(2:ℕ) μ := by norm_num; exact h
    apply (e.integrable_norm_pow (by norm_num)).congr
    filter_upwards [ae_window,asLo_ae fi] with t ht he
    rw [he,Complex.norm_of_nonneg (fpos (Ioo_subset_Ioc_self ht)).le]
  apply divergent (F := fun t => -log (L t)) _ (fun _ _ => sq_nonneg _)
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp growthL)) hi
  intro t ht
  have hv := Lpos ht
  have hp := ht.1
  convert ((derivL hp).log hv.ne').neg using 1
  rw [f,div_pow,one_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hv.le]
  field_simp

theorem not_inv : ¬ Integrable (fun t : ℝ => t⁻¹) μ :=
  divergent (F := log) (fun _ h => Real.hasDerivAt_log h.1.ne')
    (fun _ h => inv_nonneg.mpr h.1.le) Real.tendsto_log_nhdsGT_zero
end Example
end Rearrange
end Beyond

end

/- Module LogPower -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
theorem slower {δ t : ℝ} (hd : 0 < δ) (ht : t ∈ Ioc (0:ℝ) 1) :
    t ^ δ * L t ≤ 2 + 1 / δ := by
  have h := log_le_rpow_div (inv_nonneg.mpr ht.1.le) hd
  rw [log_inv,inv_rpow ht.1.le] at h
  have hp := rpow_pos_of_pos ht.1 δ
  have hl := mul_le_mul_of_nonneg_left h hp.le
  rw [← mul_div_assoc,mul_inv_cancel₀ hp.ne'] at hl
  unfold L
  nlinarith [rpow_le_one ht.1.le ht.2 hd.le]

theorem above {q : ℝ} (hq : 2 < q) :
    ¬ MemLp (asLo gi : ℝ → ℂ) (ENNReal.ofReal q) μ := by
  intro hm
  have hp : 0 < q := by linarith
  let d := 1/2 - 1/q
  have hd : 0 < d := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hq)
  let C := 2 + 1/d
  have hc : 0 < C := by unfold C;positivity
  have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  apply not_inv
  apply (hi.const_mul (C ^ q)).mono' (by fun_prop)
  filter_upwards [ae_window,asLo_ae gi] with t ht he
  have h := Ioo_subset_Ioc_self ht
  have ht' := h.1
  have hl := Lpos h
  have b : t ^ (-(1/q)) ≤ C * g t := by
    rw [rpow_neg ht'.le,g,← mul_div_assoc,mul_one,inv_le_iff_one_le_mul₀
      (rpow_pos_of_pos ht' _)]
    rw [mul_comm,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,Real.sqrt_eq_rpow,
      show (1:ℝ)/2 = 1/q + d by unfold d;ring,rpow_add ht',mul_assoc]
    exact mul_le_mul_of_nonneg_left (slower hd h) (by positivity)
  have e := Real.rpow_le_rpow (Real.rpow_nonneg ht'.le _) b hp.le
  rw [← rpow_mul ht'.le,show -(1/q)*q = -1 by field_simp,Real.rpow_neg_one,
    Real.mul_rpow hc.le (gpos h).le] at e
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ht'.le),he,Complex.norm_of_nonneg (gpos h).le]
  exact e
end Example
end Rearrange
end Beyond

end

/- Module Fundamental -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

namespace Example
open Real
def phi (t : ℝ) := H (asLo gi) t

theorem phi_eq {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    phi t = ∫ x in Ioo 0 t, g x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact rg (Ioo_subset_Ioo_right ht.2 hx)

theorem bounds {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    √t / L t ≤ phi t ∧ phi t ≤ 2 * (√t / L t) := by
  have h := ht.1
  have hl := Lpos ht
  have hs := Real.sqrt_pos.mpr h
  have ii : IntegrableOn g (Ioo 0 t) :=
    (show IntegrableOn g (Ioo 0 1) from by rw [IntegrableOn,← window]; exact gi).mono_set (Ioo_subset_Ioo_right ht.2)
  rw [phi_eq ht]
  constructor
  · have hu : (∫ _ in Ioo 0 t, g t) ≤ ∫ x in Ioo 0 t, g x := by
      apply integral_mono_ae (integrable_const (g t)) ii
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (anti ⟨hx.1,hx.2.le.trans ht.2⟩ ht hx.2.le).2
    rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left h.le,smul_eq_mul] at hu
    apply le_trans _ hu
    rw [g]
    field_simp
    exact (Real.sq_sqrt h.le).le
  · have hu : (∫ x in Ioo 0 t, g x) ≤ ∫ x in Ioo 0 t, k x / L t := by
      apply integral_mono_ae ii ((model_k h).1.div_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx' := hx.1
      have hxL : L t ≤ L x := sub_le_sub_left (log_le_log hx.1 hx.2.le) _
      rw [g,k,div_div]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [integral_div,(model_k h).2,mul_div_assoc] at hu
    exact hu
end Example
end Rearrange
end Beyond

end

/- Module NoPower -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 3000000

namespace Rearrange
open Set Band

namespace Example
open Real
theorem power_obstruction (L phi : ℝ → ℝ)
    (growthL : Tendsto L (𝓝[>] 0) atTop)
    (Lpos : ∀ {t : ℝ}, t ∈ Ioc (0:ℝ) 1 → 0 < L t)
    (bounds : ∀ {t : ℝ}, t ∈ Ioc (0:ℝ) 1 →
      √t / L t ≤ phi t ∧ phi t ≤ 2 * (√t / L t))
    (slower : ∀ {δ t : ℝ}, 0 < δ → t ∈ Ioc (0:ℝ) 1 → t ^ δ * L t ≤ 2 + 1 / δ)
    (r : ℝ) :
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ t ∈ Ioc (0:ℝ) 1, a * t ^ r ≤ phi t ∧ phi t ≤ b * t ^ r := by
  rintro ⟨a,b,ha,hb,h⟩
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht he
      exact ⟨ht,he.le⟩
  rcases le_or_gt r (1/2) with hr|hr
  · obtain ⟨t,h₁,h₂⟩ := (ht.and (growthL.eventually_gt_atTop (2/a))).exists
    have hp := h₁.1
    have hs := Real.sqrt_pos.mpr hp
    have hl := Lpos h₁
    have e : √t ≤ t ^ r := (sqrt_eq_rpow _).le.trans
      (rpow_le_rpow_of_exponent_ge hp h₁.2 hr)
    have hi := (mul_le_mul_of_nonneg_left e ha.le).trans
      ((h _ h₁).1.trans (bounds h₁).2)
    rw [← mul_div_assoc,le_div_iff₀ hl,mul_right_comm] at hi
    exact (not_lt_of_ge (le_of_mul_le_mul_right hi hs)) (by
      rw [div_lt_iff₀ ha,mul_comm] at h₂; exact h₂)
  let d := (r-1/2)/2
  have hd : 0 < d := by unfold d;linarith
  have he : Tendsto (fun t : ℝ => t ^ d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow hd.ne'] using
      ((continuous_rpow_const hd.le).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hv : Tendsto (fun t : ℝ => b * t ^ d * (2 + 1/d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (he.const_mul b).mul_const (2+1/d)
  obtain ⟨t,ht,hu⟩ := (ht.and (hv.eventually_lt_const zero_lt_one)).exists
  have hp := ht.1
  have hs := Real.sqrt_pos.mpr hp
  have hl := Lpos ht
  have hi := (bounds ht).1.trans (h t ht).2
  rw [div_le_iff₀ hl,show r = 1/2 + d + d by unfold d;ring,rpow_add hp,rpow_add hp,← sqrt_eq_rpow] at hi
  have hz := (mul_le_mul_of_nonneg_left (slower hd ht)
    (show 0 ≤ b * t ^ d by positivity)).trans_lt hu
  have e : b * (√t * t ^ d * t ^ d) * L t = √t * (b * t ^ d * (t ^ d * L t)) := by
    ring
  rw [e] at hi
  exact (mul_lt_of_lt_one_right hs hz).not_ge hi

theorem no_power (r : ℝ) :
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ t ∈ Ioc (0:ℝ) 1, a * t ^ r ≤ phi t ∧ phi t ≤ b * t ^ r :=
  power_obstruction L phi growthL Lpos bounds slower r
end Example
end Rearrange
end Beyond

end

/- Module Indicator -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem indicator_value (g v : Lo) {s : Set ℝ}
    (h : ∀ᵐ t ∂μ, ‖v t‖ = s.indicator (fun _ => (1:ℝ)) t) :
    J v g = ENNReal.ofReal (H g (μ.real s)) := by
  rw [flip_J,layers_J]
  let a := ENNReal.ofReal (H g (μ.real s))
  have he : (fun u => ENNReal.ofReal (H g (distFn v u))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (Ioo (0:ℝ) 1).indicator (fun _ => a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    by_cases e : u < 1
    · have hz : tail v u =ᵐ[μ] s := by
        filter_upwards [h] with t ht
        change (u < ‖v t‖) = (t ∈ s)
        by_cases b : t ∈ s <;> simp [ht,b,e,hu.not_gt]
      rw [indicator_of_mem (show u ∈ Ioo (0:ℝ) 1 from ⟨hu,e⟩),distFn,Measure.real,measure_congr hz]
      rfl
    · have hz : μ (tail v u) = 0 := by
        apply measure_mono_null_ae _ (measure_empty (μ := μ))
        filter_upwards [h] with t ht
        change (u < ‖v t‖) → t ∈ (∅ : Set ℝ)
        by_cases b : t ∈ s <;> simp [ht,b,e,hu.not_gt]
      rw [indicator_of_notMem (show u ∉ Ioo (0:ℝ) 1 from fun a => e a.2)]
      simp [distFn,Measure.real,hz,H]
  rw [lintegral_congr_ae he,lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  simp [a,Real.volume_Ioo]
end Rearrange
end Beyond

end

/- Module GraphLimit -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
theorem limit_bound {w : ℕ → Space X.symmetric} {g : Lo} {φ : E →L[ℂ] ℂ}
    (hw : Tendsto (fun n => j X.symmetric (w n)) atTop (𝓝 g))
    (hφ : Tendsto (fun n => test X.symmetric (w n)) atTop (𝓝 φ)) :
    isTest X.symmetric g ‖φ‖ := by
  refine ⟨norm_nonneg _,?_⟩
  intro x
  have h (ε : ℝ) (he : 0 < ε) : Integrable (fun t => X.j x t * g t) μ ∧
      (∫ t, ‖X.j x t * g t‖ ∂μ) ≤ ‖φ‖ * ‖x‖ + ε := by
    apply (mass_iff _ _ (by positivity)).mp
    apply (hardy _ _).trans
    rw [flip_J]
    apply closed_J _ hw
    filter_upwards [(hφ.norm.mul_const ‖x‖).eventually_lt_const
      (lt_add_of_pos_right (‖φ‖ * ‖x‖) he)] with n hn
    rw [flip_J]
    exact (dual_estimate X _ _).trans (ENNReal.ofReal_le_ofReal hn.le)
  exact ⟨(h _ zero_lt_one).1,le_of_forall_pos_le_add fun ε he => (h ε he).2⟩

theorem graph_closed : IsClosed (graph X.symmetric : Set (Lo × (E →L[ℂ] ℂ))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro p a hp ha
  let D := X.symmetric
  let w (n : ℕ) : Space D := (⟨p n,hp n⟩ : graph D)
  have hw : Tendsto (fun n => j D (w n)) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp ha
  have ht : Tendsto (fun n => test D (w n)) atTop (𝓝 a.2) := (continuous_snd.tendsto a).comp ha
  intro x
  have h := (limit_bound X hw ht).2 x
  refine ⟨h.1,?_⟩
  have hm : Tendsto (fun n => test D (w n) x) atTop (𝓝 (a.2 x)) :=
    ((ContinuousLinearMap.apply ℂ ℂ x).continuous.tendsto _).comp ht
  apply tendsto_nhds_unique hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv := (ht.sub (tendsto_const_nhds (x := a.2))).norm.mul_const ‖x‖
  rw [sub_self,norm_zero,zero_mul] at hv
  filter_upwards [hv.eventually_lt_const hε] with n hn
  have hl := limit_bound X (w := fun i => w n - w i) (g := j D (w n) - a.1)
    (φ := test D (w n) - a.2)
    (by simp only [map_sub];exact tendsto_const_nhds.sub hw)
    (by simp only [map_sub];exact tendsto_const_nhds.sub ht)
  have b := (norm_integral_le_integral_norm _).trans ((hl.2 x).2)
  have he : (fun u => D.scale.j x u * (j D (w n) - a.1) u) =ᵐ[μ]
      (fun u => D.scale.j x u * j D (w n) u - D.scale.j x u * a.1 u) := by
    filter_upwards [Lp.coeFn_sub (j D (w n)) a.1] with t he
    rw [he,Pi.sub_apply,mul_sub]
  change ‖∫ u, D.scale.j x u * (j D (w n) - a.1) u ∂μ‖ ≤ _ at b
  rw [integral_congr_ae he,integral_sub (rep D (w n) x).1 (show Integrable (fun u => D.scale.j x u * a.1 u) μ from h.1),← (rep D _ x).2] at b
  rw [dist_eq_norm]
  exact b.trans_lt hn
end Rearrange
end Beyond

end

/- Module DualSeries -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
theorem graph_complete : CompleteSpace (Space X.symmetric) := by
  let _ : IsClosed (graph X.symmetric : Set (Lo × (E →L[ℂ] ℂ))) := graph_closed X
  exact IsClosed.completeSpace_coe (s := (graph X.symmetric : Set (Lo × (E →L[ℂ] ℂ))))

theorem dual_contraction {T : Op E} {C : Op Lo} {V : Op (Space X.symmetric)}
    (bt : ‖T‖ ≤ 1) (bc : ‖C‖ ≤ 1) (hv : ∀ y, j X.symmetric (V y) = C (j X.symmetric y))
    (e : ∀ x y, pairing X.symmetric (T x) y = pairing X.symmetric x (V y)) : ‖V‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro y
  have he : test X.symmetric (V y) = (test X.symmetric y).comp T :=
    ContinuousLinearMap.ext fun x => (e x y).symm
  rw [one_mul]
  change max ‖j X.symmetric (V y)‖ ‖test X.symmetric (V y)‖ ≤
    max ‖j X.symmetric y‖ ‖test X.symmetric y‖
  rw [hv,he]
  exact max_le_max ((C.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) bc))
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) bt))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : Op E} {V : Op F} {B : E →L[ℂ] F →L[ℂ] ℂ}

theorem series_weak (e : ∀ x y, B (T x) y = B x (V y)) (a : ℕ → ℂ) (p : ℕ → ℕ)
    {R : Op E} {W : Op F} (hR : HasSum (fun n => a n • T ^ p n) R)
    (hW : HasSum (fun n => a n • V ^ p n) W) :
    Continuous (WeakEndpoint.weakAction B R) := by
  apply WeakEndpoint.continuous_of_preadjoint B R W
  intro x y
  have hn (k : ℕ) (u : E) : B ((T^k) u) y = B u ((V^k) y) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,e]
  have h := (B.flip y).hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum hR)
  have k := (B x).hasSum ((ContinuousLinearMap.apply ℂ F y).hasSum hW)
  simp only [apply_apply,map_smul,flip_apply,hn] at h k
  exact h.unique k

theorem geom_series {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
      {A : Op G} (ha : ‖A‖ ≤ 1) :
      HasSum (fun n : ℕ => ((2:ℂ)⁻¹)^(n+1) • A^(n+1)) (improve A) := by
    have h : HasSum (fun n : ℕ => half A ^ (n+1)) (improve A) := by
      simpa only [pow_succ',improve,geom] using (geom_sum ha).hasSum.mul_left (half A)
    simpa only [half,smul_pow] using h

theorem both_weak [CompleteSpace E] [CompleteSpace F]
    (bt : ‖T‖ ≤ 1) (bv : ‖V‖ ≤ 1) (e : ∀ x y, B (T x) y = B x (V y)) (s : ℝ) :
    Continuous (WeakEndpoint.weakAction B (improve T)) ∧
    Continuous (WeakEndpoint.weakAction B (Flow.V T s)) := by
  exact ⟨series_weak e (fun n => ((2:ℂ)⁻¹)^(n+1)) (fun n => n+1) (geom_series bt) (geom_series bv),series_weak e (fun n => (Flow.pr s n : ℂ)) id (Flow.series T s) (Flow.series V s)⟩
end Rearrange
end Beyond

end

/- Module AssociatePositive -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
theorem has_bounded (w : Hi) : ∃ y, j X.symmetric y = incl w := by
  apply (associate_iff _ _).mp
  refine ⟨‖X.j‖ * ‖w‖,(bound_iff X _ (by positivity)).mpr ?_⟩
  intro x
  rw [flip_J]
  apply (high_J _ _).trans
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _),
    mul_right_comm ‖X.j‖]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (X.j.le_opNorm _) (norm_nonneg _))

theorem integral_positive {x : E} (hx : X.symmetric.scale.Pos x)
    {y : Space X.symmetric} (hy : ∀ᵐ u ∂μ, 0 ≤ j X.symmetric y u) :
    0 ≤ pairing X.symmetric x y := by
  change 0 ≤ (pairing X.symmetric).flip y x
  rw [(rep _ _ _).2]
  apply integral_nonneg_of_ae
  filter_upwards [hx,hy] with t ht hu
  exact mul_nonneg ht hu

theorem strict_of_test {x : E} (hx : X.symmetric.scale.Pos x)
    (hp : ∀ y : Space X.symmetric, y ≠ 0 → (∀ᵐ u ∂μ, 0 ≤ j X.symmetric y u) →
      0 < (pairing X.symmetric x y).re) :
    ∀ᵐ t ∂μ, 0 < X.j x t := by
  let s := {t | X.j x t = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun
    (Lp.stronglyMeasurable _).measurable measurable_const
  obtain ⟨y,hy⟩ := has_bounded X (FiniteLpFunctional.ind s hs)
  have he : j X.symmetric y =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := by
    rw [hy]
    exact (down_eq _).trans (indicatorConstLp_coeFn (hs := hs) (hμs := measure_ne_top μ s))
  have hz : y = 0 := by
    by_contra hn
    have hb := hp y hn (by
      filter_upwards [he] with u hu
      by_cases e : u ∈ s <;> simp [hu,e])
    have hr : pairing X.symmetric x y = 0 := by
      change (pairing X.symmetric).flip y x = 0
      rw [(rep _ _ _).2]
      apply integral_eq_zero_of_ae
      filter_upwards [he] with t ht
      change X.j x t * j X.symmetric y t = 0
      rw [ht]
      by_cases e : t ∈ s
      · rw [show X.j x t = 0 from e,zero_mul]
      · rw [indicator_of_notMem e,mul_zero]
    simp [hr] at hb
  rw [hz,map_zero] at he
  filter_upwards [hx,he,Lp.coeFn_zero ℂ 1 μ] with t ht hu hv
  apply ht.lt_of_ne
  intro e
  rw [show (0:Lo) t = 0 from hv,indicator_of_mem (show t ∈ s from e.symm)] at hu
  exact zero_ne_one hu
end Rearrange
end Beyond

end

/- Module ConcretePositive -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
variable [CompleteSpace E] [Nontrivial E] {T : Op E}
    (b : ‖T‖ ≤ 1) (p : ∀ x, X.symmetric.scale.Pos x → X.symmetric.scale.Pos (T x))
    (h : Tests T (pairing X.symmetric))
    {x : E} (hx : X.symmetric.scale.Pos x) (ne : x ≠ 0)
    {y : Space X.symmetric} (hy : ∀ᵐ u ∂μ, 0 ≤ j X.symmetric y u) (ny : y ≠ 0)

omit [CompleteSpace E] [Nontrivial E] in
include p hx hy in
theorem moments_nonneg (n : ℕ) : 0 ≤ pairing X.symmetric ((T^n) x) y :=
  integral_positive X (X.symmetric.scale.pos_pow p hx n) hy

omit [Nontrivial E] in
include b p h hx ne in
theorem strict_improve : ∀ᵐ u ∂μ, 0 < X.j (improve T x) u :=
  strict_of_test X (X.symmetric.scale.pos_improve b p hx)
    fun z hz hpos => improving_pair b h x ne z hz (moments_nonneg X p hx hpos)

omit [Nontrivial E] in
include p h hx ne in
theorem strict_flow {s : ℝ} (hs : 0 < s) : ∀ᵐ u ∂μ, 0 < X.j (Flow.V T s x) u :=
  strict_of_test X (X.symmetric.scale.pos_V hs p hx)
    fun _ hz hpos => Flow.strict_test h ne hz (moments_nonneg X p hx hpos) hs

include p h hx ne hy ny in
theorem positive_response (hd : Decay.FastDecay T) :
    let φ := (pairing X.symmetric).flip y
    let P := perturb T x φ
    (∀ s : ℝ, 0 < s → (∀ k : ℕ, s * (φ ((T^k) x)).re ≤ radius (P s) ^ (k+1)) ∧
      0 < radius (P s) ∧ (radius (P s) : ℂ) ∈ spectrum ℂ (P s) ∧
      ∃ v, v ≠ 0 ∧ P s v = (radius (P s) : ℂ) • v) ∧
    Tendsto (fun s => radius (P s)) (𝓝 0) (𝓝 0) ∧
    ∀ α : ℝ, 0 < α → Tendsto (fun s => radius (P s) / s ^ α) (𝓝[>] 0) atTop := by
  let φ := (pairing X.symmetric).flip y
  have hp : ∀ k : ℕ, 0 ≤ φ ((T^k) x) := moments_nonneg X p hx hy
  refine ⟨fun s hs => ⟨?_,?_⟩,radius_limit _ _ _ hd,sensitivity h x ne y ny (moments_nonneg X p hx hy)⟩
  · intro k
    rcases (Complex.nonneg_iff.mp (hp k)).1.eq_or_lt with e|e
    · change s * (φ ((T^k) x)).re ≤ _
      rw [← e,mul_zero]
      exact pow_nonneg ENNReal.toReal_nonneg _
    exact radius_lower _ _ _ hp hs _ e
  · obtain ⟨k,_,hk⟩ := h.moments x ne y ny 0
    obtain ⟨he,hi⟩ := Complex.nonneg_iff.mp (hp k)
    exact Transform.principal _ _ _ (Decay.spectralRadius_eq_zero _ hd) hp hs
      ⟨k,he.lt_of_ne fun e => hk (Complex.ext e.symm hi.symm)⟩
end Rearrange
end Beyond

end

/- Module PositiveEnd -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
variable [CompleteSpace E] [Nontrivial E] {T : Op E}
    (b : ‖T‖ ≤ 1) (p : ∀ x, X.symmetric.scale.Pos x → X.symmetric.scale.Pos (T x))
    (h : Tests T (pairing X.symmetric))
    {x : E} (hx : X.symmetric.scale.Pos x) (ne : x ≠ 0)
    {y : Space X.symmetric} (hy : ∀ᵐ u ∂μ, 0 ≤ j X.symmetric y u) (ny : y ≠ 0)

include b p h hx ne hy ny in
theorem improved_response (hd : Decay.FastDecay T) :
    let U := improve T
    let φ := (pairing X.symmetric).flip y
    (¬ ∀ u, X.symmetric.scale.Pos u → X.symmetric.scale.Pos ((U - φ.smulRight x) u)) ∧
    (∀ n : ℕ, 0 < (φ ((U^(n+1)) x)).re) ∧
    ∀ s : ℝ, 0 < s → ∀ w ∈ spectrum ℂ (perturb U x φ s),
      ‖w‖ = radius (perturb U x φ s) → w = (radius (perturb U x φ s) : ℂ) := by
  let U := improve T
  let φ := (pairing X.symmetric).flip y
  have hu : spectralRadius ℂ U = 0 := Decay.spectralRadius_eq_zero _ (improve_decay b hd)
  have pp : ∀ z, X.symmetric.scale.Pos z → X.symmetric.scale.Pos (U z) :=
    fun _ hz => X.symmetric.scale.pos_improve b p hz
  have hp : ∀ k : ℕ, 0 ≤ φ ((U^k) x) := moments_nonneg X pp hx hy
  have hv (n : ℕ) : 0 < (φ ((U^(n+1)) x)).re := by
    have hn : (U^n) x ≠ 0 := by
      induction n with
      | zero => simpa using ne
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp]
        exact square_ne_zero (φ := φ) (h.improved b hd _ ih y ny)
    rw [pow_succ',mul_apply_eq_comp]
    exact improving_pair b h _ hn y ny
      (moments_nonneg X p (X.symmetric.scale.pos_pow pp hx n) hy)
  refine ⟨X.symmetric.scale.no_minorant hu x hx φ (fun _ hz => integral_positive X hz hy)
    (by simpa using hv 0),hv,?_⟩
  intro s hs w hw he
  exact Transform.peripheral U x φ hu hp hs (hv 0) (hv 1) hw he
end Rearrange
end Beyond

end

/- Module Across -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
variable [CompleteSpace E]

theorem improves_action {R : Op E} {A : Op Lo} (b : ‖R‖ ≤ 1) (a : ‖A‖ ≤ 1)
    (h : X.symmetric.scale.Acts A R) :
    X.symmetric.scale.Acts (improve A) (improve R) := by
  intro x
  have h₁ := X.j.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum (geom_series b))
  have h₂ := (ContinuousLinearMap.apply ℂ Lo (X.j x)).hasSum (geom_series a)
  have he (n : ℕ) : X.j ((R^(n+1)) x) = (A^(n+1)) (X.j x) := X.symmetric.scale.power h _ _
  simp only [apply_apply,map_smul,he] at h₁ h₂
  exact h₁.unique h₂

theorem across {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (Y : Fully F) {A : Op Lo} {T : Op E} {U : Op F}
    (ht : X.symmetric.scale.Acts A T) (hu : Y.symmetric.scale.Acts A U)
    (rt : spectralRadius ℂ T = 0) (ru : spectralRadius ℂ U = 0)
    {x : E} {v : F} (e : X.j x = Y.j v)
    {y : Space X.symmetric} {z : Space Y.symmetric}
    (k : j X.symmetric y = j Y.symmetric z) (s : ℂ) {w : ℂ} (hw : w ≠ 0) :
    w ∈ spectrum ℂ (T + s • (test X.symmetric y).smulRight x) ↔
      w ∈ spectrum ℂ (U + s • (test Y.symmetric z).smulRight v) := by
  have he (n : ℕ) : test X.symmetric y ((T^n) x) = test Y.symmetric z ((U^n) v) := by
    have h : X.symmetric.scale.j ((T^n) x) = Y.symmetric.scale.j ((U^n) v) := by
      rw [X.symmetric.scale.power ht,Y.symmetric.scale.power hu]
      exact congrArg _ e
    exact (rep _ _ _).2.trans (by rw [h,k];exact (rep _ _ _).2.symm)
  have h₁ := Transform.expansion T x (test X.symmetric y) rt w⁻¹
  simp only [he] at h₁
  rw [Transform.roots _ _ _ rt hw,Transform.roots _ _ _ ru hw,
    h₁.unique (Transform.expansion U v (test Y.symmetric z) ru _)]
end Rearrange
end Beyond

end

/- Module PairMoments -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Reverse Associate
theorem for_either {A : Op Lo} (ha : A = common.lo ∨ A = mirror.lo)
    {f g : Lo} (hf : f ≠ 0) (hg : g ≠ 0) (h : J f g < ∞) :
    (∃ q : ℂ[X], 0 < (value f g (aeval A (X^2 * q))).re) ∧
    ∀ m : ℕ, ∃ k ≥ m, value f g (A^k) ≠ 0 := by
  let _ : NeZero g := ⟨hg⟩
  let D := (Lambda.fully g).symmetric
  let x : Lambda g := (⟨f,h⟩ : domain g)
  have hx : x ≠ 0 := fun he => hf (show D.j x = 0 by rw [he,map_zero])
  obtain ⟨y,hy⟩ := (associate_iff D g).mp ⟨_,Lambda.test_weight g⟩
  have hny : y ≠ 0 := fun e => hg (hy.symm.trans (by rw [e,map_zero]))
  let m := D.scale.integral_model (pairing D) (j D) (inj D) (rep D)
  have ht : ∃ R, D.scale.Acts A R ∧ Tests R (pairing D) := by
    rcases ha with rfl|rfl
    · obtain ⟨R,hr,_⟩ := D.scale.lift_limit common
      exact ⟨R,hr,D.scale.tests (W := common) hr _ m⟩
    · obtain ⟨R,hr,_⟩ := D.scale.exactness _ _ mirror.link 1 mirror.nlo mirror.nhi
      exact ⟨R,hr,D.scale.reverse_tests (W := mirror) hr _ m⟩
  obtain ⟨R,hr,t⟩ := ht
  constructor
  · obtain ⟨q,hq⟩ := t x hx y hny
    refine ⟨q,?_⟩
    have e := (rep D y ((aeval R (X^2*q)) x)).2
    rw [D.scale.poly hr _ x,hy] at e
    exact lt_of_lt_of_eq hq (congrArg Complex.re e)
  · intro n
    obtain ⟨k,hk,hv⟩ := t.moments x hx y hny n
    have e := (rep D y ((R^k) x)).2
    rw [D.scale.power hr _ x,hy] at e
    exact ⟨k,hk,fun a => hv (e.trans a)⟩
end Rearrange
end Beyond

end

/- Module RealNorm -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
open Realization
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem modulus (x : E) :
    ∃ y : fixed X.j, ‖y‖ = ‖x‖ ∧ ∀ᵐ u ∂μ, X.j y.val u = ↑‖X.j x u‖ := by
  have hi := ((Lp.memLp (X.j x)).integrable le_rfl).norm
  let f := Example.asLo hi
  have hm : ∀ᵐ u ∂μ, ‖f u‖ = ‖X.j x u‖ := by
    filter_upwards [Example.asLo_ae hi] with u hu
    exact (congrArg norm hu).trans (Complex.norm_of_nonneg (norm_nonneg _))
  obtain ⟨y,hy,hb⟩ := X.full x f (height_mono (hm.mono fun _ h => h.le))
  have he : ∀ᵐ u ∂μ, X.j y u = ↑‖X.j x u‖ := by rw [hy];exact Example.asLo_ae hi
  have hs : y ∈ fixed X.j :=
    (fixed_iff X.j y).mpr (he.mono fun _ h => by rw [h,Complex.ofReal_im])
  refine ⟨⟨y,hs⟩,le_antisymm hb ?_,he⟩
  apply X.symmetric.solid y x
  change ∀ᵐ u ∂μ, ‖X.j x u‖ ≤ ‖X.j y u‖
  rw [hy]
  exact hm.mono fun _ h => h.ge

theorem real_norm : X.symmetric.OrderContinuous ↔
    ∀ v : ℕ → fixed X.j, (∀ᵐ u ∂μ,
      Antitone (fun n => (X.j (v n).val u).re) ∧
      Tendsto (fun n => (X.j (v n).val u).re) atTop (𝓝 0)) → Tendsto v atTop (𝓝 0) := by
  constructor
  · intro h v hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_zero_iff_norm_tendsto_zero.mp (h (fun n => (v n).val) _)
    filter_upwards [hv,ae_all_iff.mpr (fun n => (fixed_iff _ _).mp (v n).property)] with u hu he
    have eq (n : ℕ) : ‖X.j (v n).val u‖ = (X.j (v n).val u).re := by
      have ht := le_of_tendsto hu.2 (eventually_atTop.2 ⟨n,fun m hm => hu.1 hm⟩)
      have e := Complex.ext (z := X.j (v n).val u)
        (w := ((X.j (v n).val u).re : ℂ)) rfl (he n)
      exact (congrArg norm e).trans (Complex.norm_of_nonneg ht)
    change Antitone (fun n => ‖X.j (v n).val u‖) ∧ Tendsto (fun n => ‖X.j (v n).val u‖) atTop (𝓝 0)
    simpa only [eq] using hu
  · intro h v hv
    choose w hw he using fun n => modulus X (v n)
    have ht := h w (by
      filter_upwards [hv,ae_all_iff.mpr he] with t ht hm
      simp only [hm,Complex.ofReal_re]
      exact ht)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [hw] using tendsto_zero_iff_norm_tendsto_zero.mp ht)
end Rearrange
end Beyond

end

/- Module EndEstimate -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem endpoint_estimate {A : Op Lo} {B : Op Hi} (h : Link A B)
    {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) (f : Lo) :
    (∀ t ≥ 0, H (A f) t ≤ r * H f t) ∧
    ∀ g : Lo, J (A f) g ≤ ENNReal.ofReal r * J f g := by
  have hm : Major (A f) f r := by
    intro t ht a b hab
    have hu : f-a =ᵐ[μ] b := by
      filter_upwards [Lp.coeFn_sub f a,hab] with u hu hv
      rw [hu,Pi.sub_apply,hv,add_sub_cancel_left]
    have h₁ := h _ _ hu
    rw [map_sub] at h₁
    refine ⟨A a,B b,?_,?_⟩
    · filter_upwards [h₁,Lp.coeFn_sub (A f) (A a)] with u hu hv
      rw [hv,Pi.sub_apply] at hu
      exact sub_eq_iff_eq_add'.mp hu
    rw [mul_add,mul_left_comm r t]
    exact add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) ht)
  refine ⟨fun _ ht => major_le hm ht,fun g => ?_⟩
  rw [layers_J,layers_J,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← ENNReal.ofReal_mul ((norm_nonneg _).trans ha)]
  exact ENNReal.ofReal_le_ofReal (major_le hm measureReal_nonneg)
end Rearrange
end Beyond

end

/- Module TopSet -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

theorem split_tie {s : Set ℝ} (hs : MeasurableSet s) {r : ℝ}
    (hr : 0 ≤ r) (ht : r ≤ μ.real s) :
    ∃ d ⊆ s, MeasurableSet d ∧ μ.real d = r := by
  let w := s.indicator (fun _ => (1:ℝ))
  let F (u : ℝ) := ∫ x in Ioc 0 u, w x ∂μ
  have hc : ContinuousOn F (Icc 0 1) :=
    intervalIntegral.continuousOn_primitive (((integrable_const _).indicator hs).integrableOn)
  have e (u : ℝ) : F u = μ.real (s ∩ Ioc 0 u) := by
    unfold F w
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply hs]
  have hu : F 1 = μ.real s := by
    rw [e]
    have h : (s ∩ Ioc (0:ℝ) 1) =ᵐ[μ] s := by
      filter_upwards [Example.ae_window] with u hu
      simp [Ioo_subset_Ioc_self hu]
    exact congrArg ENNReal.toReal (measure_congr h)
  have hb : r ∈ Icc (F 0) (F 1) := by simpa [hu,show F 0 = 0 by simp [F]] using And.intro hr ht
  obtain ⟨u,_,he⟩ := intermediate_value_Icc zero_le_one hc hb
  exact ⟨_,inter_subset_left,hs.inter measurableSet_Ioc,(e u).symm.trans he⟩

theorem top_set (f : Lo) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ s : Set ℝ, MeasurableSet s ∧ μ.real s = t ∧ (∫ x in s, ‖f x‖ ∂μ) = H f t := by
  rcases ht.1.eq_or_lt with e|e
  · exact ⟨∅,MeasurableSet.empty,by simp [← e],by simp [← e,H]⟩
  let c := rearr f t
  obtain ⟨d,hd,hm,hv⟩ := split_tie (tie_meas f c)
    (sub_nonneg.mpr (cut_bound f e le_rfl)) (sub_le_iff_le_add'.mpr (dist_lower f e ht.2))
  have hu : Disjoint (tail f c) d := by
    exact disjoint_left.mpr fun x hx ha => (show c < ‖f x‖ from hx).ne' (hd ha)
  let s := tail f c ∪ d
  have hs : MeasurableSet s := (tail_meas _ _).union hm
  have h : μ.real s = t := by
    unfold s
    rw [measureReal_union hu hm,hv,distFn,add_sub_cancel]
  refine ⟨s,hs,h,?_⟩
  have he := integrable_excess ((Lp.memLp f).integrable le_rfl).norm (nonneg f t)
  have eq : t * rearr f t = ∫ x, s.indicator (fun _ => c) x ∂μ := by
    rw [integral_indicator hs,setIntegral_const,h,smul_eq_mul]
  rw [height_eq f e,eq,excess,← integral_add he ((integrable_const _).indicator hs),
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s
  · have hv' : rearr f t ≤ ‖f x‖ :=
      hx.elim (fun a => (show c < ‖f x‖ from a).le) fun a => (show ‖f x‖ = c from hd a).ge
    rw [indicator_of_mem hx,indicator_of_mem hx,max_eq_left (sub_nonneg.mpr hv'),sub_add_cancel]
  · have hv' : ‖f x‖ ≤ rearr f t := le_of_not_gt fun a => hx (Or.inl a)
    rw [indicator_of_notMem hx,indicator_of_notMem hx,max_eq_right (sub_nonpos.mpr hv'),zero_add]
end Rearrange
end Beyond

end

/- Module LongPaper -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

namespace Rearrange
open Set Band

open Associate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Fully E)
open Reverse
variable [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Theorem 1.1 and weak continuity of both transforms with the full associate.
No separate space of test functions or operator on it is supplied. -/
theorem Fully.simultaneous :
    let D := X.symmetric
    let B := pairing D
    ∃ T S : Op E, ∃ V U : Op (Space D),
      D.Result common.lo T B ∧ D.Result mirror.lo S B ∧
      (∀ y, Associate.j D (V y) = mirror.lo (Associate.j D y)) ∧ (∀ y, Associate.j D (U y) = common.lo (Associate.j D y)) ∧
      (∀ x y, B (T x) y = B x (V y)) ∧ (∀ x y, B (S x) y = B x (U y)) ∧
      Continuous (WeakEndpoint.weakAction B (improve T)) ∧
      ∀ s : ℝ, Continuous (WeakEndpoint.weakAction B (Flow.V T s)) := by
  let _ := graph_complete X
  obtain ⟨T,S,V,U,ht,hs,hv,hu,et,es⟩ := Associate.simultaneous X.symmetric
  have b := ht.2.1
  have bw := dual_contraction X b mirror.nlo hv et
  have hw := both_weak (B := pairing X.symmetric) b bw et
  exact ⟨T,S,V,U,ht,hs,hv,hu,et,es,(hw 0).1,fun s => (hw s).2⟩

theorem Fully.real :
    ∃ T S V U, Realization.Result X.symmetric common.lo mirror.lo T V ∧
      Realization.Result X.symmetric mirror.lo common.lo S U :=
  Realization.simultaneous X.symmetric
end Rearrange
end Beyond

end

/- Module Audit -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000

#print axioms tower_exists
#print axioms Tower.uniform
#print axioms exists_density_on_indicators
#print axioms Scale.lift_close
#print axioms Scale.decay
#print axioms Scale.cyclic
#print axioms Scale.regular_of_bounded
#print axioms Scale.projectible_tight
#print axioms Scale.square_test
#print axioms Scale.tests
#print axioms Scale.dense_of_cyclic
#print axioms Scale.main
#print axioms Tests.transpose
#print axioms Tests.tail
#print axioms Tests.moments
#print axioms Form.shadow
#print axioms Form.real_decay
#print axioms Form.dense
#print axioms Form.weak_dense
#print axioms improve_pow
#print axioms improve_decay
#print axioms stable_iff
#print axioms improving_pair
#print axioms mix_step
#print axioms feedback
#print axioms radius_lower
#print axioms radius_limit
#print axioms sensitivity
#print axioms Scale.tight_of_cutoffs
#print axioms Scale.simultaneous
#print axioms hits_disk
#print axioms rank_one_unit
#print axioms rank_one_spectrum
#print axioms separable_of_noInvariant
#print axioms NormTails.noInvariant
#print axioms Scale.norm_square
#print axioms Scale.norm_tails_iff
#print axioms Reverse.dual_pow
#print axioms Reverse.dual_poly
#print axioms Reverse.exists_mirror
#print axioms Reverse.paired
#print axioms Reverse.paired_other
#print axioms Reverse.positive
#print axioms Reverse.Mirror.uniform
#print axioms Scale.reverse_decay
#print axioms Scale.reverse_square_test
#print axioms Scale.reverse_norm_tails
#print axioms Scale.both
#print axioms Band.glue
#print axioms Band.small_corner
#print axioms Band.automatic
#print axioms Scale.finite_pair
#print axioms Scale.automatic_tight
#print axioms Scale.integral_model
#print axioms Symmetric.restriction
#print axioms Symmetric.scale
#print axioms Symmetric.bounded_of_small
#print axioms Symmetric.small_of_order
#print axioms Symmetric.small_of_separable
#print axioms Symmetric.dense_of_order
#print axioms Symmetric.order_of_dense
#print axioms Band.extend_pair
#print axioms Scale.integral_transpose
#print axioms Scale.integral_reverse
#print axioms Symmetric.order_criterion
#print axioms Symmetric.simultaneous
#print axioms Scale.pos_improve
#print axioms Scale.improving
#print axioms Flow.d_error
#print axioms Flow.recover
#print axioms Flow.series
#print axioms Flow.contract
#print axioms Flow.powers
#print axioms Flow.stable
#print axioms Flow.strict_test
#print axioms Scale.pos_V
#print axioms Scale.improving_V
#print axioms Scale.no_minorant
#print axioms Transform.entire
#print axioms Transform.value
#print axioms Transform.expansion
#print axioms Transform.roots
#print axioms Transform.eigen
#print axioms Transform.circle
#print axioms Transform.compare
#print axioms Transform.phase
#print axioms Transform.real_root
#print axioms Transform.principal
#print axioms Transform.peripheral
#print axioms Tests.transfer
#print axioms Tests.improved
#print axioms Tests.time_map
#print axioms Growth.avoid
#print axioms Growth.poly_circle
#print axioms Growth.truncation_err
#print axioms Growth.continuous_M
#print axioms Growth.peak
#print axioms Growth.Data.coeff_bound
#print axioms Growth.Data.largeM
#print axioms Growth.Data.inverse_exists
#print axioms Growth.sizes
#print axioms Growth.overhead
#print axioms Growth.Data.min_circle
#print axioms Growth.Data.min_powers
#print axioms Growth.Data.hits_large
#print axioms Growth.fromDecay
#print axioms Growth.infinitely_many
#print axioms Growth.Data.inverse_spec
#print axioms Growth.Data.little_log
#print axioms Growth.sandwich
#print axioms Growth.log_equivalent
#print axioms Growth.radius_zero
#print axioms Growth.radius_slow
#print axioms Growth.all_directions
#print axioms Growth.invisible
#print axioms singular_direction
#print axioms Associate.cut_test
#print axioms Associate.dual_bound
#print axioms Associate.exists_form
#print axioms Associate.associate_iff
#print axioms Associate.associate_norm
#print axioms Associate.dual_action
#print axioms Associate.simultaneous
#print axioms Realization.form
#print axioms Realization.decompose
#print axioms Realization.preserves
#print axioms Realization.real_order
#print axioms Realization.weak_tail
#print axioms Realization.simultaneous
#print axioms Rearrange.equidistribution
#print axioms Rearrange.rearr_integrable
#print axioms Rearrange.height_eq
#print axioms Rearrange.height_one
#print axioms Rearrange.k_formula
#print axioms Rearrange.height_mono
#print axioms Rearrange.Fully.symmetric
#print axioms Rearrange.top_set
#print axioms Rearrange.pick_integral
#print axioms Rearrange.pick_mass
#print axioms Rearrange.hardy
#print axioms Rearrange.mono_J
#print axioms Rearrange.ball_major
#print axioms Rearrange.endpoint_estimate
#print axioms Rearrange.least
#print axioms Rearrange.sharp
#print axioms Rearrange.bound_iff
#print axioms Rearrange.dual_estimate
#print axioms Rearrange.dual_full
#print axioms Rearrange.dual_sup
#print axioms Rearrange.add_J
#print axioms Rearrange.smul_J
#print axioms Rearrange.lower_J
#print axioms Rearrange.high_J
#print axioms Rearrange.closed_J
#print axioms Rearrange.Lambda.dominates
#print axioms Rearrange.Lambda.fully
#print axioms Rearrange.Lambda.test_weight
#print axioms Rearrange.Lambda.order
#print axioms Rearrange.order_J
#print axioms Rearrange.finite_J
#print axioms Rearrange.tight_J
#print axioms Rearrange.uniform_J
#print axioms Rearrange.transpose_J
#print axioms Rearrange.separation
#print axioms Rearrange.for_either
#print axioms Rearrange.Example.anti
#print axioms Rearrange.Example.product
#print axioms Rearrange.Example.exact_J
#print axioms Rearrange.Example.weight
#print axioms Rearrange.Example.member
#print axioms Rearrange.Example.not_square
#print axioms Rearrange.Example.above
#print axioms Rearrange.indicator_value
#print axioms Rearrange.Example.phi_eq
#print axioms Rearrange.Example.bounds
#print axioms Rearrange.Example.no_power
#print axioms Rearrange.graph_closed
#print axioms Rearrange.graph_complete
#print axioms Rearrange.dual_contraction
#print axioms Rearrange.both_weak
#print axioms Rearrange.strict_improve
#print axioms Rearrange.strict_flow
#print axioms Rearrange.positive_response
#print axioms Rearrange.improved_response
#print axioms Rearrange.improves_action
#print axioms Rearrange.across
#print axioms Rearrange.modulus
#print axioms Rearrange.real_norm
#print axioms Rearrange.Fully.simultaneous
#print axioms Rearrange.Fully.real
end Beyond

end

/- Module RapidBounds -/
/-! The faster schedule is only for the second build. -/
open KomorebiLp MeasureTheory Filter Polynomial PositiveCompanion PositiveMatrixTower
  PositiveLebesgueTower PositiveStepFunctions PositiveProjection PositiveStepPairing
  PositiveReach PositiveOrbit PositiveSeparation PositivePathSplit WeightedSuccessor
  PositivePolynomialLimit ContinuousLinearMap
open scoped ENNReal Topology ComplexOrder
noncomputable section
namespace Beyond
set_option maxHeartbeats 900000


theorem between_sizes (k : ℕ) (hk : 1 ≤ k) :
    ∃ n, dim n ≤ k ∧ k < dim (n+1) := by
  classical
  have hex : ∃ n, k < dim (n+1) := ⟨k, lt_of_lt_of_le (by omega) (dim_ge (k+1))⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  cases he : Nat.find hex with
  | zero => exact hk
  | succ n =>
    have h := Nat.find_min hex (m := n) (by omega)
    exact le_of_not_gt h

theorem rapid_power {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : Op (Space p))
    (hu : Tendsto (normLimitData p).op atTop (𝓝 U)) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖U ^ dim n‖ ≤ Real.exp (-((dim (n+1) : ℝ)^3)) := by
  let := space_nontrivial p
  let Z := normLimitData p
  have hb := Limit.norm_pow_sub_pow U (Z.op n) hU (Z.contract n) (dim n)
  rw [show Z.op n ^ dim n = 0 from Z.nilpotent n,sub_zero] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (distance_stage U hu n)
    (by positivity : (0 : ℝ) ≤ dim n)).trans (PositiveSchedule.rapid_budget n))

theorem Scale.rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    (D : Scale E) {W : Tower} {R : Op E} (h : D.Acts W.lo R)
    (k : ℕ) (hk : 1 ≤ k) : ‖R^k‖ ≤ Real.exp (-((k : ℝ)^3)) := by
  obtain ⟨n,h₁,h₂⟩ := between_sizes k hk
  have hb := D.estimate (W.link.pow (dim n))
    (rapid_power W.lo W.hlo W.nlo n) (rapid_power W.hi W.hhi W.nhi n) (D.power h _)
  have hr := D.estimate W.link W.nlo W.nhi h
  have hs := (norm_pow_le R (k-dim n)).trans (pow_le_one₀ (norm_nonneg R) hr)
  calc
    ‖R^k‖ = ‖R^(dim n)*R^(k-dim n)‖ := by rw [← pow_add, Nat.add_sub_of_le h₁]
    _ ≤ ‖R^(dim n)‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)
    _ ≤ _ := hb.trans (Real.exp_le_exp.mpr (neg_le_neg
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₂.le) _)))

theorem reverse_power {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : Op (Space p))
    (hu : Tendsto (Reverse.stages p).op atTop (𝓝 U)) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖U ^ dim n‖ ≤ Real.exp (-((dim (n+1) : ℝ)^3)) := by
  let := space_nontrivial p
  let Z := Reverse.stages p
  have hb := Limit.norm_pow_sub_pow U (Z.op n) hU (Z.contract n) (dim n)
  rw [show Z.op n ^ dim n = 0 from Z.nilpotent n,sub_zero] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (Reverse.distance_stage U hu n)
    (by positivity : (0 : ℝ) ≤ dim n)).trans (PositiveSchedule.rapid_budget n))

theorem Scale.reverse_rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    (D : Scale E) {W : Reverse.Mirror} {R : Op E} (h : D.Acts W.lo R)
    (k : ℕ) (hk : 1 ≤ k) : ‖R^k‖ ≤ Real.exp (-((k : ℝ)^3)) := by
  obtain ⟨n,h₁,h₂⟩ := between_sizes k hk
  have hb := D.estimate (W.link.pow (dim n))
    (reverse_power W.lo W.hlo W.nlo n) (reverse_power W.hi W.hhi W.nhi n) (D.power h _)
  have hr := D.estimate W.link W.nlo W.nhi h
  have hs := (norm_pow_le R (k-dim n)).trans (pow_le_one₀ (norm_nonneg R) hr)
  calc
    ‖R^k‖ = ‖R^(dim n)*R^(k-dim n)‖ := by rw [← pow_add, Nat.add_sub_of_le h₁]
    _ ≤ ‖R^(dim n)‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)
    _ ≤ _ := hb.trans (Real.exp_le_exp.mpr (neg_le_neg
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₂.le) _)))

theorem Scale.improve_rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (D : Scale E) {W : Tower} {R : Op E}
    (h : D.Acts W.lo R) (k : ℕ) (hk : 1 ≤ k) :
    ‖improve R ^ k‖ ≤ Real.exp (-((k : ℝ)^3)) :=
  (improve_pow (D.estimate W.link W.nlo W.nhi h) k).trans (D.rapid (W := W) h k hk)

#print axioms Scale.rapid
#print axioms Scale.reverse_rapid
#print axioms Scale.improve_rapid


/-- One pair and all integral perturbation directions, in the faster construction. -/
theorem Scale.complex_directions {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (D : Scale E) (B : E →L[ℂ] Y →L[ℂ] ℂ) (j : Y →L[ℂ] Lo) (hj : Function.Injective j)
    (hi : ∀ y, D.Represents (B.flip y) (j y)) :
    ∃ T S : Op E, D.Conclusions (F := Y) common.lo T ∧ D.Conclusions (F := Y) Reverse.mirror.lo S ∧
      Growth.Response T B ∧ Growth.Response S B ∧ Growth.Response (improve T) B := by
  obtain ⟨T,S,ct,cs⟩ := D.both (F := Y)
  have mt := D.integral_model B j hj hi
  have t := ct.2.2.2.2.2 B mt
  have s := cs.2.2.2.2.2 B mt
  have dt := D.decay (W := common) ct.1
  have ru : spectralRadius ℂ (improve T) = 0 := Decay.spectralRadius_eq_zero _ (improve_decay ct.2.1 dt)
  exact ⟨T,S,ct,cs,
    Growth.all_directions ct.2.2.1 t (D.rapid (W := common) ct.1),
    Growth.all_directions cs.2.2.1 s (D.reverse_rapid (W := Reverse.mirror) cs.1),
    Growth.all_directions ru (t.improved ct.2.1 dt) (D.improve_rapid (W := common) ct.1)⟩

#print axioms Scale.complex_directions

/-- The faster construction with the same operators in Theorems 1.1 and 5.1. -/
theorem Rearrange.Fully.rapid_simultaneous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (X : Rearrange.Fully E) :
    let D := X.symmetric
    let B := Associate.pairing D
    ∃ T S : Op E, D.Result common.lo T B ∧ D.Result Reverse.mirror.lo S B ∧
      Growth.Response T B ∧ Growth.Response S B ∧ Growth.Response (improve T) B := by
  obtain ⟨T,S,_,_,ct,cs,_⟩ := X.simultaneous
  have dt := X.symmetric.scale.decay (W := common) ct.1
  have ru : spectralRadius ℂ (improve T) = 0 := Decay.spectralRadius_eq_zero _ (improve_decay ct.2.1 dt)
  have t := ct.2.2.2.2.2.2.2.1
  have s := cs.2.2.2.2.2.2.2.1
  exact ⟨T,S,ct,cs,
    Growth.all_directions ct.2.2.1 t (X.symmetric.scale.rapid (W := common) ct.1),
    Growth.all_directions cs.2.2.1 s (X.symmetric.scale.reverse_rapid (W := Reverse.mirror) cs.1),
    Growth.all_directions ru (t.improved ct.2.1 dt)
      (X.symmetric.scale.improve_rapid (W := common) ct.1)⟩

#print axioms Rearrange.Fully.rapid_simultaneous

end Beyond

end
