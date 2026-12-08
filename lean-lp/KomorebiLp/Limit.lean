import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! From finite witnesses to transitivity, and fast norm bounds. -/

namespace KomorebiLp
namespace Limit

open Filter Set
open scoped Topology Polynomial

section Norm

variable {A : Type*} [NormedRing A] [NormOneClass A]

theorem norm_pow_sub_pow (a b : A) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a ^ (n + 1) - b ^ (n + 1) =
        a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      simp only [pow_succ', mul_sub, sub_mul]
      abel
    rw [he]
    have hb' : ‖b ^ n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hb)
    calc
      _ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (n * ‖a - b‖) + ‖a - b‖ * 1 :=
        add_le_add (mul_le_mul ha ih (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
      _ = _ := by push_cast; ring

/-- A nilpotent stage together with a norm tail bound controls a power of the limit. -/
theorem fast_power_bound (T U : A) (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (d : ℕ) (hzero : U ^ d = 0) (c : ℝ)
    (htail : (d : ℝ) * ‖T - U‖ ≤ c ^ d) :
    ‖T ^ d‖ ≤ c ^ d := by
  have h := norm_pow_sub_pow T U hT hU d
  rw [hzero, sub_zero] at h
  exact h.trans htail

end Norm

section Polynomials

open scoped BigOperators

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A]

theorem norm_aeval_sub_le (a b : A) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (p : 𝕜[X]) :
    ‖Polynomial.aeval a p - Polynomial.aeval b p‖ ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), (i : ℝ) * ‖p.coeff i‖) * ‖a - b‖ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul]
  calc
    _ ≤ ‖p.coeff i‖ * ((i : ℝ) * ‖a - b‖) :=
      mul_le_mul_of_nonneg_left (norm_pow_sub_pow a b ha hb i) (norm_nonneg _)
    _ = _ := by ring

end Polynomials

section Operators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def NoInvariant (T : E →L[𝕜] E) : Prop :=
  ∀ M : Submodule 𝕜 E, IsClosed (M : Set E) →
    (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- Data used for a single pairing in the passage to the infinite limit. -/
structure Witness (T : E →L[𝕜] E) (x : E) (φ : E →L[𝕜] 𝕜) where
  v : ℕ → E
  A : ℕ → (E →L[𝕜] E)
  p : ℕ → 𝕜[X]
  margin : ℝ
  margin_pos : 0 < margin
  converge : Tendsto v atTop (𝓝 x)
  norm_A : ∀ m, ‖A m‖ ≤ 1
  pairing : ∀ m, margin ≤ RCLike.re (φ (A m (v m)))
  eval_error : ∀ m, ‖Polynomial.aeval T (p m) - A m‖ ≤
    margin / (2 * (1 + ‖φ‖ * ‖x‖))

theorem Witness.exists_positive {T : E →L[𝕜] E} {x : E} {φ : E →L[𝕜] 𝕜}
    (W : Witness T x φ) : ∃ p : 𝕜[X], 0 < RCLike.re (φ ((Polynomial.aeval T p) x)) := by
  have hmargin := W.margin_pos
  have hpos : 0 < W.margin / (2 * (1 + ‖φ‖)) := by positivity
  have hev := (Metric.tendsto_atTop.mp W.converge) _ hpos
  obtain ⟨m, hm⟩ := hev
  have hv : ‖x - W.v m‖ < W.margin / (2 * (1 + ‖φ‖)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hm m le_rfl
  let B := Polynomial.aeval T (W.p m)
  have he : B x - W.A m (W.v m) = (B - W.A m) x + W.A m (x - W.v m) := by
    simp only [sub_apply, map_sub]
    abel
  have hB : ‖(B - W.A m) x‖ ≤ ‖B - W.A m‖ * ‖x‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hA : ‖W.A m (x - W.v m)‖ ≤ ‖x - W.v m‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (W.norm_A m) (norm_nonneg (x - W.v m)))
  have hdiff := (norm_add_le ((B - W.A m) x) (W.A m (x - W.v m))).trans (add_le_add hB hA)
  rw [← he] at hdiff
  have hφ := ContinuousLinearMap.le_opNorm φ (B x - W.A m (W.v m))
  have hRe : RCLike.re (φ (B x - W.A m (W.v m))) ≥
      -(‖φ‖ * (‖B - W.A m‖ * ‖x‖ + ‖x - W.v m‖)) := by
    apply (neg_le_neg ((hφ.trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg φ))))).trans
    exact (neg_le_neg (RCLike.abs_re_le_norm _)).trans (neg_abs_le _)
  have e₁ : ‖φ‖ * (‖B - W.A m‖ * ‖x‖) ≤ W.margin / 2 := by
    have hw := mul_le_mul_of_nonneg_right (W.eval_error m) (mul_nonneg (norm_nonneg φ) (norm_nonneg x))
    have hd : 0 < 2 * (1 + ‖φ‖ * ‖x‖) := by positivity
    have hq : (W.margin / (2 * (1 + ‖φ‖ * ‖x‖))) * (‖φ‖ * ‖x‖) ≤ W.margin / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith [W.margin_pos]
    calc
      ‖φ‖ * (‖B - W.A m‖ * ‖x‖) = ‖B - W.A m‖ * (‖φ‖ * ‖x‖) := by ring
      _ ≤ W.margin / 2 := hw.trans hq
  have e₂ : ‖φ‖ * ‖x - W.v m‖ < W.margin / 2 := by
    have hw := mul_le_mul_of_nonneg_left hv.le (norm_nonneg φ)
    have hd : 0 < 2 * (1 + ‖φ‖) := by positivity
    have hq : ‖φ‖ * (W.margin / (2 * (1 + ‖φ‖))) < W.margin / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hd]
      nlinarith [W.margin_pos]
    exact hw.trans_lt hq
  rw [map_sub, map_sub, mul_add] at hRe
  exact ⟨W.p m, by change 0 < RCLike.re (φ (B x)); linarith [W.pairing m]⟩

theorem noInvariant_of_separates (T : E →L[𝕜] E)
    (hT : ∀ (x : E) (φ : E →L[𝕜] 𝕜), x ≠ 0 → φ ≠ 0 →
      ∃ p : 𝕜[X], 0 < RCLike.re (φ ((Polynomial.aeval T p) x))) :
    NoInvariant T := by
  intro M hclosed hinv
  by_contra h
  push Not at h
  obtain ⟨x, hx, hx0⟩ := M.ne_bot_iff.mp h.1
  have hy' : ∃ y : E, y ∉ M := by
    by_contra hn
    push Not at hn
    exact h.2 (eq_top_iff.mpr fun y _ => hn y)
  obtain ⟨y, hy⟩ := hy'
  let : IsClosed (M : Set E) := hclosed
  have hz : M.mkQL y ≠ 0 := by simpa [Submodule.mkQL_apply] using hy
  obtain ⟨g, _, hg⟩ := exists_dual_vector 𝕜 (M.mkQL y) (norm_ne_zero_iff.mpr hz)
  let φ := g.comp M.mkQL
  have hφ : φ ≠ 0 := by
    intro hzero
    have he : φ y = 0 := by rw [hzero]; rfl
    change g (M.mkQL y) = 0 at he
    rw [hg] at he
    exact (norm_ne_zero_iff.mpr hz) (by exact_mod_cast he)
  obtain ⟨p, hp⟩ := hT x φ hx0 hφ
  have hpow (n : ℕ) : (T ^ n) x ∈ M := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ']; exact hinv _ ih
  have hm : (Polynomial.aeval T p) x ∈ M := by
    rw [Polynomial.aeval_eq_sum_range, sum_apply]
    apply M.sum_mem
    intro n hn
    rw [smul_apply]
    exact M.smul_mem _ (hpow n)
  have he : M.mkQL ((Polynomial.aeval T p) x) = 0 := by
    simpa [Submodule.mkQL_apply] using hm
  have hz' : φ ((Polynomial.aeval T p) x) = 0 := by
    change g (M.mkQL ((Polynomial.aeval T p) x)) = 0
    rw [he, map_zero]
  simp [hz'] at hp

theorem noInvariant_of_witnesses (T : E →L[𝕜] E)
    (h : ∀ (x : E) (φ : E →L[𝕜] 𝕜), x ≠ 0 → φ ≠ 0 → Nonempty (Witness T x φ)) :
    NoInvariant T :=
  noInvariant_of_separates T fun x φ hx hφ => (h x φ hx hφ).elim Witness.exists_positive

noncomputable def orbitMap (T : E →L[𝕜] E) (x : E) : 𝕜[X] →ₗ[𝕜] E where
  toFun p := (Polynomial.aeval T p) x
  map_add' p q := by rw [map_add, add_apply]
  map_smul' c p := by rw [map_smul, smul_apply]; rfl

theorem dense_orbit_of_noInvariant (T : E →L[𝕜] E) (hT : NoInvariant T)
    (x : E) (hx : x ≠ 0) : DenseRange (orbitMap T x) := by
  let P := (orbitMap T x).range
  have hP : Set.MapsTo T (P : Set E) (P : Set E) := by
    intro y hy
    rcases hy with ⟨p, rfl⟩
    exact ⟨Polynomial.X * p, by
      change (Polynomial.aeval T (Polynomial.X * p)) x = T ((Polynomial.aeval T p) x)
      rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp]⟩
  have hinv : ∀ y ∈ P.topologicalClosure, T y ∈ P.topologicalClosure := by
    have hcl : Set.MapsTo T (P.topologicalClosure : Set E) (P.topologicalClosure : Set E) := by
      simpa only [Submodule.topologicalClosure_coe] using hP.closure T.continuous
    exact fun _ hy => hcl hy
  have hxP : x ∈ P.topologicalClosure :=
    P.le_topologicalClosure ⟨1, by simp [orbitMap]⟩
  have htop : P.topologicalClosure = ⊤ :=
    (hT _ P.isClosed_topologicalClosure hinv).resolve_left
      (fun hbot => hx (by simpa [hbot] using hxP))
  rw [denseRange_iff_closure_range]
  change closure (P : Set E) = Set.univ
  rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

end Operators
end Limit
end KomorebiLp
