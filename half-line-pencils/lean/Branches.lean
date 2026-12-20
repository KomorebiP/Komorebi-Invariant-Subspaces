module
public import Resolvent
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
@[expose] public section
/- The quotient and polynomial-orbit arguments are adapted from KomorebiLp.Limit. -/
open Filter ContinuousLinearMap
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1200000
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def NoInvariant (T : E →L[𝕜] E) : Prop :=
  ∀ M : Submodule 𝕜 E, IsClosed (M : Set E) →
    (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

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

end TQ
end
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- At height k the leaves are k equal-probability descents away.
The three reals are payoff, rearrangement cost, and mass of good leaves. -/
inductive Tree (b : ℕ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop where
  | good {h j : ℝ} : a ≤ h → Tree b a 0 h j 1
  | bad {h j : ℝ} : 0 ≤ h → Tree b a 0 h j 0
  | step {k : ℕ} {h j u v c d p q : ℝ} :
    Tree b a k u c p → Tree b a k v d q →
    (c + d)/2 ≤ j → (u + v)/2 ≤ h + (b k - b (k+1))*j →
    Tree b a (k+1) h j ((p+q)/2)

theorem Tree.estimate {b : ℕ → ℝ} {a h j p : ℝ} {k : ℕ}
    (tr : Tree b a k h j p) (hb : Antitone b) :
    p*a ≤ h + (b 0 - b k)*j := by
  induction tr with
  | good h => simpa using h
  | bad h => simpa using h
  | @step k h j u v c d p q _ _ hj _ left right =>
    have le := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (hb (Nat.zero_le k)))
    linarith

/-- Inputs from the finite construction for one scalar pairing.
The root error covers approximation of one side and the lifted polynomial. -/
structure Branches (T : Op E) (x : E) (φ : E →L[ℂ] ℂ) where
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
    h ≤ (φ ((Polynomial.aeval T q) (T x))).re + err k

theorem Branches.positive {T : Op E} {x : E} {φ : E →L[ℂ] ℂ} (d : Branches T x φ) :
    ∃ q : ℂ[X], 0 < (φ ((Polynomial.aeval T q) (T x))).re := by
  obtain ⟨k,hk⟩ := (d.approx.eventually (gt_mem_nhds (show 0 < d.a/4 from
    div_pos d.pos (by norm_num)))).exists
  obtain ⟨h,p,q,tr,hp,hq⟩ := d.nodes k
  have h1 : d.err k < d.a/4 := hk
  exact ⟨q,by linarith [tr.estimate d.anti, d.budget, mul_nonneg (d.floor k) d.cost,
    mul_le_mul_of_nonneg_right hp d.pos.le]⟩

def Tested (T : Op E) : Prop :=
  ∀ (x : E) (φ : E →L[ℂ] ℂ), x ≠ 0 → φ ≠ 0 → Nonempty (Branches T x φ)

theorem Tested.cyclic {T : Op E} (ht : Tested T) :
    NoInvariant T ∧ Function.Injective T ∧
      ∀ (x : E), x ≠ 0 → ∀ k : ℕ, DenseRange (orbitMap T ((T^k) x)) := by
  have hn : NoInvariant T := by
    apply noInvariant_of_separates
    intro x φ hx hφ
    obtain ⟨d⟩ := ht x φ hx hφ
    obtain ⟨q,hq⟩ := d.positive
    refine ⟨q * Polynomial.X, ?_⟩
    rw [map_mul,Polynomial.aeval_X, mul_apply_eq_comp]
    exact hq
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x h
    by_contra hx
    obtain ⟨φ,_,hφ⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
    have h0 : φ ≠ 0 := by
      intro hp
      rw [hp,zero_apply] at hφ
      exact (norm_ne_zero_iff.mpr hx) (by simpa using congrArg Complex.re hφ.symm)
    obtain ⟨d⟩ := ht x φ hx h0
    obtain ⟨q,hq⟩ := d.positive
    simp [h] at hq
  refine ⟨hn,inj,fun x hx k => dense_orbit_of_noInvariant T hn _ ?_⟩
  induction k with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact fun h => ih (inj (h.trans (map_zero T).symm))
end TQ
end
