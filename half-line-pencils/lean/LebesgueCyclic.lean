module
public import PositiveStep
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
namespace Block
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

theorem unit_test (hzero : 0 ∈ (r.a 0).state.family)
    {T : Op OneSpace} (ht : Tendsto (direct r p) atTop (𝓝 T))
    (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (hx : ‖x‖ = 1) (hf : ‖φ‖ = 1) :
    ∃ f : ℂ[X], 0 < (φ (aeval T f (T x))).re := by
  obtain ⟨a,m,y,q,ha,hr,he,hq,hb,hp⟩ := step_positive r p hzero x φ hx hf
  let S := aeval (direct r p m) q
  let A := aeval T q
  have gap : ‖A - S‖ ≤ reserve r m := direct_transport r p ht hq
  have h1 : ‖(A-S) x‖ ≤ reserve r m := ((A-S).le_opNorm x).trans (by rwa [hx,mul_one])
  have h2 : ‖S (x-y)‖ ≤ 2 * ‖x-y‖ :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have le : ‖A x - S y‖ ≤ reserve r m + 2 * ‖x-y‖ := by
    have e : A x - S y = (A-S) x + S (x-y) := by rw [sub_apply,map_sub];abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have val := (Complex.re_le_norm _).trans (φ.le_opNorm (S y - A x))
  rw [map_sub,Complex.sub_re,hf,one_mul,norm_sub_rev] at val
  have pos : 0 < (φ (A x)).re := by
    change a/4 ≤ (φ (S y)).re at hp
    linarith
  have dvd : X ∣ q := (dvd_pow_self X (by decide : 2 ≠ 0)).trans ((r.a m).state.dvd q hq)
  obtain ⟨f,eq⟩ := dvd
  refine ⟨f,?_⟩
  change 0 < (φ (aeval T q x)).re at pos
  rwa [eq,mul_comm,map_mul,aeval_X,mul_apply_eq_comp] at pos

abbrev dualPair : OneSpace →ₗ[ℂ] (OneSpace →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  (ContinuousLinearMap.coeLM ℂ).flip

theorem all_tests (hzero : 0 ∈ (r.a 0).state.family)
    {T : Op OneSpace} (ht : Tendsto (direct r p) atTop (𝓝 T)) :
    Pairing.Separates dualPair T := by
  intro x hx φ hf
  have hx' := norm_pos_iff.mpr hx
  have hf' := norm_pos_iff.mpr hf
  let a : ℂ := (‖x‖:ℂ)⁻¹
  let b : ℂ := (‖φ‖:ℂ)⁻¹
  have en : ‖a • x‖ = 1 := by
    unfold a
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hx',inv_mul_cancel₀ hx'.ne']
  have em : ‖b • φ‖ = 1 := by
    unfold b
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hf',inv_mul_cancel₀ hf'.ne']
  obtain ⟨f,h⟩ := unit_test r p hzero ht _ _ en em
  refine ⟨a • b • f,?_⟩
  change 0 < (φ (aeval T (a • b • f) (T x))).re
  simp only [map_smul,smul_apply] at h ⊢
  exact h

theorem carry_tests {T : Op OneSpace} (h : Pairing.Separates dualPair T) (U : (Op OneSpace)ˣ) :
    Pairing.Separates dualPair ((U : Op OneSpace) * T * ↑U⁻¹) := by
  intro x hx φ hf
  let W := (U : Op OneSpace)*T*↑U⁻¹
  let z := (↑U⁻¹ : Op OneSpace) x
  have hz : z ≠ 0 := fun e => hx (by rw [← Pairing.undo U x];exact (congrArg (U : Op OneSpace) e).trans (map_zero _))
  have hp : φ.comp (U : Op OneSpace) ≠ 0 := by
    intro eq
    apply hf
    apply ContinuousLinearMap.ext
    intro y
    have e := DFunLike.congr_fun eq ((↑U⁻¹ : Op OneSpace) y)
    rw [ContinuousLinearMap.comp_apply,Pairing.undo] at e
    exact e
  obtain ⟨f,hf'⟩ := h _ hz _ hp
  have eq : orbitMap W (W x) f = (U : Op OneSpace) (orbitMap T (T z) f) := by
    change (aeval W f) (W x) = (U : Op OneSpace) ((aeval T f) (T z))
    rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [smul_apply,smul_apply,map_smul,show W^n = _ from U.conj_pow T n]
    change _ • (U : Op OneSpace) ((T^n) ((↑U⁻¹ : Op OneSpace) ((U : Op OneSpace) (T z)))) = _
    rw [Pairing.back]
  refine ⟨f,?_⟩
  change 0 < (φ (orbitMap W (W x) f)).re
  rw [eq]
  exact hf'

theorem tails_of_tests {T : Op OneSpace} (h : Pairing.Separates dualPair T)
    {φ : OneSpace →L[ℂ] ℂ} (hf : φ ≠ 0) :
    NoInvariant T ∧ Function.Injective T ∧ Pairing.NormTails T := by
  let _ : Nontrivial (OneSpace →L[ℂ] ℂ) := ⟨φ,0,hf⟩
  obtain ⟨hn,ht⟩ := h.norm (fun ψ => ⟨ψ,fun _ => rfl⟩)
  exact ⟨hn,h.injective,ht⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end

/-! ## Uniform pairing estimates beyond L¹

This section isolates an alternative to one-sided rearrangement convergence.
Its hypotheses concern a family of bilinear forms. The disjoint sum combines
a test on two fixed truncations with a test on both remainders. -/

namespace TQ.Pairing
open Filter Metric MatchSpace
open scoped Topology
noncomputable section
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {S : Set (E →ₗ[ℂ] F →ₗ[ℂ] ℂ)} {x : E} {y : F} {u : ℕ → E} {v : ℕ → F}

/-- The two truncation indices are allowed to be different. Only separate
convergence of the scalar pairings is required. -/
structure Truncations (S : Set (E →ₗ[ℂ] F →ₗ[ℂ] ℂ)) (x : E) (y : F)
    (u : ℕ → E) (v : ℕ → F) : Prop where
  bounded : BddAbove ((fun f : E →ₗ[ℂ] F →ₗ[ℂ] ℂ => ‖f x y‖) '' S)
  first : ∀ f ∈ S, Tendsto (fun i => f (u i) y) atTop (𝓝 (f x y))
  second : ∀ f ∈ S, ∀ i, Tendsto (fun j => f (u i) (v j)) atTop (𝓝 (f (u i) y))
  paste : ∀ i j, ∀ f ∈ S, ∀ g ∈ S, ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    ∃ h ∈ S, h x y = a * f (u i) (v j) + b * g (x-u i) (y-v j)

theorem Truncations.tails (d : Truncations S x y u v) {ε : ℝ} (he : 0 < ε) :
    ∃ i j, ∀ g ∈ S, ‖g (x-u i) (y-v j)‖ < ε := by
  rcases S.eq_empty_or_nonempty with emp|ne
  · exact ⟨0,0,by simp [emp]⟩
  let values := (fun f : E →ₗ[ℂ] F →ₗ[ℂ] ℂ => ‖f x y‖) '' S
  let K := sSup values
  obtain ⟨_,⟨f,hf,rfl⟩,lo⟩ := exists_lt_of_lt_csSup (show values.Nonempty from ne.image _)
    (show K - ε < sSup values from sub_lt_self _ he)
  obtain ⟨i,hi⟩ := ((d.first f hf).norm.eventually_const_lt lo).exists
  obtain ⟨j,hj⟩ := ((d.second f hf i).norm.eventually_const_lt hi).exists
  refine ⟨i,j,?_⟩
  intro g hg
  obtain ⟨h,hh,e⟩ := d.paste i j f hf g hg _ _ (phase_le (f (u i) (v j)))
    (phase_le (g (x-u i) (y-v j)))
  have hK : (h x y).re ≤ K :=
    (Complex.re_le_norm _).trans (le_csSup d.bounded ⟨h,hh,rfl⟩)
  rw [e,phase_mul,phase_mul,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at hK
  change K - ε < ‖f (u i) (v j)‖ at hj
  linarith

/-- A varying family of normalized pairing errors vanishes on the full pair
as soon as it vanishes with either side truncated. -/
theorem Truncations.converge (d : Truncations S x y u v)
    {g : ℕ → E →ₗ[ℂ] F →ₗ[ℂ] ℂ} (hg : ∀ n, g n ∈ S)
    (hu : ∀ i, Tendsto (fun n => g n (u i) y) atTop (𝓝 0))
    (hv : ∀ j, ∀ z, Tendsto (fun n => g n z (v j)) atTop (𝓝 0)) :
    Tendsto (fun n => g n x y) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨i,j,h⟩ := d.tails hp
  filter_upwards [Metric.tendsto_nhds.mp (hu i) _ hp,
    Metric.tendsto_nhds.mp (hv j (x-u i)) _ hp] with n h₁ h₂
  simp only [dist_zero_right] at h₁ h₂ ⊢
  have ht := h _ (hg n)
  have eq : g n x y = g n (u i) y + g n (x-u i) (v j) + g n (x-u i) (y-v j) := by
    simp only [map_sub,LinearMap.sub_apply]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans_lt (by linarith [norm_add_le (g n (u i) y) (g n (x-u i) (v j))])

end
end TQ.Pairing
