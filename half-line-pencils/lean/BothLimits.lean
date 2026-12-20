module
public import ReverseGain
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


theorem reverse_unit_test (hzero : 0 ∈ (r.a 0).state.family)
    {T : Op OneSpace} (ht : Tendsto (reverseOp r p) atTop (𝓝 T))
    (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (hx : ‖x‖ = 1) (hf : ‖φ‖ = 1) :
    ∃ f : ℂ[X], 0 < (φ (aeval T f (T x))).re := by
  obtain ⟨a,m,y,q,ha,hr,he,hq,hb,hp⟩ := reverse_positive r p hzero x φ hx hf
  let S := aeval (reverseOp r p m) q
  let A := aeval T q
  have gap : ‖A - S‖ ≤ reserve r m := reverse_transport r p ht hq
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

theorem reverse_tests (hzero : 0 ∈ (r.a 0).state.family)
    {T : Op OneSpace} (ht : Tendsto (reverseOp r p) atTop (𝓝 T)) :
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
  obtain ⟨f,h⟩ := reverse_unit_test r p hzero ht _ _ en em
  refine ⟨a • b • f,?_⟩
  change 0 < (φ (aeval T (a • b • f) (T x))).re
  simp only [map_smul,smul_apply] at h ⊢
  exact h


theorem both_limits (hzero : 0 ∈ (r.a 0).state.family) :
    ∃ T R : Op OneSpace, Tendsto (direct r p) atTop (𝓝 T) ∧
      Tendsto (reverseOp r p) atTop (𝓝 R) ∧ spectralRadius ℂ T = 0 ∧ spectralRadius ℂ R = 0 ∧
      Pairing.Separates dualPair T ∧ Pairing.Separates dualPair R := by
  obtain ⟨T,R,ht,hr,hq,hs⟩ := quasi_endpoints r p
  exact ⟨T,R,ht,hr,hq,hs,all_tests r p hzero ht,reverse_tests r p hzero hr⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
