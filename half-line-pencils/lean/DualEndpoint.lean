module
public import AssociateNorm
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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

open Realization

variable {S : Duo} {e g : Core} {μ : ℂ → ℕ} {K : ℕ} {c : ℕ → ℂ} {req : Requests} {b : Gauge.Family}

/-- On the dual endpoint the forward action is precomposition with the
second L¹ operator. The two maps agree on the common graph. -/
def infinityOp (T : Op OneSpace) : Op Row :=
  let A : Row →ₗ[ℂ] Row :=
    { toFun := fun η => η.comp T
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  A.mkContinuous ‖T‖ fun η => (η.opNorm_comp_le T).trans_eq (mul_comm _ _)

theorem infinity_power (T : Op OneSpace) (n : ℕ) (η : Row) :
    (infinityOp T ^ n) η = η.comp (T^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ]
    rfl

theorem infinity_quasi {T : Op OneSpace} (ht : spectralRadius ℂ T = 0) :
    spectralRadius ℂ (infinityOp T) = 0 := by
  apply small_powers
  intro ε he
  obtain ⟨n,hn,le⟩ := ((eventually_gt_atTop 0).and
    (TQ.power_upper T (r := ε) (by simp [TQ.radius,ht,he]))).exists
  refine ⟨n,hn,ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun η => ?_)⟩
  rw [infinity_power,mul_comm]
  exact (η.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left le.le (norm_nonneg _))

theorem endpoint_moments (S : Duo) (hs : BuiltPair S.A S.B) (e g : Core) (k : ℕ) :
    (ContinuousLinearMap.apply ℂ ℂ (vec g)) ((infinityOp S.B ^ k) (form e)) =
      form g ((S.A ^ k) (vec e)) := by
  rw [infinity_power]
  have he := (S.power k).left _ _ (common_core e)
  rw [Duo.power_A,Duo.power_B] at he
  obtain ⟨_,_,_,_,r,p,_⟩ := hs
  exact core_symm r p (⟨((S.A ^ k) (vec e),(form e).comp (S.B ^ k)),he⟩ : Core) g

theorem endpoint_orbits (s : Simultaneous S e g μ K c req b) :
    (NoInvariant S.A ∧ Pairing.NormTails S.A) ∧
    (NoInvariant S.B ∧ Pairing.NormTails S.B) ∧
    Pairing.WeakTails dualPair.flip (infinityOp S.B) ∧
    Pairing.WeakTails dualPair.flip (infinityOp S.A) := by
  have extra := (s.coefficients (K+1)).trans s.scalar.extra
  let _ : Nontrivial Row :=
    ⟨form g,0,fun h => by rw [h,zero_apply] at extra;exact zero_ne_one extra⟩
  let _ : Nontrivial OneSpace :=
    ⟨vec e,0,fun h => by rw [h,map_zero,map_zero] at extra;exact zero_ne_one extra⟩
  obtain ⟨_,_,ht,hr,_⟩ := s.built.properties
  exact ⟨ht.norm (fun φ => ⟨φ,fun _ => rfl⟩),hr.norm (fun φ => ⟨φ,fun _ => rfl⟩),
    (hr.transpose (R := infinityOp S.B) (fun _ _ => rfl)).weak,
    (ht.transpose (R := infinityOp S.A) (fun _ _ => rfl)).weak⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
