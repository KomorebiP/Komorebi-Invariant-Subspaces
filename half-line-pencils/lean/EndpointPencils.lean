module
public import DualEndpoint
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

structure Endpoints (S : Duo) (e g : Core) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) (b : Gauge.Family) : Prop where
  left : NoInvariant S.A ∧ Pairing.NormTails S.A
  right : NoInvariant S.B ∧ Pairing.NormTails S.B
  forward : Pairing.WeakTails dualPair.flip (infinityOp S.B)
  reverse : Pairing.WeakTails dualPair.flip (infinityOp S.A)
  one : PencilData S.A (vec e) (form g) μ K c req
  one_gauges : Gauge.Conclusion (SimpleSet S.A (vec e) (form g)) b
  dual : PencilData (infinityOp S.B) (form e) (ContinuousLinearMap.apply ℂ ℂ (vec g)) μ K c req
  dual_gauges : Gauge.Conclusion
    (SimpleSet (infinityOp S.B) (form e) (ContinuousLinearMap.apply ℂ ℂ (vec g))) b
  common : ∀ t, rootsAt (det S.A (vec e) (form g)) t ⊆
    SimpleSet S.A (vec e) (form g) t ∩
    SimpleSet (infinityOp S.B) (form e) (ContinuousLinearMap.apply ℂ ℂ (vec g)) t

theorem Simultaneous.endpoints (s : Simultaneous S e g μ K c req b)
    (hm : Divisor.Admissible μ) : Endpoints S e g μ K c req b := by
  obtain ⟨_,_,_,_,ha,hb⟩ := s.built.properties
  have hq := infinity_quasi hb
  have h := endpoint_moments S s.built e g
  have hd := transfer_det ha hq h
  obtain ⟨p₁,q₁⟩ := transfer_spectrum hm ha rfl s.scalar s.coefficients
  obtain ⟨p₂,q₂⟩ := transfer_spectrum hm hq hd s.scalar
    (fun i => (h i).trans (s.coefficients i))
  obtain ⟨u,v,w,z⟩ := endpoint_orbits s
  exact ⟨u,v,w,z,p₁,q₁,p₂,q₂,fun t _ hw =>
    ⟨common_roots ha rfl s.scalar.entire t hw,common_roots hq hd s.scalar.entire t hw⟩⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
