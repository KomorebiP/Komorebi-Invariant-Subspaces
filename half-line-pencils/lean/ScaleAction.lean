module
public import CommonRoots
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

variable [CompleteSpace E] [Nontrivial E]

structure OnScale (S : Duo) (e g : Core) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) (b : Gauge.Family) (f : Functions X) (φ : E →L[ℂ] ℂ) : Prop where
  read : ∀ x, φ x = X.read x g
  integral : Density f φ (f.val (X.inc g))
  weak : Pairing.WeakTails (F := ↥(associate f)) (integralPairing f) (X.lift S) ∧
    Pairing.WeakTails (F := ↥(associate f)) (integralPairing f) (X.lift S.swap)
  norm : f.OC → (NoInvariant (X.lift S) ∧ Pairing.NormTails (X.lift S)) ∧
    (NoInvariant (X.lift S.swap) ∧ Pairing.NormTails (X.lift S.swap))
  reverse : spectralRadius ℂ (X.lift S.swap) = 0
  determinant : det (X.lift S) (X.inc e) φ = det S.A (vec e) (form g)
  data : PencilData (X.lift S) (X.inc e) φ μ K c req
  common : ∀ s, rootsAt (det S.A (vec e) (form g)) s ⊆ SimpleSet (X.lift S) (X.inc e) φ s
  gauges : Gauge.Conclusion (SimpleSet (X.lift S) (X.inc e) φ) b

theorem Simultaneous.on_scale (s : Simultaneous S e g μ K c req b)
    (hm : Divisor.Admissible μ) (f : Functions X) :
    ∃ φ, OnScale S e g μ K c req b f φ := by
  obtain ⟨φ,hφ⟩ := X.core_functional (S := S) s.built g
  have h (k : ℕ) : φ ((X.lift S ^ k) (X.inc e)) = form g ((S.A ^ k) (vec e)) := by
    rw [← Duo.lift_power,hφ,X.lift_inc,X.core_eq,← Duo.power_A]
    rfl
  obtain ⟨_,_,_,_,ha,hb⟩ := s.built.properties
  have hq := X.quasi S ha hb
  have hd := transfer_det ha hq h
  obtain ⟨t,z⟩ := transfer_spectrum hm hq hd s.scalar
    (fun i => (h i).trans (s.coefficients i))
  have ne : φ ≠ 0 := by
    intro he
    have a := t.extra
    rw [he,zero_apply] at a
    exact zero_ne_one a
  have d := core_density f g hφ (f.meas (X.inc g)) (f.inc g).symm
  exact ⟨φ,hφ,d,f.tails (S := S) s.built d ne,
    fun u => norm_orbits (S := S) s.built (u.order (S := S) s.built),
    X.quasi S.swap hb ha,hd,t,common_roots hq hd s.scalar.entire,z⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
