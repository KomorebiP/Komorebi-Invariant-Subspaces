module
public import NormOrbits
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

def Spatial.row (h : Spatial X Y B) (g : Core) : E →L[ℂ] ℂ :=
  (B.flip (Y.inc g)).mkContinuous ‖Y.inc g‖ (fun x => (h.holder x _).trans_eq (mul_comm _ _))

theorem Spatial.row_apply (h : Spatial X Y B) (g : Core) (x : E) :
    h.row g x = X.read x g := h.right x g

theorem Spatial.moments (h : Spatial X Y B) (S : Duo) (e g : Core) (k : ℕ) :
    h.row g ((X.lift S ^ k) (X.inc e)) = form g ((S.A ^ k) (vec e)) := by
  rw [← Duo.lift_power,Spatial.row_apply,X.lift_inc,X.core_eq,← Duo.power_A]
  rfl

theorem consistent (X : Exact E) (Y : Exact F) (S : Duo) {x : E} {y : F}
    (e : X.read x = Y.read y) : X.read (X.lift S x) = Y.read (Y.lift S y) := by
  rw [Exact.read_lift,Exact.read_lift,e]

structure Simultaneous (S : Duo) (e g : Core) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) (b : Gauge.Family) : Prop where
  built : BuiltPair S.A S.B
  scalar : Scalar.Prescription μ K c (Reduction.expanded req b) (det S.A (vec e) (form g))
  coefficients : ∀ k, form g ((S.A ^ k) (vec e)) =
    Jet.coeffAt (fun z => 1-det S.A (vec e) (form g) z) (k+1)

variable {S : Duo} {e g : Core} {μ : ℂ → ℕ} {K : ℕ} {c : ℕ → ℂ} {req : Requests} {b : Gauge.Family}

theorem Simultaneous.on_space [CompleteSpace E] [Nontrivial E] [Nontrivial F]
    (s : Simultaneous S e g μ K c req b) (hm : Divisor.Admissible μ) (h : Spatial X Y B) :
    Pairing.Adjoint B (X.lift S) (Y.lift S.swap) ∧
    Pairing.Adjoint B (X.lift S.swap) (Y.lift S) ∧
    Pairing.WeakTails B (X.lift S) ∧ Pairing.WeakTails B (X.lift S.swap) ∧
    (OrderContinuous X →
      (NoInvariant (X.lift S) ∧ Pairing.NormTails (X.lift S)) ∧
      (NoInvariant (X.lift S.swap) ∧ Pairing.NormTails (X.lift S.swap))) ∧
    spectralRadius ℂ (X.lift S.swap) = 0 ∧
    det (X.lift S) (X.inc e) (h.row g) = det S.A (vec e) (form g) ∧
    PencilData (X.lift S) (X.inc e) (h.row g) μ K c req ∧
    Gauge.Conclusion (SimpleSet (X.lift S) (X.inc e) (h.row g)) b := by
  obtain ⟨_,_,_,_,ha,hb⟩ := s.built.properties
  have hq := X.quasi S ha hb
  have hd := transfer_det ha hq (h.moments S e g)
  obtain ⟨a,u,v⟩ := simultaneous_tests (S := S) s.built h
  have rev := (simultaneous_tests (S := S) s.built h.flip).1
  exact ⟨a,fun x y => (rev y x).symm,u.weak,v.weak,norm_orbits (S := S) s.built,
    X.quasi S.swap hb ha,hd,transfer_spectrum hm hq hd s.scalar
      (fun i => (h.moments S e g i).trans (s.coefficients i))⟩

/-- The choice of both endpoint operators precedes the choice of the space,
its associate, and the scalar coupling. -/
theorem prescribe_all (e g : Core) (he : vec e ≠ 0) (hg : form g ≠ 0)
    (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = form g (vec e))
    (req : Requests) (b : Gauge.Family) :
    ∃ S : Duo, Simultaneous S e g μ K c req b := by
  obtain ⟨A,R,h,t,u⟩ := paired_construction e g he hg hm K c hc (Reduction.expanded req b)
  exact ⟨⟨A,R,h.properties.1,h.properties.2.1⟩,h,t,u⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
