module
public import ScaleAction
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

theorem Functions.agree (f : Functions X) (g : Functions Y) (x : E) (y : F) :
    f.val x =ᵐ[half] g.val y ↔ X.read x = Y.read y := by
  constructor
  · intro e
    apply LinearMap.ext
    intro a
    rw [f.test,g.test]
    exact integral_congr_ae (by filter_upwards [e] with t h;rw [h])
  intro e
  apply integral_unique (f.finite x) (g.finite y)
  intro a
  rw [← f.test,← g.test,e]

theorem common_actions (f : Functions X) (g : Functions Y) {x : E} {y : F}
    (e : f.val x =ᵐ[half] g.val y) (S : Duo) :
    f.val (X.lift S x) =ᵐ[half] g.val (Y.lift S y) :=
  (f.agree g _ _).mpr (consistent X Y S ((f.agree g _ _).mp e))

theorem common_resolvents [CompleteSpace E] [CompleteSpace F] (hs : BuiltPair S.A S.B)
    (f : Functions X) (g : Functions Y) {x : E} {y : F}
    (e : f.val x =ᵐ[half] g.val y) {w : ℂ} (hw : w ≠ 0) :
    f.val (resolvent (X.lift S) w x) =ᵐ[half] g.val (resolvent (Y.lift S) w y) := by
  apply (f.agree g _ _).mpr
  apply LinearMap.ext
  intro a
  obtain ⟨φ,hφ⟩ := X.core_functional (S := S) hs a
  obtain ⟨ψ,hψ⟩ := Y.core_functional (S := S) hs a
  obtain ⟨_,_,_,_,ha,hb⟩ := hs.properties
  have u := X.quasi S ha hb
  have v := Y.quasi S ha hb
  rw [← hφ,← hψ,← Transform.value _ _ _ u hw,← Transform.value _ _ _ v hw]
  have eq (n : ℕ) : φ (((X.lift S)^n) x) = ψ (((Y.lift S)^n) y) := by
    rw [hφ,hψ,← Duo.lift_power,← Duo.lift_power,consistent X Y _ ((f.agree g _ _).mp e)]
  have k := Transform.expansion _ x φ u w⁻¹
  simp_rw [eq] at k
  exact k.unique (Transform.expansion _ y ψ v w⁻¹)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
