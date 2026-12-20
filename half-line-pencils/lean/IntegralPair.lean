module
public import LebesgueCuts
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

/-- An integral dual pair of fully symmetric function spaces. The scalar
pairing is bilinear. The three assumptions just say that products are
integrable, give the stated duality, and obey the associate bound. -/
structure IntegralPair (f : Functions X) (g : Functions Y)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) : Prop where
  product : ∀ x y, Integrable (fun t => f.val x t * g.val y t) half
  integral : ∀ x y, B x y = ∫ t, f.val x t * g.val y t ∂half
  holder : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖

namespace IntegralPair
variable {f : Functions X} {g : Functions Y}

theorem flip (h : IntegralPair f g B) : IntegralPair g f B.flip := by
  refine ⟨?_,?_,fun y x => (h.holder x y).trans_eq (mul_comm _ _)⟩
  · intro y x
    exact (h.product x y).congr (Eventually.of_forall fun _ => mul_comm _ _)
  · intro y x
    exact (h.integral x y).trans (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))

theorem left (h : IntegralPair f g B) (a : Core) (y : F) :
    B (X.inc a) y = Y.read y a := by
  rw [h.integral,g.test]
  apply integral_congr_ae
  filter_upwards [f.inc a] with t ht
  rw [ht]

theorem masks (h : IntegralPair f g B) {s : Set ℝ} (hs : MeasurableSet s) (x : E) (y : F) :
    B (X.lift (spatialMask hs).pair x) y = B x (Y.lift (spatialMask hs).pair y) := by
  rw [h.integral,h.integral]
  apply integral_congr_ae
  filter_upwards [f.restrict hs x,g.restrict hs y] with t u v
  rw [u,v]
  by_cases ht : t ∈ s <;> simp [ht]

theorem cutoff (h : IntegralPair f g B) (x : E) (y : F) :
    Tendsto (fun n => B (X.lift (f.window x n).pair x) y) atTop (𝓝 (B x y)) := by
  rw [h.integral]
  apply (windows_limit (f.meas x) (h.product x y)).congr
  intro n
  rw [h.integral]
  apply integral_congr_ae
  filter_upwards [f.restrict (windows_meas (f.meas x) n) x] with t ht
  exact congrArg (· * g.val y t) ht.symm

theorem spatial (h : IntegralPair f g B) : Spatial X Y B :=
  ⟨h.holder,h.left,fun x a => h.flip.left a x,
    fun x => ⟨f.window x,f.truncated x,fun n => h.masks (windows_meas (f.meas x) n),h.cutoff x⟩,
    fun y => ⟨g.window y,g.truncated y,fun n => h.masks (windows_meas (g.meas y) n),
      fun x => h.flip.cutoff y x⟩⟩

end IntegralPair
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
