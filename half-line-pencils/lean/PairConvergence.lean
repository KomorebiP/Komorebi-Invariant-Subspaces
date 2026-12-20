module
public import Pasting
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

def Vanishes (S : ℕ → Duo) : Prop :=
  (∀ x, Tendsto (fun n => (S n).A x) atTop (𝓝 0)) ∧
  (∀ x, Tendsto (fun n => (S n).B x) atTop (𝓝 0))

theorem Vanishes.swap {S : ℕ → Duo} (h : Vanishes S) :
    Vanishes (fun n => (S n).swap) := ⟨h.2,h.1⟩

theorem Vanishes.common {S : ℕ → Duo} (h : Vanishes S) {x : Probe} (hx : SumProbe x)
    (a : Core) : Tendsto (fun n => x ((S n).coreMap a)) atTop (𝓝 0) := by
  obtain ⟨v,φ,rfl⟩ := hx
  have e : Tendsto (fun n => form a ((S n).B v)) atTop (𝓝 (form a 0)) :=
    (form a).continuous.continuousAt.tendsto.comp (h.2 v)
  have f : Tendsto (fun n => φ ((S n).A (vec a))) atTop (𝓝 (φ 0)) :=
    φ.continuous.continuousAt.tendsto.comp (h.1 (vec a))
  have t := e.add f
  rw [map_zero,map_zero,zero_add] at t
  exact t

theorem Spatial.convergence (h : Spatial X Y B) {S : ℕ → Duo}
    (hs : ∀ n, (S n).Bound C) (hz : Vanishes S) (x : E) (y : F) :
    Tendsto (fun n => B (X.lift (S n) x) y) atTop (𝓝 0) := by
  obtain ⟨u,v,d⟩ := h.truncations x y C
  refine d.converge (g := fun n => testOf X B (S n))
    (fun n => ⟨_,hs n,fun _ _ => rfl⟩) ?_ ?_
  · intro i
    change Tendsto (fun n => B (X.lift (S n) x) (Y.inc (v i))) atTop (𝓝 0)
    simp only [h.right,X.read_lift,Duo.act_eval]
    exact hz.swap.common (X.sum x) _
  · intro j w
    change Tendsto (fun n => B (X.lift (S n) (X.inc (u j))) w) atTop (𝓝 0)
    simp only [X.lift_inc,h.left]
    exact hz.common (Y.sum w) _

theorem Spatial.converges (h : Spatial X Y B) {S : ℕ → Duo} {T : Duo}
    (hs : ∀ n, (S n).Bound C) (ht : T.Bound M)
    (ha : ∀ v, Tendsto (fun n => (S n).A v) atTop (𝓝 (T.A v)))
    (hb : ∀ v, Tendsto (fun n => (S n).B v) atTop (𝓝 (T.B v)))
    (x : E) (y : F) :
    Tendsto (fun n => B (X.lift (S n) x) y) atTop (𝓝 (B (X.lift T x) y)) := by
  have hz : Vanishes (fun n => (S n).diff T) := by
    constructor
    · intro v
      simp only [Duo.diff_A,sub_apply]
      simpa using (ha v).sub_const (T.A v)
    · intro v
      simp only [Duo.diff_B,sub_apply]
      simpa using (hb v).sub_const (T.B v)
  have bounded (n : ℕ) : ((S n).diff T).Bound (C+M) := by
    rw [Duo.Bound,Duo.diff_A,Duo.diff_B]
    exact ⟨(norm_sub_le _ _).trans (add_le_add (hs n).1 ht.1),
      (norm_sub_le _ _).trans (add_le_add (hs n).2 ht.2)⟩
  have e := (h.convergence bounded hz x y).add_const (B (X.lift T x) y)
  simpa only [Exact.lift_diff,sub_apply,map_sub,LinearMap.sub_apply,sub_add_cancel,zero_add] using e

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
