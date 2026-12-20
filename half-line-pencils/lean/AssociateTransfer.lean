module
public import AssociateLimits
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

variable {S : Duo}
open scoped ENNReal

variable {f : Functions X} {φ : E →L[ℂ] ℂ} {y : ℝ → ℂ}

structure Stable (X : Exact E) (φ : E →L[ℂ] ℂ) : Prop where
  sum : SumProbe (dualProbe X φ)
  vanish : ∀ {C : ℝ} {T : ℕ → Duo}, (∀ n, (T n).Bound C) → Vanishes T →
    ∀ x, Tendsto (fun n => φ (X.lift (T n) x)) atTop (𝓝 0)

theorem Density.stable (d : Density f φ y) (hs : BuiltPair S.A S.B) : Stable X φ :=
  ⟨d.asSum hs,fun ht hz => d.convergence ht hz hs⟩

theorem Stable.comp (h : Stable X φ) (P : Duo) : Stable X (φ.comp (X.lift P)) := by
  constructor
  · have e : dualProbe X (φ.comp (X.lift P)) = P.swap.act (dualProbe X φ) := by
      apply LinearMap.ext
      intro a
      change φ (X.lift P (X.inc a)) = φ (X.inc (P.coreMap a))
      rw [X.lift_inc]
    obtain ⟨v,g,hg⟩ := h.sum
    rw [e,hg]
    exact ⟨_,_,P.swap.act_sum v g⟩
  · intro C T ht hz x
    have hp : P.Bound (max ‖P.A‖ ‖P.B‖) := ⟨le_max_left _ _,le_max_right _ _⟩
    have hu : Vanishes (fun n => P.times (T n)) := by
      refine ⟨fun v => ?_,fun v => hz.2 (P.B v)⟩
      have l : Tendsto (fun n => P.A ((T n).A v)) atTop (𝓝 (P.A 0)) :=
        P.A.continuous.continuousAt.tendsto.comp (hz.1 v)
      rw [map_zero] at l
      exact l
    simpa only [X.lift_times,mul_apply_eq_comp,ContinuousLinearMap.comp_apply] using
      h.vanish (fun n => hp.times (ht n)) hu x


variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)



include p in
theorem Stable.ne (h : Stable X φ) (hf : φ ≠ 0) : dualProbe X φ ≠ 0 := by
  intro e
  apply hf
  apply ContinuousLinearMap.ext
  intro x
  let T := fun n => Duo.unit.diff (mean r p n)
  have hu : Duo.unit.Bound 1 := by
    have k : ‖(1 : Op OneSpace)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun _ => by simp)
    exact ⟨k,k⟩
  have ht (n) : (T n).Bound 2 := by
    have a := hu.plus ((mean_bound r p n).scale (-1))
    norm_num at a
    exact a
  have hv (v : OneSpace) : Tendsto (fun n => (T n).A v) atTop (𝓝 0) := by
    simp only [T,Duo.diff_A,sub_apply]
    have k := (tendsto_const_nhds (x := v)).sub (avgOne_limit r p v)
    rw [sub_self] at k
    exact k
  have l := h.vanish ht ⟨hv,hv⟩ x
  have z (a : Core) : φ (X.inc a) = 0 := DFunLike.congr_fun e a
  simp only [T,X.lift_diff,X.lift_unit,sub_apply,mean_lift,map_sub,z,sub_zero,
    show ∀ v : E, (1 : Op E) v = v from fun _ => rfl] at l
  exact tendsto_nhds_unique tendsto_const_nhds l

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
