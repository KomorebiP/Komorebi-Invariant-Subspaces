module
public import BothLimits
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


abbrev Row := OneSpace →L[ℂ] ℂ

theorem dyadic_bound (f : spanSteps r p) : ∃ M : ℝ, ∀ t, ‖f.val t‖ ≤ M := by
  obtain ⟨n,v,_,e⟩ := (show Dyadic r p f.val from f.property)
  rw [← e]
  exact ⟨_,step_bound r p n v⟩

def asRow (f : spanSteps r p) : Row :=
  functional (Dyadic.integrable r p f.property) (dyadic_bound r p f).choose_spec

theorem eval_half (f : spanSteps r p) (x : OneSpace) :
    asRow r p f x = ∫ t, f.val t * x t ∂half := rfl

theorem step_eval (f g : spanSteps r p) :
    asRow r p f (intoOne r p g) = ∫ t, f.val t * g.val t := by
  rw [eval_half]
  refine Eq.trans (b := ∫ t, f.val t * g.val t ∂half) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [(in_one r p g).coeFn_toL1] with t ht
    exact congrArg (f.val t * ·) ht
  rw [half,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 ≤ t
  · exact Set.indicator_of_mem (Set.mem_Ici.mpr ht) _
  rw [Set.indicator_of_notMem (show t ∉ Set.Ici (0:ℝ) from ht)]
  obtain ⟨n,v,_,e⟩ := (show Dyadic r p f.val from f.property)
  change 0 = f.val t * g.val t
  rw [← e,left_zero r p n _ (lt_of_not_ge ht),zero_mul]

theorem step_swap (f g : spanSteps r p) :
    asRow r p f (intoOne r p g) = asRow r p g (intoOne r p f) := by
  rw [step_eval,step_eval]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

/-- The common part of the two endpoints, expressed on the dense step domain. -/
def Represents (x : OneSpace) (φ : Row) : Prop :=
  ∀ f : spanSteps r p, φ (intoOne r p f) = asRow r p f x

theorem rep_step (g : spanSteps r p) : Represents r p (intoOne r p g) (asRow r p g) :=
  step_swap r p g

theorem rep_integral {g : ℝ → ℂ} (hg : Integrable g volume) (hb : ∀ t, ‖g t‖ ≤ M)
    {x : OneSpace} (he : x =ᵐ[half] g) : Represents r p x (functional hg hb) := by
  intro f
  change (∫ t, g t * ((in_one r p f).toL1 f.val) t ∂half) = ∫ t, f.val t * x t ∂half
  apply integral_congr_ae
  filter_upwards [he,(in_one r p f).coeFn_toL1] with t ht h
  rw [ht,h,mul_comm]

theorem row_ext {φ ψ : Row} (e : ∀ f : spanSteps r p, φ (intoOne r p f) = ψ (intoOne r p f)) :
    φ = ψ := by
  apply ContinuousLinearMap.ext
  intro x
  exact (dense_steps r p).induction_on (p := fun y => φ y = ψ y) x
    (isClosed_eq φ.continuous ψ.continuous) e

def forwardStep (n : ℕ) := stepMap r p n (p n).a (acts_inside r p n)
def backwardStep (n : ℕ) := stepMap r p n (dualCut r p n) (dual_inside r p n)

theorem transpose_step_rows (n : ℕ) (f : spanSteps r p) :
    (asRow r p f).comp (direct r p n) = asRow r p (backwardStep r p n f) ∧
    (asRow r p f).comp (reverseOp r p n) = asRow r p (forwardStep r p n f) := by
  constructor
  · apply row_ext r p
    intro g
    rw [ContinuousLinearMap.comp_apply,direct,lift_eq _ _ _ _ _ (paired_cut r p n),
      step_swap,step_eval,step_swap,step_eval]
    exact stage_transpose r p n g.property f.property
  · apply row_ext r p
    intro g
    rw [ContinuousLinearMap.comp_apply,reverseOp,lift_eq _ _ _ _ _ (paired_cut r p n).symm,
      step_eval,step_eval]
    exact (stage_transpose r p n f.property g.property).symm

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
