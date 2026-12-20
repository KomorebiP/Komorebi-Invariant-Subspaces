module
public import DenseRange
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


variable (n : ℕ) (A : Op Space) (ha : ∀ x, Inside (widthAt r p n) (A x))

include ha in
theorem act_dyadic {f : ℝ → ℂ} (hf : Dyadic r p f) :
    Dyadic r p (act r p n A f) := by
  obtain ⟨m,hm⟩ := hf
  have h := le_max_left n m
  rw [act_at r p h ha (SimpleAt.later r p hm (le_max_right n m))]
  exact ⟨_,_,tower_inside r p h ha (sample r p _ f),rfl⟩

include ha in
theorem act_coord {m : ℕ} (h : n ≤ m) {x : Space} (hx : Inside (widthAt r p m) x) :
    act r p n A (stepFunction r p m x) = stepFunction r p m (tower r p n A m x) := by
  rw [act_at r p h ha ⟨x,hx,rfl⟩,liftFn,sample_step r p m hx]

include ha in
theorem act_add {f g : ℝ → ℂ} (hf : Dyadic r p f) (hg : Dyadic r p g) :
    act r p n A (f+g) = act r p n A f + act r p n A g := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  let m := max n (max i j)
  have h : n ≤ m := le_max_left _ _
  obtain ⟨x,hx,rfl⟩ := SimpleAt.later r p hi (show i ≤ m by unfold m;omega)
  obtain ⟨y,hy,rfl⟩ := SimpleAt.later r p hj (show j ≤ m by unfold m;omega)
  have hxy : Inside (widthAt r p m) (x+y) := by
    intro k hk
    rw [BoundedContinuousFunction.add_apply,hx k hk,hy k hk,zero_add]
  rw [← step_add,act_coord r p n A ha h hxy,act_coord r p n A ha h hx,
    act_coord r p n A ha h hy,map_add,step_add]

include ha in
theorem act_scale (z : ℂ) {f : ℝ → ℂ} (hf : Dyadic r p f) :
    act r p n A (z • f) = z • act r p n A f := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨x,hx,rfl⟩ := SimpleAt.later r p hm (le_max_right n m)
  have hz : Inside (widthAt r p (max n m)) (z • x) := by
    intro k hk
    rw [BoundedContinuousFunction.smul_apply,hx k hk,smul_zero]
  rw [← step_scale,act_coord r p n A ha (le_max_left _ _) hz,
    act_coord r p n A ha (le_max_left _ _) hx,map_smul,step_scale]

def stepMap (ha : ∀ x, Inside (widthAt r p n) (A x)) : spanSteps r p →ₗ[ℂ] spanSteps r p where
  toFun f := ⟨act r p n A f.val,act_dyadic r p n A ha f.property⟩
  map_add' f g := Subtype.ext (act_add r p n A ha f.property g.property)
  map_smul' z f := Subtype.ext (act_scale r p n A ha z f.property)

theorem act_estimate {B : Op Space} (h : Paired A B) (f : spanSteps r p) :
    ‖intoOne r p (stepMap r p n A ha f)‖ ≤ ‖B‖ * ‖intoOne r p f‖ := by
  rw [into_norm,into_norm]
  change (∫ t, ‖act r p n A f.val t‖) ≤ _
  obtain ⟨m,hm⟩ := (show Dyadic r p f.val from f.property)
  obtain ⟨x,hx,e⟩ := SimpleAt.later r p hm (le_max_right n m)
  have hn := le_max_left n m
  rw [← e,act_coord r p n A ha hn hx]
  exact paired_mass r p (paired_tower r p hn h) (tower_norm r p hn _) hx

def continuousLift (ha : ∀ x, Inside (widthAt r p n) (A x)) : Op OneSpace :=
  ((intoOne r p).comp (stepMap r p n A ha)).extendOfNorm (intoOne r p)

theorem lift_eq {B : Op Space} (h : Paired A B) (f : spanSteps r p) :
    continuousLift r p n A ha (intoOne r p f) = intoOne r p (stepMap r p n A ha f) :=
  LinearMap.extendOfNorm_eq (dense_steps r p) ⟨‖B‖,act_estimate r p n A ha h⟩ f

theorem lift_norm {B : Op Space} (h : Paired A B) :
    ‖continuousLift r p n A ha‖ ≤ ‖B‖ :=
  LinearMap.opNorm_extendOfNorm_le (dense_steps r p) (norm_nonneg _) (act_estimate r p n A ha h)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
