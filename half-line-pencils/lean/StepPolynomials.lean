module
public import SeparationEstimates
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


theorem vanish_const {q : ℂ[X]} (h : X^2 ∣ q) : q.coeff 0 = 0 := by
  obtain ⟨u,rfl⟩ := h
  rw [coeff_zero_eq_eval_zero]; simp

theorem advance_poly (n : ℕ) {A : Op Space} (ha : ∀ y, Inside (widthAt r p n) (A y))
    {q : ℂ[X]} (hq : X^2 ∣ q) :
    aeval (advance r p n A) q = advance r p n (aeval A q) := by
  ext x i
  change atRow i (aeval (advance r p n A) q x) = _
  conv_rhs => rw [advance,mul_apply_eq_comp,chop_at,repeat_at]
  split
  next hi =>
    change _ = atRow (i%(p n).link.d) (aeval A q (chunk (p n).link.d x (i/(p n).link.d)))
    rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,map_sum,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk,vanish_const hq]
    rw [smul_apply,smul_apply,map_smul,map_smul,advance_pow r p n A ha (by omega : 0 < k)]
    congr 1
    change advance r p n (A^k) x i = _
    rw [advance,mul_apply_eq_comp,chop_at,ite_eq_left hi,repeat_at]
    rfl
  next hi =>
    rw [aeval_eq_sum_range,sum_apply,map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk,vanish_const hq]
    rw [smul_apply,map_smul,advance_pow r p n A ha (by omega : 0 < k)]
    change q.coeff k • advance r p n (A^k) x i = _
    rw [advance,mul_apply_eq_comp,chop_at,ite_eq_right hi,smul_zero]

theorem tower_poly {m n : ℕ} (h : n ≤ m) {A : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) {q : ℂ[X]} (hq : X^2 ∣ q) :
    aeval (tower r p n A m) q = tower r p n (aeval A q) m := by
  induction m, h using Nat.le_induction with
  | base => rw [base,base]
  | succ m h ih => rw [raise_at r p h,raise_at r p h,advance_poly r p m (tower_inside r p h ha) hq,ih]

theorem Paired.poly {A B : Op Space} (h : Paired A B)
    (ha : ∀ y, Inside d (A y)) (hb : ∀ y, Inside d (B y))
    {q : ℂ[X]} (hq : X^2 ∣ q) : Paired (aeval A q) (aeval B q) := by
  intro i j
  change atRow i (aeval A q (atom j)) = atRow j (aeval B q (atom i))
  rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk,vanish_const hq]
  rw [smul_apply,smul_apply,map_smul,map_smul]
  exact congrArg (fun z : ℂ => q.coeff k • z) (h.pow ha hb (by omega : 0 < k) i j)

def tiles (n : ℕ) : Space →ₗ[ℂ] spanSteps r p where
  toFun x := ⟨stepFunction r p n x, n,chop (widthAt r p n) x,
    fun i hi => ite_eq_right (not_lt_of_ge hi),by
      funext t
      unfold stepFunction
      exact Finset.sum_congr rfl fun i hi => by rw [chop_at,ite_eq_left (Finset.mem_range.mp hi)]⟩
  map_add' x y := Subtype.ext (step_add r p n x y)
  map_smul' z x := Subtype.ext (step_scale r p n z x)

def realizeAt (n : ℕ) := (intoOne r p).comp (tiles r p n)

theorem realized_norm (n : ℕ) (x : Space) :
    ‖realizeAt r p n x‖ = rate n * size₁ (widthAt r p n) x := by
  rw [realizeAt,LinearMap.comp_apply,into_norm,rate,div_pow,one_pow]
  exact norm_integral r p n x

theorem poly_on_steps {n m : ℕ} (h : n ≤ m) {A B : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) (hp : Paired A B)
    (q : ℂ[X]) {x : Space} (hx : Inside (widthAt r p m) x) :
    aeval (continuousLift r p n A ha) q (realizeAt r p m x) =
      realizeAt r p m (aeval (tower r p n A m) q x) := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply,smul_apply,map_smul]
  obtain ⟨y,hy,ey,_⟩ := power_on_steps r p h ha hp k (tiles r p m x) hx rfl
  have e : y = tiles r p m ((tower r p n A m ^ k) x) := Subtype.ext ey
  rw [e] at hy
  exact congrArg (fun z : OneSpace => q.coeff k • z) hy

theorem lift_poly_bound {n : ℕ} {A B : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) (hb : ∀ y, Inside (widthAt r p n) (B y))
    (hp : Paired A B) {q : ℂ[X]} (hq : X^2 ∣ q) :
    ‖aeval (continuousLift r p n A ha) q‖ ≤ ‖aeval B q‖ := by
  apply op_bound r p _ (norm_nonneg _)
  intro f
  obtain ⟨m,hm⟩ := (show Dyadic r p f.val from f.property)
  obtain ⟨x,hx,e⟩ := SimpleAt.later r p hm (le_max_right n m)
  have hn := le_max_left n m
  have eq : f = tiles r p (max n m) x := Subtype.ext e.symm
  rw [eq]
  change ‖aeval (continuousLift r p n A ha) q (realizeAt r p (max n m) x)‖ ≤ ‖aeval B q‖ * ‖realizeAt r p (max n m) x‖
  rw [poly_on_steps r p hn ha hp q hx,tower_poly r p hn ha hq,realizeAt,
    LinearMap.comp_apply,LinearMap.comp_apply,into_norm,into_norm]
  exact paired_mass r p (paired_tower r p hn (hp.poly ha hb hq)) (tower_norm r p hn _) hx

theorem direct_poly_bound {n : ℕ} {q : ℂ[X]} (hq : q ∈ (r.a n).state.family) :
    ‖aeval (direct r p n) q‖ ≤ ‖aeval (dualCut r p n) q‖ :=
  lift_poly_bound r p (acts_inside r p n) (dual_inside r p n) (paired_cut r p n)
    ((r.a n).state.dvd q hq)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
