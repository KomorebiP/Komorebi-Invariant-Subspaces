module
public import StepPolynomials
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


theorem flip_poly {A : Op Space} (ha : ∀ y, Inside d (A y))
    {q : ℂ[X]} (hq : X^2 ∣ q) :
    aeval (flip d A) q = flip d (aeval A q) := by
  let F : Op Space →ₗ[ℂ] Op Space := {
    toFun := flip d
    map_add' := by
      intro B C
      ext x j
      simp only [add_apply,BoundedContinuousFunction.add_apply,flip_eval]
      split <;> simp [add_mul,Finset.sum_add_distrib]
    map_smul' := fun z T => flip_scale d T z }
  change aeval (flip d A) q = F (aeval A q)
  rw [aeval_eq_sum_range,aeval_eq_sum_range,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk,vanish_const hq]
  rw [map_smul,flip_power ha (by omega : 0 < k)]
  rfl

theorem cut_polynomial (n : ℕ) (q : ℂ[X]) (x : Space) (i : ℕ) (hi : i < widthAt r p n) :
    aeval (p n).a q x i = aeval (op (r.a n).state.o) q x i := by
  change atRow i (aeval (p n).a q x) = _
  rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply,map_smul,LinearMap.smul_apply,Pi.smul_apply]
  by_cases hk : k = 0
  · rw [hk,pow_zero,pow_zero];rfl
  have e := cut_pow (p n).link.oldP (p n).link.oldU (p n).link.masses
    (p n).link.hρ (by omega : 0 < k) x i
  change i < (p n).link.c.m at hi
  rw [ite_eq_left hi,(represents (r.a n).state.o).pow k x] at e
  exact congrArg (fun z : ℂ => q.coeff k • z) e

theorem leaf_bound (n : ℕ) {q : ℂ[X]} (hq : q ∈ (p n).R) :
    ‖aeval (dualCut r p (n+1)) q‖ ≤ 1 := by
  have hd := (r.a (n+1)).state.dvd q ((family_grows r p n).2.1 hq)
  rw [dualCut,flip_poly (acts_inside r p (n+1)) hd]
  apply flip_norm zero_le_one
  intro j
  have ea (m) : ∑ i ∈ Finset.range m, ‖atom j i‖ ≤ 1 := by
    have e (i) : ‖atom j i‖ = if i = j then (1:ℝ) else 0 := by
      change ‖spike j i‖ = _
      rw [spike]
      split <;> simp
    simp only [e,Finset.sum_ite_eq']
    split <;> simp
  refine le_trans ?_ (((p n).good q hq).2.2.2 (atom j) ea (widthAt r p (n+1)))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [cut_polynomial r p (n+1) q _ i (Finset.mem_range.mp hi)]
  exact le_rfl

def pay (n : ℕ) (v w : Space) := rate n * (∑ i ∈ Finset.range (widthAt r p n), v i * w i).re

theorem Paired.exchange {A B : Op Space} (h : Paired A B)
    {v w : Space} (hv : Inside d v) (hw : Inside d w) :
    ∑ i ∈ Finset.range d, A v i * w i = ∑ j ∈ Finset.range d, v j * B w j := by
  have ex (T : Op Space) (x : Space) (hx : Inside d x) (i : ℕ) :
      T x i = ∑ j ∈ Finset.range d, x j * T (atom j) i := by
    change atRow i (T x) = _
    conv_lhs => rw [finite_expand hx,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul]; rfl
  simp_rw [ex A v hv,ex B w hw,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h i j]; ring

theorem leaf_pay (n : ℕ) {v w : Space} (hv : Inside (widthAt r p (n+1)) v)
    (hw : Inside (widthAt r p (n+1)) w)
    (had : (⇑v,⇑w) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n)) :
    ∃ q ∈ (r.a (n+1)).state.family, ‖aeval (dualCut r p (n+1)) q‖ ≤ 1 ∧
      rate (n+1) * (p n).μ ≤ pay r p (n+1) v (aeval (dualCut r p (n+1)) q w) := by
  obtain ⟨q,hq,_,he⟩ := (p n).separate _ had
  have hf := (family_grows r p n).2.1 hq
  refine ⟨q,hf,leaf_bound r p n hq,?_⟩
  have h := (paired_cut r p (n+1)).poly (acts_inside r p (n+1))
    (dual_inside r p (n+1)) ((r.a (n+1)).state.dvd q hf)
  rw [pay,← h.exchange hv hw]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  refine he.trans (le_of_eq (congrArg Complex.re ?_))
  unfold bilinear
  rw [tsum_eq_sum (s := Finset.range (widthAt r p (n+1))) (fun i hi => by
    change _ * w i = 0
    rw [hw i (le_of_not_gt (mt Finset.mem_range.mpr hi)),mul_zero])]
  exact Finset.sum_congr rfl fun i hi => congrArg (· * w i)
    (cut_polynomial r p (n+1) q v i (Finset.mem_range.mp hi)).symm

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
