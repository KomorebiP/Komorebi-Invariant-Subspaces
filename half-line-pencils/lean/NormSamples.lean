module
public import OrderContinuity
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}


theorem mean_norm (h : OrderContinuous X) (x : E) :
    Tendsto (fun n => X.lift (mean r p n) x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (h.dense x) (ε/4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (OrderContinuous.core_limit r p h a) (ε/4)
    (by positivity)] with n hn
  have k := X.bound _ (mean_bound r p n)
  have e := ((X.lift (mean r p n)).le_opNorm (x-X.inc a)).trans
    (mul_le_of_le_one_left (norm_nonneg _) k)
  rw [map_sub,mean_lift r p n X (X.inc a),X.core_eq] at e
  rw [dist_eq_norm] at ha hn ⊢
  let u := X.inc (patch r p n (grid r p n (fromOne (vec a))))
  have t := dist_triangle (X.lift (mean r p n) x) u (X.inc a)
  have g := dist_triangle (X.lift (mean r p n) x) (X.inc a) x
  simp only [dist_eq_norm] at g t
  rw [norm_sub_rev (X.inc a) x] at g
  unfold u at t
  linarith

theorem functional_witness (h : OrderContinuous X) (φ : E →L[ℂ] ℂ) (hf : φ ≠ 0) :
    Witness r p (fun n => grid r p n (dualProbe X φ)) := by
  apply regular_witness r p (h.regular φ)
  by_contra! hn
  apply hf
  apply ContinuousLinearMap.ext
  intro x
  have t := φ.continuous.continuousAt.tendsto.comp (mean_norm r p h x)
  change Tendsto (fun n => φ (X.lift (mean r p n) x)) atTop (𝓝 (φ x)) at t
  apply tendsto_nhds_unique t
  apply (tendsto_const_nhds (x := (0:ℂ))).congr
  intro n
  rw [mean_lift]
  change 0 = dualProbe X φ (patch r p n (grid r p n (X.read x)))
  rw [← grid_eval r p n _ (grid_in r p n _)]
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [norm_le_zero_iff.mp (hn n i (Finset.mem_range.mp hi)),mul_zero]),mul_zero]

theorem price_dual (X : Exact E) (x : E) (y : E →L[ℂ] ℂ) (n : ℕ) :
    price r p n (grid r p n (X.read x)) (grid r p n (dualProbe X y)) ≤ ‖y‖ * ‖x‖ := by
  let m := widthAt r p n
  let v := grid r p n (X.read x)
  let w := grid r p n (dualProbe X y)
  obtain ⟨σ,e⟩ := Descent.best (head w m) (head v m)
  let c := fun i : Fin m => phase (v (σ i).val * w i.val)
  let z := permute σ c v
  have bound : ‖X.inc (patch r p n z)‖ ≤ ‖x‖ :=
    permute_contract r p X x n σ (fun i => phase_le _)
  have val := (Complex.re_le_norm _).trans ((y.le_opNorm (X.inc (patch r p n z))).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _)))
  change (dualProbe X y (patch r p n (permute σ c v))).re ≤ _ at val
  rw [← grid_pay r p n _ (permute_in σ c v)] at val
  apply le_trans _ val
  change price r p n v w ≤ pay r p n z w
  apply le_of_eq
  rw [price,Descent.symmetric,e,pay,← Fin.sum_univ_eq_sum_range (fun i => z i * w i),
    Complex.re_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro i _
  rw [show z i.val = c i * v (σ i).val from permute_at σ c v i,mul_assoc]
  unfold c
  rw [phase_mul,Complex.ofReal_re,norm_mul,mul_comm]
  rfl

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
