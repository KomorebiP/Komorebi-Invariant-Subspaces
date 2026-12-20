module
public import TilePermutation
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


theorem price_realized (h : Spatial X Y B) (x : E) (y : F) (n : ℕ) :
    price r p n (grid r p n (X.read x)) (grid r p n (Y.read y)) ≤ ‖x‖ * ‖y‖ := by
  let m := widthAt r p n
  let v := grid r p n (X.read x)
  let w := grid r p n (Y.read y)
  obtain ⟨σ,e⟩ := Descent.best (head w m) (head v m)
  let c := fun i : Fin m => phase (v (σ i).val * w i.val)
  let z := permute σ c v
  have bound : ‖X.inc (patch r p n z)‖ ≤ ‖x‖ :=
    permute_contract r p X x n σ (fun i => phase_le _)
  have val := (Complex.re_le_norm _).trans ((h.holder (X.inc (patch r p n z)) y).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _)))
  rw [h.left,← grid_pay r p n _ (permute_in σ c v)] at val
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

def duoStage (n : ℕ) : Duo :=
  ⟨direct r p n,reverseOp r p n,(transpose_stages r p n).1,(transpose_stages r p n).2⟩

theorem stage_pay (h : Spatial X Y B) (x : E) (y : F) (n : ℕ) {q : ℂ[X]}
    (hd : Polynomial.X^2 ∣ q) :
    (B (X.lift ((duoStage r p n).poly q) (X.lift (mean r p n) x)) y).re =
      pay r p n (grid r p n (X.read x)) (aeval (dualCut r p n) q (grid r p n (Y.read y))) := by
  let v := grid r p n (X.read x)
  let w := grid r p n (Y.read y)
  have hv : Inside (widthAt r p n) v := grid_in r p n _
  have hw : Inside (widthAt r p n) w := grid_in r p n _
  have hp := (paired_cut r p n).poly (acts_inside r p n) (dual_inside r p n) hd
  have eq : ((duoStage r p n).poly q).coreMap (patch r p n v) =
      patch r p n (aeval (p n).a q v) := by
    apply vec_inj r p
    change ((duoStage r p n).poly q).A (realizeAt r p n v) = realizeAt r p n _
    rw [Duo.poly_A,duoStage]
    exact (poly_on_steps r p le_rfl (acts_inside r p n) (paired_cut r p n) q hv).trans
      (by rw [base])
  rw [mean_lift,X.lift_inc,h.left,eq,
    ← grid_pay r p n _ (inside_poly (acts_inside r p n) q hv)]
  change pay r p n (aeval (p n).a q v) w = pay r p n v (aeval (dualCut r p n) q w)
  rw [pay,pay,hp.exchange hv hw]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
