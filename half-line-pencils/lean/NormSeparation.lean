module
public import NormPayoffs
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


abbrev evaluation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    E →ₗ[ℂ] (E →L[ℂ] ℂ) →ₗ[ℂ] ℂ := (ContinuousLinearMap.coeLM ℂ).flip

theorem norm_separation (h : OrderContinuous X) (S : ℕ → Duo) (T : Duo)
    (e : ∀ n q, q ∈ (r.a n).state.family →
      ‖aeval T.A q - aeval (S n).A q‖ ≤ reserve r n ∧
      ‖aeval T.B q - aeval (S n).B q‖ ≤ reserve r n)
    (hits : ∀ x : E, x ≠ 0 → ∀ φ : E →L[ℂ] ℂ, φ ≠ 0 → Hits r p X x φ S) :
    Pairing.Separates (evaluation E) (X.lift T) := by
  intro x hx φ hf
  obtain ⟨d,hd,t⟩ := hits x hx φ hf
  have lim : Tendsto (fun n => ‖φ‖ * (reserve r n * ‖x‖ + 2 * ‖x-X.lift (mean r p n) x‖))
      atTop (𝓝 0) := by
    have a := (tendsto_const_nhds (x := x)).sub (mean_norm r p h x)
    simpa using (((reserve_limit r).mul_const ‖x‖).add (a.norm.const_mul 2)).const_mul ‖φ‖
  obtain ⟨n,⟨q,hq,hb,hp⟩,small⟩ := (t.and (lim.eventually_lt_const hd)).exists
  let A := aeval (X.lift T) q
  let U := X.lift ((S n).poly q)
  let y := X.lift (mean r p n) x
  have le : ‖A-U‖ ≤ reserve r n := by
    unfold A U
    rw [← Duo.lift_poly]
    apply X.lift_gap <;> simp only [Duo.poly_A,Duo.poly_B]
    · exact (e n q hq).1
    · exact (e n q hq).2
  have gap : ‖A x - U y‖ ≤ reserve r n * ‖x‖ + 2 * ‖x-y‖ := by
    have eq : A x - U y = (A-U) x + U (x-y) := by rw [sub_apply,map_sub];abel
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add
      (((A-U).le_opNorm x).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)))
      ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_right (X.bound _ hb) (norm_nonneg _))))
  have val := (Complex.re_le_norm _).trans ((φ.le_opNorm (U y - A x)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le gap) (norm_nonneg _)))
  rw [map_sub,Complex.sub_re] at val
  have pos : 0 < (φ (A x)).re := by
    change d ≤ (φ (U y)).re at hp
    change ‖φ‖ * (reserve r n * ‖x‖ + 2 * ‖x-y‖) < d at small
    linarith
  have dvd : Polynomial.X ∣ q := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    ((r.a n).state.dvd _ hq)
  obtain ⟨f,eq⟩ := dvd
  refine ⟨f,?_⟩
  change 0 < (φ (aeval (X.lift T) f (X.lift T x))).re
  unfold A at pos
  rwa [eq,mul_comm,map_mul,aeval_X,mul_apply_eq_comp] at pos

theorem norm_both (hzero : 0 ∈ (r.a 0).state.family) (h : OrderContinuous X)
    (T : Duo) (ht : Tendsto (direct r p) atTop (𝓝 T.A))
    (hr : Tendsto (reverseOp r p) atTop (𝓝 T.B)) :
    Pairing.Separates (evaluation E) (X.lift T) ∧ Pairing.Separates (evaluation E) (X.lift T.swap) :=
  ⟨norm_separation r p h (duoStage r p) T
    (fun _ _ hq => ⟨direct_transport r p ht hq,reverse_transport r p hr hq⟩)
    (fun x hx φ hf => (norm_hits r p hzero h x hx φ hf).1),
   norm_separation r p h (fun n => (duoStage r p n).swap) T.swap
    (fun _ _ hq => ⟨reverse_transport r p hr hq,direct_transport r p ht hq⟩)
    (fun x hx φ hf => (norm_hits r p hzero h x hx φ hf).2)⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
